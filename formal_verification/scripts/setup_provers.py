"""
Idempotent portable installer & verifier for:
  1. OpenJDK 21 (Adoptium Temurin portable zip)
  2. Official Walnut Theorem Prover (built from Walnut-Theorem-Prover/Walnut)
  3. Official Lean 4 + Lake via portable Elan

Everything installs locally under formal_verification/.tools/ without requiring
admin rights or modifying global user PATH.
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import urllib.request
import zipfile


BASE_DIR = Path(__file__).resolve().parent.parent
TOOLS_DIR = BASE_DIR / ".tools"
JDK_DIR = TOOLS_DIR / "jdk21"
WALNUT_DIR = TOOLS_DIR / "Walnut"
ELAN_DIR = TOOLS_DIR / "elan"
DL_DIR = TOOLS_DIR / "_downloads"


def run_cmd(cmd: list[str], cwd: Path | None = None, env: dict[str, str] | None = None, timeout: int = 600) -> subprocess.CompletedProcess:
    print(f"[cmd] {' '.join(cmd)} (cwd={cwd or Path.cwd()})", flush=True)
    proc = subprocess.run(cmd, cwd=str(cwd) if cwd else None, env=env, text=True, timeout=timeout)
    if proc.returncode != 0:
        raise RuntimeError(f"Command failed with exit code {proc.returncode}: {' '.join(cmd)}")
    return proc


def curl_download(url: str, dest: Path) -> None:
    dest.parent.mkdir(parents=True, exist_ok=True)
    if dest.exists() and dest.stat().st_size > 1024:
        print(f"[cache] Reusing {dest}", flush=True)
        return
    tmp = dest.with_suffix(dest.suffix + ".part")
    if tmp.exists():
        tmp.unlink()
    cmd = [
        "curl.exe",
        "-fL",
        "--retry", "5",
        "--retry-all-errors",
        "--connect-timeout", "15",
        "-o", str(tmp),
        url,
    ]
    run_cmd(cmd, timeout=900)
    tmp.replace(dest)


def http_json(url: str) -> object:
    last_err: Exception | None = None
    for attempt in range(5):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "MetaSeqFormal/1.0"})
            with urllib.request.urlopen(req, timeout=30) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except Exception as exc:
            last_err = exc
            print(f"[warn] HTTP fetch attempt {attempt+1} failed: {exc}", flush=True)
    raise RuntimeError(f"Failed to fetch {url}: {last_err}")


def find_java_home() -> Path | None:
    if not JDK_DIR.exists():
        return None
    for exe in JDK_DIR.rglob("java.exe"):
        if exe.parent.name == "bin" and (exe.parent / "javac.exe").exists():
            return exe.parent.parent
    return None


def install_jdk21() -> Path:
    jh = find_java_home()
    if jh is not None:
        print(f"[ok] Portable JDK 21 found at {jh}", flush=True)
        return jh

    print("[install] Querying Adoptium API for OpenJDK 21 Windows x64 zip...", flush=True)
    assets = http_json("https://api.adoptium.net/v3/assets/latest/21/hotspot?architecture=x64&image_type=jdk&os=windows")
    pkg = assets[0]["binary"]["package"]  # type: ignore[index]
    zip_name = pkg["name"]
    zip_url = pkg["link"]
    dl_zip = DL_DIR / zip_name
    curl_download(zip_url, dl_zip)

    if JDK_DIR.exists():
        shutil.rmtree(JDK_DIR)
    JDK_DIR.mkdir(parents=True, exist_ok=True)
    print(f"[extract] Extracting {dl_zip} -> {JDK_DIR}...", flush=True)
    with zipfile.ZipFile(dl_zip, "r") as zf:
        zf.extractall(JDK_DIR)

    jh = find_java_home()
    if jh is None:
        raise RuntimeError("JDK 21 extraction succeeded but java.exe/javac.exe not found")
    print(f"[ok] Installed JDK 21 at {jh}", flush=True)
    return jh


def build_env_with_java(java_home: Path) -> dict[str, str]:
    env = os.environ.copy()
    env["JAVA_HOME"] = str(java_home)
    env["ELAN_HOME"] = str(ELAN_DIR)
    elan_bin = ELAN_DIR / "bin"
    env["PATH"] = f"{java_home / 'bin'};{elan_bin};{env.get('PATH', '')}"
    return env


def install_walnut(java_home: Path) -> Path:
    jar_path = WALNUT_DIR / "target" / "Walnut-all.jar"
    env = build_env_with_java(java_home)

    if not (WALNUT_DIR / "pom.xml").exists():
        if WALNUT_DIR.exists():
            shutil.rmtree(WALNUT_DIR)
        TOOLS_DIR.mkdir(parents=True, exist_ok=True)
        cloned = False
        for attempt in range(3):
            try:
                run_cmd(
                    ["git", "clone", "--depth", "1", "https://github.com/Walnut-Theorem-Prover/Walnut.git", str(WALNUT_DIR)],
                    cwd=TOOLS_DIR,
                    env=env,
                    timeout=300,
                )
                cloned = True
                break
            except Exception as exc:
                print(f"[warn] Walnut clone attempt {attempt+1} failed: {exc}", flush=True)
                if WALNUT_DIR.exists():
                    shutil.rmtree(WALNUT_DIR)
        if not cloned:
            raise RuntimeError("Failed to clone Walnut repository after 3 attempts")

    if not jar_path.exists():
        mvnw = WALNUT_DIR / "mvnw.cmd"
        if mvnw.exists():
            run_cmd([str(mvnw), "clean", "package", "-DskipTests", "-Pfat-jar"], cwd=WALNUT_DIR, env=env, timeout=900)
        else:
            gradlew = WALNUT_DIR / "gradlew.bat"
            run_cmd([str(gradlew), "shadowJar"], cwd=WALNUT_DIR, env=env, timeout=900)

    if not jar_path.exists():
        # Check alternate gradle location
        libs = list((WALNUT_DIR / "build" / "libs").glob("Walnut*.jar")) if (WALNUT_DIR / "build" / "libs").exists() else []
        if libs:
            jar_path = libs[0]
        else:
            raise RuntimeError(f"Walnut jar not found at {jar_path}")

    # Smoke test
    run_cmd([str(java_home / "bin" / "java.exe"), "-jar", str(jar_path), "--help"], cwd=WALNUT_DIR, env=env, timeout=60)
    print(f"[ok] Walnut jar verified at {jar_path}", flush=True)
    return jar_path


def install_lean4(java_home: Path) -> tuple[Path, Path]:
    env = build_env_with_java(java_home)
    elan_bin = ELAN_DIR / "bin"
    lean_exe = elan_bin / "lean.exe"
    lake_exe = elan_bin / "lake.exe"

    if not lean_exe.exists() or not lake_exe.exists():
        elan_zip = DL_DIR / "elan-x86_64-pc-windows-msvc.zip"
        curl_download("https://github.com/leanprover/elan/releases/latest/download/elan-x86_64-pc-windows-msvc.zip", elan_zip)
        elan_tmp = DL_DIR / "elan_init_bin"
        if elan_tmp.exists():
            shutil.rmtree(elan_tmp)
        elan_tmp.mkdir(parents=True, exist_ok=True)
        with zipfile.ZipFile(elan_zip, "r") as zf:
            zf.extractall(elan_tmp)

        init_exe = next(elan_tmp.rglob("elan-init.exe"), None)
        if init_exe is None:
            raise RuntimeError("elan-init.exe not found in downloaded zip")

        ELAN_DIR.mkdir(parents=True, exist_ok=True)
        # Try leanprover/lean4:stable first (or exact pinned release)
        run_cmd(
            [str(init_exe), "-y", "--no-modify-path", "--default-toolchain", "leanprover/lean4:stable"],
            env=env,
            timeout=900,
        )

    if not lean_exe.exists() or not lake_exe.exists():
        raise RuntimeError(f"Expected lean.exe and lake.exe in {elan_bin}")

    # Write detected toolchain version to lean4/lean-toolchain if lean4 dir exists
    ver = subprocess.check_output([str(lean_exe), "--version"], env=env, text=True).strip()
    lake_ver = subprocess.check_output([str(lake_exe), "--version"], env=env, text=True).strip()
    print(f"[ok] {ver}", flush=True)
    print(f"[ok] {lake_ver}", flush=True)
    return lean_exe, lake_exe


def main() -> int:
    TOOLS_DIR.mkdir(parents=True, exist_ok=True)
    java_home = install_jdk21()
    walnut_jar = install_walnut(java_home)
    lean_exe, lake_exe = install_lean4(java_home)

    java_ver = subprocess.check_output([str(java_home / "bin" / "java.exe"), "-version"], stderr=subprocess.STDOUT, text=True).splitlines()[0]
    info = {
        "java_home": str(java_home),
        "java_version": java_ver,
        "walnut_dir": str(WALNUT_DIR),
        "walnut_jar": str(walnut_jar),
        "elan_home": str(ELAN_DIR),
        "lean_exe": str(lean_exe),
        "lake_exe": str(lake_exe),
        "lean_version": subprocess.check_output([str(lean_exe), "--version"], env=build_env_with_java(java_home), text=True).strip(),
    }
    manifest = TOOLS_DIR / "manifest.json"
    manifest.write_text(json.dumps(info, indent=2), encoding="utf-8")
    print("[done] Wrote tool manifest:", manifest, flush=True)
    print(json.dumps(info, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

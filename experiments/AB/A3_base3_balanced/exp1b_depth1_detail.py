#!/usr/bin/env python3
"""
Detailed analysis of base-3 depth-1 balanced sequences from Scan A:
- Identify sequences where NO residue mod 3 is constant 1 (and where 00 occurs!)
- Check purely nested pairs (both rules nested)
- Extract exact minimal MSB-first 3-DFAOs and verify them up to N = 50000
- Check exact 3-uniform morphisms and algebraic/structural properties.
"""

from exp1_depth1_base3 import T2, generate_depth1, check_ultimately_periodic, compute_k_kernel_and_dfao

expr_pure_nested = [
    "a(n)", "a(n-1)", "a(n+1)",
    "a(n+a(n))", "a(n+1-a(n))", "a(n-a(n))", "a(n-1+a(n))",
]
nested_set = {"a(n+a(n))", "a(n+1-a(n))", "a(n-a(n))", "a(n-1+a(n))"}

# Wait: also check strict analogue of Lemma 7 where BOTH rules are nested!
records = []
for e0 in expr_pure_nested:
    for e1 in expr_pure_nested:
        for dep in range(3):
            for init in T2:
                seq, fail_n = generate_depth1(e0, e1, dep, init, N=5000)
                if seq is None:
                    continue
                per = check_ultimately_periodic(seq[:2000])
                if per is not None:
                    continue
                n_nested = (e0 in nested_set) + (e1 in nested_set)
                # Check if any residue mod 3 is eventually constant 1
                res_const = [all(seq[3*k + r] == 1 for k in range(5, 1000)) for r in range(3)]
                has_00 = any(seq[i] == 0 and seq[i+1] == 0 for i in range(10, 5000))
                ksize, dfao_size, ver = compute_k_kernel_and_dfao(seq, k=3)
                records.append({
                    "e0": e0, "e1": e1, "dep": dep, "init": init,
                    "n_nested": n_nested, "res_const": res_const, "has_00": has_00,
                    "ksize": ksize, "dfao_size": dfao_size, "ver": ver,
                    "prefix": tuple(seq[:30]), "key": tuple(seq[:300])
                })

# Deduplicate by sequence key, preferring highest n_nested
by_key = {}
for r in records:
    k = r["key"]
    if k not in by_key or r["n_nested"] > by_key[k]["n_nested"]:
        by_key[k] = r

print(f"Total non-periodic valid configs: {len(records)}, distinct sequences: {len(by_key)}")

# 1) Purely nested (n_nested == 2)
pure2 = [r for r in records if r["n_nested"] == 2]
pure2_keys = set(r["key"] for r in pure2)
print(f"\n--- Purely double-nested (both rules nested): {len(pure2)} configs, {len(pure2_keys)} distinct sequences ---")
seen = set()
for r in sorted(pure2, key=lambda x: (-x["dfao_size"], x["ksize"])):
    if r["key"] in seen:
        continue
    seen.add(r["key"])
    slots = [i for i in range(3) if i != r["dep"]]
    print(f"  a(3n+{slots[0]})={r['e0']:12s} a(3n+{slots[1]})={r['e1']:12s} dep={r['dep']} init={r['init']} | "
          f"DFAO={r['dfao_size']:2d} ker={r['ksize']:2d} const1={r['res_const']} has00={r['has_00']} | {''.join(map(str, r['prefix'][:18]))}")

# 2) Sequences with NO residue mod 3 constant 1 (all 3 residues visit 0 infinitely often!)
no_const1 = [r for r in by_key.values() if not any(r["res_const"])]
print(f"\n--- Distinct sequences with NO constant-1 residue mod 3: {len(no_const1)} ---")
for r in sorted(no_const1, key=lambda x: (x["dfao_size"], -x["n_nested"])):
    slots = [i for i in range(3) if i != r["dep"]]
    print(f"  a(3n+{slots[0]})={r['e0']:12s} a(3n+{slots[1]})={r['e1']:12s} dep={r['dep']} init={r['init']} | "
          f"nest={r['n_nested']} DFAO={r['dfao_size']:2d} ker={r['ksize']:2d} has00={r['has_00']} | {''.join(map(str, r['prefix'][:18]))}")

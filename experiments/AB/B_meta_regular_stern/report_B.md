# Research Report B: Meta-Regular Sequences, Grand Unconditional Collapse, Exact Dedekind-$\psi$ Ranks, Exact JSR Polytopes, and the Sharp $i_0 = t$ Phase Boundary (Problems 4 & 5)

**Workspace & Artifacts Directory**: `/data/projects/Sequence/experiments/B_meta_regular_stern/`
**Reference Problem Specification**: `/data/projects/Sequence/problems.md`
**Companion Cross-Agent Result**: `/data/projects/Sequence/experiments/A2_meta_auto_boundary/report_A2.md`

---

## Executive Summary

We systematically resolved **Problems 4 and 5** (meta-regular sequences, the skew-product mechanism linking $k$-regularity to mod-$m$ $k$-automaticity, Stern-type recurrences with mod-$m$ index feedback, exact minimal $2$-kernel ranks, exact Joint Spectral Radius growth exponents, and the sharp boundary separating unconditional $k$-regularity from universal non-$b$-regularity). Combining exact modular Gaussian elimination (mod $10^9+7$ and $10^9+9$), exact `fractions.Fraction` RREF linear representation extraction, Faddeev–LeVerrier characteristic polynomials, constructive MSB-first DFAO compilation, exact Protasov–Guglielmi polytope certification in quadratic number fields $\mathbb{Q}(\sqrt{D})$, and rigorous mathematical proofs, we established five main theorems:

1. **Main Theorem 1 (Skew-Product Equivalence & Grand Unconditional Collapse Theorem — Solving Problems 4.2, 5, and 6.1)**:
   - For any well-defined strictly contractive linear mod-$m$-feedback $k$-meta-regular recurrence (1) (where all RHS linear multipliers $k^{i_{j,\ell}}$ satisfy $i_{j,\ell} < t$ and offsets are bounded),
     $$(a(n))_{n \ge 0} \text{ is } k\text{-regular} \quad \Longleftrightarrow \quad (a(n) \bmod m)_{n \ge 0} \text{ is } k\text{-automatic}.$$
     We give a complete constructive proof of the converse via shift-contraction bounds $C_\pm = \lceil k D_\pm / (k-1) \rceil$ and an explicit MSD-first DFAO block-tensor linear representation $W(n) = e_{q(n)} \otimes U(n)$ (also resolving Problem 6.1 for arbitrary external $k$-automatic switches).
   - **Grand Unconditional Collapse (Theorem 1B)**: Combining our Skew-Product Equivalence Theorem with Agent A2's Theorem 1 (`/data/projects/Sequence/experiments/A2_meta_auto_boundary/report_A2.md`, which proves that every strictly contractive finite-alphabet recurrence is unconditionally $k$-automatic via finite-alphabet multiplexing and $1/k$-contraction of shifted windows), **EVERY well-defined strictly contractive linear mod-$m$-feedback $k$-meta-regular recurrence (1) is UNCONDITIONALLY $k$-regular for EVERY integer modulus $m \ge 2$**.
   - What appears under naive LSB-first $2$-kernel screening as a "modulus phase transition" between $m=2$ and $m=3, 4$ is actually a dramatic **complexity/rank explosion compounded by exponential MSB-to-LSB subset-construction blow-up**: e.g., `Prototype plus` at $m=3$ has a minimal MSB mod-$3$ DFAO of only $15$ states (vs. $223+$ LSB kernel states) and **exact verified $2$-kernel rank $32$**; `W03` at $m=3$ has a $24$-state MSB mod-$3$ DFAO (vs. $401+$ LSB kernel states) and **exact verified $2$-kernel rank $66$**.

2. **Main Theorem 2 (Exact Prototype & Exact Dedekind-$\psi$ Rank Theorem $\operatorname{rank}_2(a_m) = 2\psi(m)$)**:
   The user's exact prototype $a(0)=0, a(1)=1$, $a(2n)=a(n)$, $a(2n+1)=a(n)+a(n+(a(n)\bmod 2))$ is **genuinely unbounded $2$-regular of exact rank $6$**. Embedding it into the infinite mod-$m$ indicator Stern family
   $$a_m(0) = 0, \quad a_m(1) = 1, \quad a_m(2n) = a_m(n), \quad a_m(2n+1) = a_m(n) + a_m\big(n + \mathbf{1}_{m \nmid a_m(n)}\big),$$
   we prove **both** an exact prefix-freezing closed form relative to classical Stern's diatomic sequence $s(n)$ **and** the **exact minimal $2$-kernel rank equality**
   $$\operatorname{rank}_2(a_m) = 2\psi(m) = 2m \prod_{p \mid m} \left(1 + \frac{1}{p}\right) \qquad (\forall m \ge 2),$$
   where $\psi(m) = |\mathbb{P}^1(\mathbb{Z}/m\mathbb{Z})|$ is the Dedekind psi function. The upper bound comes from the $\mathrm{SL}_2(\mathbb{Z})$-action on $\mathbb{P}^1(\mathbb{Z}/m\mathbb{Z})$; the matching lower bound is proved rigorously for all $m \ge 2$ using the exact Hankel annihilation functional $\Omega_w(g) = g(w11) + g(w01) - 3g(w1)$! Computationally verified for all $m \in \{2, \dots, 11\}$.

3. **Main Theorem 3 (Dual Mod-$2$ Stern Sequence $b_2(n)$ — Exact Algebraic JSR Equality)**:
   Inverting the prototype's parity switch gives
   $$b_2(0) = 0, \quad b_2(1) = 1, \quad b_2(2n) = b_2(n), \quad b_2(2n+1) = b_2(n) + b_2\big(n + 1 - (b_2(n) \bmod 2)\big).$$
   We prove in three lines of $\mathbb{F}_2$-algebra that $b_2(n) \bmod 2$ is $2$-automatic ($4$ LSD states), giving exact $2$-regularity of rank $7$. Its summatory average growth matches Stern ($\rho(M_0+M_1) = 3$, exponent $\log_2(3/2) \approx 0.584963$). Using the exact block-triangular decomposition $7 = 4 \oplus 1 \oplus 2$ and an **exact $\mathbb{Q}(\sqrt{17})$ Protasov–Guglielmi extremal polytope norm certificate** ($K = 8$ vertices on the $4 \times 4$ dominant block, $K = 5$ on the $2 \times 2$ Stern quotient block, $104$ exact inclusions verified with zero floating-point error), we prove the **exact non-defective JSR equality** and sharp maximal growth law:
   $$\rho^*(M_0, M_1) = \left(\frac{5 + \sqrt{17}}{2}\right)^{1/3}, \qquad b_2(n) = O\left(n^{\frac{1}{3}\log_2((5+\sqrt{17})/2)}\right), \qquad \limsup_{n \to \infty} \frac{\log b_2(n)}{\log n} = \frac{1}{3} \log_2 \left(\frac{5 + \sqrt{17}}{2}\right) \approx 0.729842.$$

4. **Main Theorem 4 (Systematic Classification of Families B1, B2, B3 & Exact JSR Equality for `V1_TM_Stern`)**:
   Systematic scans of **Family B1** ($2,256$ base-$2$ configs, $306$ verified winners), **Family B2** ($948$ base-$4$ configs, $444$ verified winners), and **Family B3** ($25$ balanced lifts of Campbell–Cloitre's $\mathcal{M}_1, \mathcal{M}_2$ + Thue–Morse-coupled recurrences), audited with a **strict genuine-branching filter**, yielded clean flagship theorems across all growth regimes:
   - Rank-$3$ Hero `W03` ($m=2$) with a 10-line elementary proof ($\rho^* = 3$, $\rho(M_0+M_1) = (3+\sqrt{57})/2$);
   - Rank-$5$ base-$4$ Hero `B2-14` ($m=2$, strictly branching on all four residue classes mod $4$);
   - Balanced unbounded lifts of $\mathcal{M}_2$ spanning logarithmic (`M2_min_lift`, rank $8$, $\max_{n<2^e} a(n) = e-1$), algebraic fractal (`M2_add_c2_2`, rank $8$, exponent $\log_2((1+\sqrt{17})/2) \approx 1.357019$), and multiplicative (`M2_mul3_both`, rank $8$, exponent $\log_2 3$);
   - Thue–Morse-coupled Stern `V1_TM_Stern` ($a(2n)=a(n), a(2n+1)=a(n)+2a(n+(a(n)\bmod 2))+1$, rank $5$, $a(n)\bmod 2 = \mathbf{t}(n)$), for which our exact block-triangular decomposition $5 = 4 \oplus 1$ and **exact $\mathbb{Q}(\sqrt{577})$ Protasov–Guglielmi polytope certificate** ($K = 10$ vertices, $160$ exact inclusions) prove the **exact non-defective JSR equality**:
     $$\rho^*(M_0, M_1) = \left(\frac{25 + \sqrt{577}}{2}\right)^{1/4}, \qquad a_{\mathrm{V1}}(n) = O\left(n^{\frac{1}{4}\log_2((25+\sqrt{577})/2)}\right), \qquad \limsup_{n \to \infty} \frac{\log a_{\mathrm{V1}}(n)}{\log n} = \frac{1}{4}\log_2\left(\frac{25 + \sqrt{577}}{2}\right) \approx 1.153831.$$

5. **Main Theorem 5 (The True Sharp Phase Boundary: $i_0 < t$ Always $k$-Regular vs. $i_0 = t$ Unconditionally Non-$b$-Regular for ALL $b \ge 2$)**:
   Relaxing strict contraction $i_0 < t$ by the smallest possible step to same-level causal mod-$2$ feedback ($i_0 = t = 2$, $m = 2$), the strictly linear-growth ($0 \le B(n) \le n/2$, $B(2^k) = (2^k - (-1)^k)/3$) unbounded integer recurrence
   $$B(0) = B(1) = B(3) = 0, \quad B(2) = 1,$$
   $$B(4n) = B(2n) + 2B(n), \qquad B(4n+1) = B(2n) + (B(4n-1) \bmod 2),$$
   $$B(4n+2) = B(4n+1) + B\big(4n + 1 - (B(2n) \bmod 2)\big) - 2B(2n), \qquad B(4n+3) = B(4n+1) + 2B(n)$$
   (as well as its purely homogeneous Stern-type companion $A(n)$) reduces modulo $2$ identically to Agent A2's Theorem 3 sequence, and is therefore **provably NOT $b$-regular for ANY integer base $b \ge 2$** by Allouche–Shallit (1992, Theorem 2.2) — establishing an airtight, unconditional phase boundary at $i_0 = t$.

---

## 1. Theoretical Foundation: Skew-Product Equivalence and Grand Unconditional Collapse (Problem 4)

### 1.1 Axiomatic Class of Strictly Contractive Mod-$m$-Feedback Recurrences

Let $k \ge 2$, $t \ge 1$, and $m \ge 2$ be integers. Consider a **strictly contractive linear mod-$m$-feedback $k$-meta-regular recurrence** of order $t$: there exist $n_0 \ge 1$, integers $D_-, D_+ \ge 0$, functions
$$c_{j,\ell} : \{0, \dots, m-1\} \to \mathbb{Z}, \qquad d_{j,\ell} : \{0, \dots, m-1\} \to \{-D_-, \dots, D_+\}, \qquad e_j : \{0, \dots, m-1\} \to \mathbb{Z},$$
and intermediate scales $0 \le i_{j,\ell} < t$ (strict contraction!) such that for all $n \ge n_0$ and $0 \le j < k^t$,
$$a(k^t n + j) = \sum_{\ell=1}^{L} c_{j,\ell}\big(a(n) \bmod m\big) a\big(k^{i_{j,\ell}} n + d_{j,\ell}(a(n) \bmod m)\big) + e_j\big(a(n) \bmod m\big), \tag{1}$$
subject to causal well-definedness $0 \le k^{i_{j,\ell}} n + d_{j,\ell}(r) < k^t n + j$ for all $n \ge n_0$ and all $r \in \{0, \dots, m-1\}$.

Because all coefficients $c_{j,\ell}(r), e_j(r)$ are integers, reducing (1) modulo $m$ yields a **closed** $k$-meta-automatic recurrence for the residue sequence $b(n) := a(n) \bmod m \in \{0, \dots, m-1\}$. Thus (1) is a **skew-product dynamical system**: a finite-alphabet base $b(n)$ driving an unbounded linear divide-and-conquer fiber $a(n)$.

### 1.2 Main Theorem 1A (Skew-Product Equivalence) and Main Theorem 1B (Grand Unconditional Collapse)

**Theorem 1A (Skew-Product Equivalence Theorem).**
*Let $(a(n))_{n \ge 0}$ be a well-defined integer sequence satisfying a strictly contractive linear mod-$m$-feedback $k$-meta-regular recurrence (1). Then*
$$(a(n))_{n \ge 0} \text{ is } k\text{-regular} \quad \Longleftrightarrow \quad (a(n) \bmod m)_{n \ge 0} \text{ is } k\text{-automatic}.$$
*Moreover, setting $K = k^t$, if the associated finite shift-tuple $\mathbf{b}(n)$ of $b(n) = a(n) \bmod m$ is recognized by an MSD-first $K$-DFAO with $|Q|$ states and the shift-closed fiber vector $U(n)$ has dimension $D$, then $\dim_{\mathbb{Q}} \operatorname{span}_{\mathbb{Q}} \mathcal{K}_K(a) \le |Q| \cdot D$.*

**Proof.**
($\Longrightarrow$) By Allouche & Shallit (1992, Theorem 2.2; 2003, Theorem 16.1.5), if $(a(n))$ is $k$-regular then $(a(n) \bmod m)$ is $k$-automatic for every integer $m \ge 2$.

($\Longleftarrow$) Assume $b(n) = a(n) \bmod m$ is $k$-automatic. Since $k$-automaticity $\iff$ $K$-automaticity and $k$-regularity $\iff$ $K$-regularity for $K = k^t$ (Allouche & Shallit 1992, Theorem 2.9), it suffices to prove $(a(n))$ is $K$-regular.

*Step 1 (Shift-contraction closure of the fiber vector).* Set $a(n) := 0$ for $n < 0$. First consider $t = 1$ ($K = k$, $i_{j,\ell} = 0$). Define
$$C_- := \left\lceil \frac{k D_-}{k - 1} \right\rceil, \qquad C_+ := \left\lceil \frac{k D_+}{k - 1} \right\rceil, \qquad U(n) := \big(a(n - C_-), \dots, a(n), \dots, a(n + C_+), 1\big)^T \in \mathbb{Z}^D$$
($D = C_- + C_+ + 2$). For any $r \in \{0, \dots, k-1\}$ and $s \in [-C_-, C_+]$, write $kn + r + s = k(n + q) + r'$ with $q = \lfloor (r+s)/k \rfloor$ and $r' \in \{0, \dots, k-1\}$. Applying (1) at $n + q$ (when $n + q \ge n_0$) expresses $a(k(n+q)+r')$ linearly in $1$ and $a(n + q + \delta)$ ($\delta \in [-D_-, D_+]$), with coefficients depending only on $b(n+q)$. Since $(k-1)C_+ \ge k D_+$ and $(k-1)C_- \ge k D_-$,
$$q + \delta \le \left\lfloor \frac{k - 1 + C_+}{k} \right\rfloor + D_+ \le C_+, \qquad q + \delta \ge \left\lfloor \frac{-C_-}{k} \right\rfloor - D_- \ge -C_-.$$
Thus every needed index $n + q + \delta$ and every argument $n + q$ of $b$ lies back inside $[n - C_-, n + C_+]$.

For general $t \ge 2$ ($K = k^t$), include in $U(n)$ all intermediate scales $a(k^i n + s)$ ($0 \le i < t$, $s \in [-k^i C_-, k^i C_+ + k^i - 1]$) together with $1$. Top-down substitution of (1) strictly lowers the scale $i_{j,\ell} < t$ at every step, terminating in at most $t$ steps and expressing every coordinate of $U(Kn + r)$ linearly in $U(n)$ with coefficients determined by a finite tuple $\mathbf{b}_0(n)$ of shifted/scaled copies $b(k^i n + q)$.

*Step 2 (Initial exceptions).* For the finitely many indices $n < N_0 := n_0 + C_-$, $U(Kn + r)$ is a fixed integer vector producible from the constant coordinate $1$ inside $U(n)$ by passing to $\mathbf{b}(n) := (\mathbf{b}_0(n), \min(n, N_0))$, which remains $K$-automatic (Allouche & Shallit 2003, Section 6.8). Hence there exist finite matrix families $M_r(\alpha) \in \mathbb{Z}^{D \times D}$ such that
$$U(Kn + r) = M_r\big(\mathbf{b}(n)\big) U(n) \qquad (\forall n \ge 0, \; \forall r \in \{0, \dots, K-1\}), \tag{2}$$
with $M_0(\mathbf{b}(0)) U(0) = U(0)$.

*Step 3 (MSD-DFAO block-tensor linear representation).* Let $(Q, \{0, \dots, K-1\}, \delta, q_0, \Delta, \tau)$ be an MSD-first $K$-DFAO recognizing $\mathbf{b}(n)$ with leading-zero loop $\delta(q_0, 0) = q_0$ (Allouche & Shallit 2003, Theorem 5.2.1), and let $q(n) = \delta^*(q_0, (n)_K)$. Define $W(n) := e_{q(n)} \otimes U(n) \in \mathbb{Z}^{|Q| D}$ and fixed block matrices $\mathcal{A}_r \in \mathbb{Z}^{(|Q|D) \times (|Q|D)}$ with $(q', q)$-block $M_r(\tau(q))$ if $q' = \delta(q, r)$ and $0$ otherwise. Then $W(Kn + r) = \mathcal{A}_r W(n)$ holds for all $n \ge 0$ and $0 \le r < K$, giving
$$a(n) = (\mathbf{1}_Q^T \otimes e_a^T) W(n) = W(0)^T \mathcal{A}_{w_1}^T \cdots \mathcal{A}_{w_L}^T (\mathbf{1}_Q \otimes e_a),$$
proving $(a(n))$ is $K$-regular (hence $k$-regular) with $\dim_{\mathbb{Q}} \operatorname{span}_{\mathbb{Q}} \mathcal{K}_K(a) \le |Q| \cdot D$. $\blacksquare$

**Theorem 1B (Grand Unconditional Collapse Theorem).**
*Every well-defined strictly contractive linear mod-$m$-feedback $k$-meta-regular recurrence (1) (including arbitrary finite nesting depth inside the mod-$m$ offsets, provided all RHS linear multipliers are powers $k^i$ with $0 \le i < t$) is **UNCONDITIONALLY $k$-regular for EVERY integer modulus $m \ge 2$**.*

**Proof.**
Reducing (1) modulo $m$ yields a well-defined finite-alphabet recurrence over $\mathcal{A} = \{0, \dots, m-1\}$ whose RHS linear multipliers are all powers $k^i$ with $0 \le i \le t - 1$. By Theorem 1 of Agent A2 (`/data/projects/Sequence/experiments/A2_meta_auto_boundary/report_A2.md`, proved via finite-alphabet multiplexing and $1/k$-contraction of shifted windows), the mod-$m$ sequence $b(n) = a(n) \bmod m$ is unconditionally $k$-automatic for every $m \ge 2$. Applying Theorem 1A (Skew-Product Equivalence) immediately yields that $(a(n))_{n \ge 0}$ is $k$-regular. $\blacksquare$

**Corollary 1 (Automatic-Switch Closure — Answering Problem 6.1).**
*The proof of Theorem 1A applies verbatim when $b(n)$ is any externally supplied $k$-automatic sequence. In particular, every automatic-driven Stern recurrence $a(2n) = a(n)$, $a(2n+1) = a(n) + c \cdot a(n + b(n))$ is $2$-regular for every $2$-automatic sequence $b$.*

**Empirical stress test** (`/data/projects/Sequence/experiments/B_meta_regular_stern/exp4_converse_skew.py`):
- All $8$ self-referential recurrences with $a(n) \bmod 2 \equiv \mathbf{t}(n)$ (Thue–Morse) and external Thue–Morse-driven Stern closed to verified exact $2$-regular representations (ranks $4, 5, 6, 10, 11, 13$).
- On `M2_S1_shift_in_diff` ($a(4n)=a(2n+r), a(4n+1)=a(4n)+2a(n+1)+1, a(4n+2)=a(2n+1-r), a(4n+3)=a(4n+2)+2a(n+1)+1$), depth-$8$ screening grew linearly (`[1, 3, 6, 9, 12, 16, 22, 26, 30]`), yet Theorem 1A predicted forced closure; extending to depth $13$ ($N = 524,288$) confirmed exact closure at **rank $40$** (`[1, 3, 6, 9, 12, 16, 22, 26, 30, 34, 38, 40, 40]`).

---

## 2. The Exact Prototype and the Exact Dedekind-$\psi$ Rank Theorem (Problem 5)

### 2.1 Analysis of the User's Exact Prototype

Consider the user's exact prototype recurrence:
$$a(0) = 0, \quad a(1) = 1, \quad a(2n) = a(n), \quad a(2n+1) = a(n) + a\big(n + (a(n) \bmod 2)\big) \quad (n \ge 1). \tag{3}$$
First $32$ terms:
`0, 1, 1, 2, 1, 3, 2, 4, 1, 4, 3, 5, 2, 4, 4, 8, 1, 5, 4, 8, 3, 8, 5, 7, 2, 4, 4, 8, 4, 8, 8, 16`.

Experiment 1 (`/data/projects/Sequence/experiments/B_meta_regular_stern/exp1_prototype.py`) establishes:
- **Genuinely branching**: Both residue classes $r \in \{0, 1\}$ occur infinitely often with $a(n) \neq a(n+1)$.
- **Exact $2$-kernel rank**: $d = 6$, rank profile `[1, 2, 4, 6, 6]`, verified identically against (3) for all $0 \le n < 50,000$.
- **Exact basis & matrices**: $B(n) = (a(n), a(2n+1), a(4n+1), a(4n+3), a(8n+5), a(8n+7))^T$, $B(0) = (0, 1, 1, 2, 3, 4)^T$, $B(2n+r) = A_r B(n)$:
$$A_0 = \begin{pmatrix} 1 & 0 & 0 & 0 & 0 & 0 \\ 0 & 0 & 1 & 0 & 0 & 0 \\ 0 & -1 & 2 & 0 & 0 & 0 \\ 0 & 3 & 1 & -1 & 0 & 0 \\ -2 & -1 & 4 & -2 & 0 & 1 \\ 2 & 10 & -1 & -4 & 1 & 0 \end{pmatrix}, \qquad A_1 = \begin{pmatrix} 0 & 1 & 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 1 & 0 & 0 \\ 0 & 0 & 0 & 0 & 1 & 0 \\ 0 & 0 & 0 & 0 & 0 & 1 \\ 0 & -2 & 0 & 5 & 0 & -1 \\ 0 & 2 & 0 & -5 & 0 & 4 \end{pmatrix}.$$
- **Mod-$2$ DFAO**: Minimal MSB-first $2$-DFAO has $4$ states; minimal LSD-first $2$-kernel has $7$ states.
- **Growth**: $\rho(M_0+M_1) = 3$ (average exponent $\log_2(3/2) \approx 0.584963$); maximal growth is linear ($\max_{2^e \le n < 2^{e+1}} a(n) = 2^e$, attained at $a(2^{e+1}-1) = 2^e$, $\det(xI - M_1) = x^3(x-1)^2(x-2)$).
- **Initial values**: Any odd $a(1)$ gives $a(n) = a(1) a_2(n)$ ($n \ge 1$, rank $6$); even $a(1)$ kills parity feedback and collapses to $a(n) = a(1) \cdot 2^{s_2(n)-1}$ (rank $\le 2$).

### 2.2 Main Theorem 2: Universal Prefix-Freezing and Exact Rank Equality $\operatorname{rank}_2(a_m) = 2\psi(m)$

Writing $a(n) \bmod 2 = \mathbf{1}_{2 \nmid a(n)}$ embeds (3) into the infinite mod-$m$ indicator Stern family ($m \ge 2$):
$$a_m(0) = 0, \quad a_m(1) = 1, \quad a_m(2n) = a_m(n), \quad a_m(2n+1) = a_m(n) + a_m\big(n + \mathbf{1}_{m \nmid a_m(n)}\big) \quad (n \ge 1). \tag{4}$$

**Theorem 2 (Universal Prefix-Freezing and Exact Dedekind-$\psi$ Rank Theorem).**
*Let $s(n)$ be classical Stern's diatomic sequence and let $m \ge 2$ be any integer. Then:*
1. *(Prefix-Freezing Law)* *For every $n \ge 1$, if no binary prefix $q = \lfloor n / 2^e \rfloor$ ($e \ge 0$) of $n$ satisfies $m \mid s(q)$, then $a_m(n) = s(n)$ (and $m \nmid a_m(n)$). Otherwise, letting $q$ be the shortest (most-significant) binary prefix of $n$ with $m \mid s(q)$ and writing $n = 2^e q + j$ ($0 \le j < 2^e$), we have*
   $$a_m(n) = 2^{s_2(j)} s(q),$$
   *where $s_2(j)$ is the binary sum of digits of $j$.*
2. *(Exact Minimal $2$-Kernel Rank)* *For EVERY integer $m \ge 2$, $(a_m(n))_{n \ge 0}$ is unbounded $2$-regular with **exact** $2$-kernel rank*
   $$\operatorname{rank}_2(a_m) = 2\psi(m) = 2m \prod_{p \mid m} \left(1 + \frac{1}{p}\right),$$
   *where $\psi(m) = |\mathbb{P}^1(\mathbb{Z}/m\mathbb{Z})|$ is the Dedekind psi function.*

**Proof.**

**Part 1 (Prefix-Freezing Law by strong induction on $n \ge 1$).**
- *Base $n = 1$*: Only prefix is $q = 1$, $s(1) = 1 \not\equiv 0 \pmod m$, and $a_m(1) = 1 = s(1)$.
- *Even step $2n$*: Binary prefixes of $2n$ are those of $n$ plus $2n$. If $n = 2^e q + j$ froze at $q$, then $2n = 2^{e+1} q + 2j$ has the same shortest freezing prefix $q$ with $s_2(2j) = s_2(j)$, so $a_m(2n) = a_m(n) = 2^{s_2(2j)} s(q)$. If $n$ did not freeze, then $s(2n) = s(n) \not\equiv 0 \pmod m$, so $2n$ does not freeze and $a_m(2n) = s(n) = s(2n)$.
- *Odd step $2n+1$*:
  - If $n = 2^e q + j$ froze at $q$, then $m \mid a_m(n)$ by induction, so $a_m(2n+1) = 2a_m(n) = 2^{s_2(j)+1} s(q) = 2^{s_2(2j+1)} s(q)$.
  - If no prefix of $n$ froze, then $a_m(n) = s(n)$ with $m \nmid a_m(n)$, so $a_m(2n+1) = s(n) + a_m(n+1)$. We claim $a_m(n+1) = s(n+1)$: if $a_m(n+1) \neq s(n+1)$, then by induction $n+1 = 2^e q + j$ ($0 \le j < 2^e$) for a shortest prefix $q$ with $m \mid s(q)$, and $j \ge 1$ (since $j = 0$ would give $a_m(n+1) = 2^0 s(q) = s(2^e q) = s(n+1)$). Subtracting $1$ yields $n = 2^e q + (j - 1)$ with $0 \le j - 1 < 2^e$, so $q$ is also a binary prefix of $n$ with $m \mid s(q)$, contradiction. Hence $a_m(n+1) = s(n+1)$ and $a_m(2n+1) = s(n) + s(n+1) = s(2n+1)$, matching the formula whether $m \mid s(2n+1)$ or not.

**Part 2a (Upper bound $\operatorname{rank}_2(a_m) \le 2\psi(m)$).**
For all $n \ge 1$, $\gcd(s(n), s(n+1)) = 1$ and the Stern column vector $V(n) = (s(n), s(n+1))^T$ evolves in MSB-first binary order via $V(2n) = S_0 V(n)$ and $V(2n+1) = S_1 V(n)$, where
$$S_0 = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}, \qquad S_1 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}.$$
Modulo $m$, $(s(n), s(n+1))$ defines a projective point $\theta(n) = [s(n) : s(n+1)] \in \mathbb{P}^1(\mathbb{Z}/m\mathbb{Z})$ ($|\mathbb{P}^1(\mathbb{Z}/m\mathbb{Z})| = \psi(m)$), with unique freezing point $[0 : 1]$. Let $\mathcal{S}_m := \mathbb{P}^1(\mathbb{Z}/m\mathbb{Z}) \setminus \{[0 : 1]\}$ ($|\mathcal{S}_m| = \psi(m) - 1$). An explicit MSB-first linear representation of $a_m(n)$ requires:
- $1$ initial coordinate for $n = 0$ (`0` loops to itself; `1` enters state $[1:1]$ with vector $(1, 1)$),
- $2$ coordinates $(s(n), s(n+1))$ for each of the $\psi(m) - 1$ active states $\theta \in \mathcal{S}_m$ (applying $S_0$ on `0`, and $S_1$ on `1` unless $\theta = [-1:1]$, in which case $s(n)+s(n+1)$ routes to the absorbing coordinate),
- $1$ absorbing coordinate `FROZEN` (multiplied by $1$ on `0` and by $2$ on `1`).

Total dimension $= 1 + 2(\psi(m) - 1) + 1 = 2\psi(m)$, proving $\operatorname{rank}_2(a_m) \le 2\psi(m)$.

**Part 2b (Matching lower bound $\operatorname{rank}_2(a_m) \ge 2\psi(m)$ via the Hankel functional $\Omega_w$).**
By the Berstel–Reutenauer Hankel theorem, $\operatorname{rank}_2(a_m)$ equals the dimension of the $\mathbb{Q}$-vector space spanned by the right-derivative functions $f_x : \{0, 1\}^* \to \mathbb{Z}$, $f_x(y) := a_m([xy]_2)$, over all binary prefixes $x \in \{0, 1\}^*$. Let $S_w := S_{w_L} \cdots S_{w_1}$ for $w = w_1 \cdots w_L \in \{0, 1\}^*$ (MSB-first left multiplication).

1. *Spanning the $2\psi(m)$ canonical functions.* By Part 1:
   - $x = \varepsilon$ yields $f_\varepsilon(y) = a_m([y]_2)$.
   - The frozen prefix $x_{\mathrm{fr}} = (2^{m-1}+1)_2$ (note $s(2^{m-1}+1) = m$) yields $f_{x_{\mathrm{fr}}}(y) = m \cdot 2^{s_2(y)}$, spanning $\Phi_{\mathrm{fr}}(y) := 2^{s_2(y)}$.
   - Any active prefix $x$ in projective state $\theta \in \mathcal{S}_m$ yields $f_x(y) = s([x]_2) \phi_\theta(y) + s([x]_2+1) \psi_\theta(y)$, where $(\phi_\theta(y), \psi_\theta(y)) := 2^{s_2(y_2)} \cdot (\text{first row of } S_{y_1})$ for the shortest freezing prefix $y_1$ of $y$ from $\theta$ ($y = y_1 y_2$, or $y_1 = y, y_2 = \varepsilon$ if none).
   - **Claim 1**: Every $\theta = [a : b] \in \mathcal{S}_m$ ($1 \le a < m$, $\gcd(a, b, m) = 1$) has two active prefixes whose Stern vectors are linearly independent. *Proof:* By CRT, choose $b' \ge 1$ with $b' \equiv b \pmod m$ and $\gcd(a, b') = 1$ (for each prime $p \mid a$ with $p \nmid m$, require $b' \equiv 1 \pmod p$; primes $p \mid \gcd(a, m)$ already fail to divide $b$). Let $n_1 \ge 1$ be the unique Calkin–Wilf integer with $(s(n_1), s(n_1+1)) = (a, b')$. Since the backward Euclidean algorithm never increases the first coordinate, every binary prefix $q$ of $n_1$ has $1 \le s(q) \le a < m$, so $n_1$ is active in state $\theta$. Setting $n_2 := 2^m n_1$ appends $m$ zeros ($S_0^m$), keeping $s(q) = a < m$ on all new prefixes, so $n_2$ is also active in state $\theta$ with $(s(n_2), s(n_2+1)) = (a, b' + ma)$. Since $\det \begin{pmatrix} a & a \\ b' & b'+ma \end{pmatrix} = ma^2 \neq 0$, the derivatives $f_{(n_1)_2}, f_{(n_2)_2}$ span both $\phi_\theta$ and $\psi_\theta$.

2. *Strong connectivity to $[-1:1]$ inside $\mathcal{S}_m$.* **Claim 2**: For every $\theta = [a:b] \in \mathcal{S}_m$, there exists a word $u \in \{0, 1\}^*$ sending $\theta$ to $[-1:1]$ without visiting $[0:1]$. *Proof:* Let $d = \gcd(a, m) < m$, so $\gcd(b, d) = 1$. By CRT, choose $r \ge 0$ such that for every prime $q \mid m$ with $q \nmid a$, $a + b + r a \not\equiv 0 \pmod q$. Applying $S_0^r$ (never changing $a$, hence never hitting $[0:1]$) yields $[a : b + ra]$, and applying $S_1$ yields $[a' : b']$ with $a' = a + b + ra$. For every prime $p \mid d$, $p \mid a$ and $p \nmid b$, so $p \nmid a'$; for $q \mid m$ with $q \nmid d$, $q \nmid a'$ by choice of $r$. Thus $\gcd(a', m) = 1$ (so $[a':b'] \in \mathcal{S}_m$), and finally $S_0^{r'}$ ($r' \equiv -1 - b'(a')^{-1} \pmod m$) sends $[a':b']$ to $[-1:1]$ without changing $a'$.

3. *Linear independence via the annihilation functional $\Omega_w$.* For any word $w \in \{0, 1\}^*$, define the linear functional on functions $g : \{0, 1\}^* \to \mathbb{Q}$:
   $$\Omega_w(g) := g(w 1 1) + g(w 0 1) - 3 g(w 1).$$
   Direct evaluation on all possible trajectories through $w$ shows:
   - If a trajectory is already frozen at $w$ (so $g(w 1) = 2C, g(w 0 1) = 2C, g(w 1 1) = 4C$), then $\Omega_w(g) = 4C + 2C - 6C = 0$. In particular, $\Omega_w(\Phi_{\mathrm{fr}}) = 0$.
   - If a trajectory is active at $w$ with Stern vector $(u', v')$ and does **not** freeze at $w 1$ ($S_w \eta \neq [-1:1]$), then $g(w1) = u'+v'$, $g(w01) = 2u'+v'$, $g(w11) = u'+2v'$, so $\Omega_w(g) = (u'+2v') + (2u'+v') - 3(u'+v') = 0$.
   - If a trajectory is active at $w$ and **freezes at $w 1$** ($S_w \eta = [-1:1]$), then $g(w11) = 2(u'+v')$, so $\Omega_w(g) = (2u'+2v') + (2u'+v') - 3(u'+v') = u'$.

   Because $S_w$ is a bijection on $\mathbb{P}^1(\mathbb{Z}/m\mathbb{Z})$, at most ONE state $\theta \in \mathcal{S}_m$ satisfies $S_w \theta = [-1:1]$!

   Now suppose there is a linear dependence over $\mathbb{Q}$:
   $$c_\varepsilon f_\varepsilon(y) + c_{\mathrm{fr}} \Phi_{\mathrm{fr}}(y) + \sum_{\eta \in \mathcal{S}_m} \big(\alpha_\eta \phi_\eta(y) + \beta_\eta \psi_\eta(y)\big) = 0 \qquad (\forall y \in \{0, 1\}^*). \tag{5}$$
   For each $\theta \in \mathcal{S}_m$, construct a word $w_\theta$ staying inside $\mathcal{S}_m$ with $S_{w_\theta} \theta = [-1:1]$ as follows:
   - If $\theta \neq [-1:1]$, then $S_1 \theta \in \mathcal{S}_m$ and $S_1 \theta \neq [1:1]$ (since $S_1^{-1}[1:1] = [0:1] \notin \mathcal{S}_m$). By Claim 2 choose $u$ sending $S_1 \theta$ to $[-1:1]$ inside $\mathcal{S}_m$, and set $w_\theta := 1 u$.
   - If $\theta = [-1:1]$, then $S_1 S_0([-1:1]) = S_1([1:0]) = [1:0] \in \mathcal{S}_m$ and $[1:0] \neq [1:1]$ (as $m \ge 2$). By Claim 2 choose $u$ sending $[1:0]$ to $[-1:1]$ inside $\mathcal{S}_m$, and set $w_\theta := 0 1 u$.

   Write $(p_\theta, q_\theta)$ for the first row of $S_{w_\theta}$. Since $S_u$ has $(1,1)$-entry $\ge 1$ and nonnegative entries, both $S_u S_1$ and $S_u S_1 S_0$ satisfy $q_\theta \ge 1$.
   - *Step A ($\alpha_\theta = 0$):* Consider $\widetilde{\Omega}_\theta(g) := \Omega_{0^m w_\theta}(g) - \Omega_{w_\theta}(g)$. Since $f_\varepsilon(0^m y) = f_\varepsilon(y)$, $\widetilde{\Omega}_\theta(f_\varepsilon) = 0$. Since $S_0^m \equiv I \pmod m$ and never hits $[0:1]$, both $\Omega_{0^m w_\theta}$ and $\Omega_{w_\theta}$ annihilate $\Phi_{\mathrm{fr}}$ and every $\phi_\eta, \psi_\eta$ with $\eta \neq \theta$. On $\theta$, $S_{0^m w_\theta} = S_{w_\theta} S_0^m$ has first row $(p_\theta + m q_\theta, q_\theta)$, so applying $\widetilde{\Omega}_\theta$ to (5) gives $(p_\theta + m q_\theta)\alpha_\theta + q_\theta \beta_\theta - (p_\theta \alpha_\theta + q_\theta \beta_\theta) = m q_\theta \alpha_\theta = 0 \implies \alpha_\theta = 0$ for every $\theta \in \mathcal{S}_m$.
   - *Step B ($c_{\mathrm{fr}} = 0$):* With all $\alpha_\eta = 0$, evaluating (5) at $y = \varepsilon$ gives $0 + c_{\mathrm{fr}} \cdot 1 + \sum_\eta \beta_\eta \cdot 0 = 0 \implies c_{\mathrm{fr}} = 0$.
   - *Step C ($\beta_\theta = 0$):* Apply $\Omega_{w_\theta}$ directly to (5). Since $w_\theta = 1 u$ (or $0 1 u$), $f_\varepsilon(w_\theta y) = a_m([1 u y]_2) = (\phi_{[1:1]} + \psi_{[1:1]})(u y)$, so $\Omega_{w_\theta}(f_\varepsilon) = \Omega_u(\phi_{[1:1]} + \psi_{[1:1]})$. Because $S_u$ is a bijection and $[1:1]$ differs from $S_1 \theta$ (respectively $[1:0]$), $S_u([1:1]) \neq [-1:1]$, whence $\Omega_{w_\theta}(f_\varepsilon) = 0$! Thus $\Omega_{w_\theta}$ applied to (5) yields $q_\theta \beta_\theta = 0 \implies \beta_\theta = 0$ for every $\theta \in \mathcal{S}_m$.
   - *Step D ($c_\varepsilon = 0$):* Evaluating (5) at $y = 1$ gives $c_\varepsilon \cdot a_m(1) = c_\varepsilon = 0$.

   Thus all $2\psi(m)$ functions are linearly independent, proving $\operatorname{rank}_2(a_m) \ge 2\psi(m)$ and hence $\operatorname{rank}_2(a_m) = 2\psi(m)$ for all $m \ge 2$. $\blacksquare$

**Experimental cross-check** (`exp1b_verify_am_theorem.py`, `exp5_jsr_and_proofs.py`, `exp8_collapse_and_rank_proof.py`):

| $m$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ | $9$ | $10$ | $11$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Observed minimal $\operatorname{rank}_2(a_m)$ | $6$ | $8$ | $12$ | $12$ | $24$ | $16$ | $24$ | $24$ | $36$ | $24$ |
| Proven exact formula $2\psi(m)$ | $6$ | $8$ | $12$ | $12$ | $24$ | $16$ | $24$ | $24$ | $36$ | $24$ |

---

## 3. Dual Mod-$2^r$ Stern Family $b_{2^r}(n)$ and Exact JSR Polytope Proof for $b_2(n)$

Inverting the parity switch in (3) yields the **dual mod-$2$ Stern sequence** $b_2(n)$:
$$b_2(0) = 0, \quad b_2(1) = 1, \quad b_2(2n) = b_2(n), \quad b_2(2n+1) = b_2(n) + b_2\big(n + 1 - (b_2(n) \bmod 2)\big) \quad (n \ge 1). \tag{6}$$
First $32$ terms:
`0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 4, 2, 5, 3, 6, 1, 2, 2, 4, 2, 6, 4, 6, 2, 7, 5, 10, 3, 6, 6, 7`.

### 3.1 Main Theorem 3: Exact $2$-Regularity and Exact Algebraic Fractal Growth of $b_2(n)$

**Theorem 3 (Dual Mod-$2$ Stern Exact Growth Theorem).**
1. *The parity sequence $p(n) := b_2(n) \bmod 2$ is $2$-automatic with minimal $4$-state LSD DFAO, satisfying for all $n \ge 0$:*
   $$p(2n) = p(n), \qquad p(4n+1) = p(2n+1), \qquad p(8n+3) = 0, \qquad p(8n+7) = p(2n+1).$$
   *Equivalently, for $n \ge 1$, $b_2(n)$ is odd iff in the binary expansion of $n$ (ignoring trailing zeros), the rightmost run of `1`s has odd length and every other maximal run of `1`s has even length.*
2. *$(b_2(n))_{n \ge 0}$ is unbounded $2$-regular of exact $2$-kernel rank $7$, with average growth matching Stern ($\rho(M_0+M_1) = 3$, average exponent $\log_2(3/2) \approx 0.584963$).*
3. *Its linear representation $(M_0, M_1)$ has exact non-defective Joint Spectral Radius*
   $$\rho^*(M_0, M_1) = \left(\frac{5 + \sqrt{17}}{2}\right)^{1/3} \approx 1.65845708,$$
   *and therefore satisfies the sharp maximal growth law*
   $$b_2(n) = O\left(n^{\frac{1}{3}\log_2((5+\sqrt{17})/2)}\right), \qquad \limsup_{n \to \infty} \frac{\log b_2(n)}{\log n} = \frac{1}{3} \log_2 \left(\frac{5 + \sqrt{17}}{2}\right) \approx 0.729842 > \log_2 \varphi \approx 0.694242,$$
   *attained along $n_k = (11(011)^k)_2 = \frac{11 \cdot 8^k - 3}{7}$, where $b_2(n_{k+2}) = 5 b_2(n_{k+1}) - 2 b_2(n_k)$ ($10, 46, 210, 958, 4370, \dots$).*

**Proof.**
*(1)* Reducing (6) modulo $2$ gives $p(2m) = p(m)$ and $p(2m+1) = (1 - p(m))p(m+1)$ for all $m \ge 0$. Using $x^2 = x$ and $x(1-x) = 0$ over $\{0, 1\}$:
- $p(4n+1) = (1 - p(n)) p(2n+1) = (1 - p(n))^2 p(n+1) = p(2n+1)$;
- $p(8n+3) = (1 - p(4n+1)) p(4n+2) = (1 - p(2n+1)) p(2n+1) = 0$;
- $p(8n+7) = (1 - p(4n+3)) p(4n+4) = (1 - (1 - p(2n+1)) p(n+1)) p(n+1) = p(2n+1) p(n+1) = p(2n+1)$.

Thus $\mathcal{K}_2(p) = \{p(n), p(2n+1), p(4n+3), 0\}$ has $4$ states (`0->[0,1], 1->[1,2], 2->[3,1], 3->[3,3]`, outputs `[0,1,0,0]`).

*(2)* By Theorem 1A, $b_2(n)$ is $2$-regular. Exact RREF (`exp1_prototype.py`, `exp6b_window_check.py`) extracts the minimal $7$-dimensional basis $B(n) = (b_2(n), b_2(2n+1), b_2(4n+1), b_2(4n+3), b_2(8n+5), b_2(8n+3), b_2(8n+7))^T$ with $B(0) = (0, 1, 1, 2, 2, 2, 3)^T$ and exact integer matrices $B(2n+r) = A_r B(n)$:
$$A_0 = \begin{pmatrix} 1 & 0 & 0 & 0 & 0 & 0 & 0 \\ 0 & 0 & 1 & 0 & 0 & 0 & 0 \\ 0 & -1 & 2 & 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 & 0 & 1 & 0 \\ 0 & 0 & 2 & -1 & 1 & 0 & 0 \\ 0 & -2 & 2 & 0 & 0 & 1 & 0 \\ 0 & 1 & 0 & 0 & 0 & 1 & 0 \end{pmatrix}, \qquad A_1 = \begin{pmatrix} 0 & 1 & 0 & 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 & 1 & 0 & 0 \\ 0 & 0 & 0 & 0 & 0 & 0 & 1 \\ 0 & 2 & 0 & 4 & 0 & -1 & -1 \\ 0 & 0 & -1 & -1 & 1 & 1 & 1 \\ 0 & 2 & 1 & 3 & -2 & -1 & 1 \end{pmatrix},$$
verified identically against (6) for all $0 \le n < 100,000$. Setting $M_r = A_r^T$, $\det(xI - (M_0+M_1)) = x^7 - 7x^6 + 15x^5 - 6x^4 - 11x^3 + 3x^2 + 11x - 6$ has dominant root $3$.

*(3) Exact JSR lower bound and exact $\mathbb{Q}(\sqrt{17})$ polytope upper bound* (`exp9b_jsr_exact_certs.py`):
- *Lower bound*: $\det(xI - M_{011}) = x^3(x^2 - 5x + 2)(x^2 - 4x + 1)$ has dominant eigenvalue $\lambda = \frac{5 + \sqrt{17}}{2}$, giving $\rho^*(M_0, M_1) \ge \lambda^{1/3}$. Along $n_k = (11(011)^k)_2$, $b_2(n_k)$ equals $10, 46, 210, 958, 4370, \dots$ and obeys $b_2(n_{k+2}) = 5b_2(n_{k+1}) - 2b_2(n_k)$, which has nonzero projection onto the $\lambda$-eigenspace and yields $b_2(n_k) = \Theta(\lambda^k) = \Theta(n_k^{\frac{1}{3}\log_2 \lambda})$.
- *Exact block-triangular decomposition*: The $(M_0, M_1)$-invariant subspace generated by $\ker(M_0)$ has dimension $4$, yielding an exact rational similarity $P \in \mathrm{GL}_7(\mathbb{Q})$ that block-triangularizes $(M_0, M_1)$ into three diagonal blocks $7 = 4 \oplus 1 \oplus 2$:
  - **$1 \times 1$ block**: $\{[1], [0]\}$, with JSR $= 1 < \lambda^{1/3}$.
  - **$2 \times 2$ Stern quotient block**: $Q_0 = \begin{pmatrix} 0 & -1 \\ 1 & 2 \end{pmatrix}$, $Q_1 = \begin{pmatrix} 3 & 4 \\ -1 & -1 \end{pmatrix}$, satisfying $\det(xI - Q_{011}) = x^2 - 4x + 1$ (conjugate to Stern's matrices, JSR $= \varphi < \lambda^{1/3}$; also directly certified in $\mathbb{Q}(\sqrt{17})$ with a $5$-vertex polytope verifying all $8 \times 5 = 40$ inclusions with $\max \|\cdot\|_1 \le 1$).
  - **$4 \times 4$ dominant block**:
    $$B_0 = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 0 & 0 & -1 & 0 \\ 0 & 1 & 2 & 0 \\ 0 & 0 & 0 & 0 \end{pmatrix}, \qquad B_1 = \begin{pmatrix} 0 & 0 & 1/3 & 0 \\ 1 & 0 & 0 & 11 \\ 0 & 0 & 0 & -6 \\ 0 & 1 & 4/3 & 0 \end{pmatrix},$$
    satisfying $\det(xI - B_{011}) = x^2(x^2 - 5x + 2)$.
- *Exact $\mathbb{Q}(\sqrt{17})$ Protasov–Guglielmi certificate*: Seeding with the three exact cyclic-shift eigenvectors of $B_{011}, B_{101}, B_{110}$ in $\mathbb{Q}(\sqrt{17})^4$, the length-$3$ scaled semigroup $\{B_u / \lambda : u \in \{0, 1\}^3\}$ leaves invariant a compact, full-rank centrally symmetric polytope $P = \operatorname{conv}(\pm \mathcal{V})$ with **exactly $K = 8$ extreme vertices** ($4$ in the $(x_2, x_3)$-plane and $4$ in the $(x_1, x_4)$-plane). Every one of the $8 \times 8 = 64$ inclusions $(B_u / \lambda) v_i = \sum_{j=1}^4 \alpha_j v_{k_j}$ is solved and verified in **exact $\mathbb{Q}(\sqrt{17})$ arithmetic** (`QExt` in `exp9_jsr_polytopes.py` & `exp9b_jsr_exact_certs.py`) with exact $\sum |\alpha_j| \le 1$ (exact maximum $1$, achieved at $8$ tight boundary hits).
- Therefore $\|B_w\|_P \le C \lambda^{|w|/3}$ for all $w \in \{0, 1\}^*$, so $\rho^*(B_0, B_1) = \lambda^{1/3}$ is non-defective. Since the remaining blocks have strictly smaller JSR ($1 < \varphi < \lambda^{1/3}$), the block-triangular JSR theorem gives $\|M_w\| = O(\lambda^{|w|/3})$ (no logarithmic factor!), proving both $b_2(n) = O(n^{\frac{1}{3}\log_2 \lambda})$ and $\limsup \frac{\log b_2(n)}{\log n} = \frac{1}{3}\log_2 \lambda$. $\blacksquare$

### 3.2 Power-of-$2$ Generalization $b_m(n)$

For $b_m(2n) = b_m(n)$, $b_m(2n+1) = b_m(n) + b_m(n + \mathbf{1}_{m \mid b_m(n)})$ (`exp1b_verify_am_theorem.py`, `exp6b_window_check.py`): non-powers of $2$ collapse to $2^{s_2(n)-1}$, while powers of $2$ remain genuinely unbounded $2$-regular (verified to $n = 100,000$: $b_2$ rank $7$, $b_4$ rank $13$, $b_8$ rank $21$, consistent with quadratic rank law $r^2 + 3r + 3$).

---

## 4. Systematic Grid Scans: Families B1, B2, B3 and Exact JSR Equality for `V1_TM_Stern`

### 4.1 Family B1: Base-$2$ Stern-Type Mod-$m$ Feedback (`exp2_scan_B1.py`)

Scanning $2,256$ parameter sets $a(2n) = \alpha_0 a(n) + \beta_0 a(n + c_0 + \gamma_0(a(n)\bmod m))$, $a(2n+1) = \alpha_1 a(n) + \beta_1 a(n + c_1 + \sigma_1(a(n)\bmod m))$ ($m \in \{2, 3, 4\}$, $a(0)=0, a(1)=1$) yielded **$306$ unique verified unbounded $2$-regular winners** ($137$ at $m=2$, $101$ at $m=3$, $68$ at $m=4$), every one verified identically to $n = 50,000$.

Selected strictly branching Family B1 Hero winners (`exp6_audit_and_exact.py`, `exp6b_window_check.py`):

| ID | $m$ | Recurrence ($n \ge 1$, $r = a(n)\bmod m$) | Rank $d$ | Min MSB / LSB Mod-$m$ States | $\rho(M_0+M_1)$ | Exact SMP $w$ & Rate | Max Exp $\log_2(\text{rate})$ |
| :--- | :---: | :--- | :---: | :---: | :---: | :--- | :---: |
| **`a_2` (Proto)** | $2$ | $a(2n)=a(n)$, $a(2n+1)=a(n)+a(n+r)$ | $6$ | $4$ / $7$ | $3$ | `1`, $2$ (exact) | $1.000000$ |
| **`b_2` (Dual)** | $2$ | $a(2n)=a(n)$, $a(2n+1)=a(n)+a(n+1-r)$ | $7$ | $4$ / $4$ | $3$ | `011`, $((5+\sqrt{17})/2)^{1/3}$ (**proven**) | $0.729842$ |
| **`W03`** | $2$ | $a(2n)=a(n)+a(n+1-r)$, $a(2n+1)=2a(n)+a(n+1-r)$ | **$3$** | $3$ / $4$ | $(3+\sqrt{57})/2$ | `1`, $3$ (**proven**) | $1.584963$ |
| **`W39`** | $2$ | $a(2n)=a(n)+a(n-1+r)$, $a(2n+1)=2a(n)+a(n+1-r)$ | $5$ | $3$ / $4$ | $5.2426$ | `0`, $3$ | $1.584963$ |
| **`B1_82`** | $2$ | $a(2n)=a(n)+a(n+1-r)$, $a(2n+1)=-a(n)+2a(n+1-r)$ | $7$ | $5$ | $3$ | `01111`, $1.7709$ | $0.824472$ |
| **`B1_163`** | **$3$** | $a(2n)=a(n)$, $a(2n+1)=2a(n)+a(n+1-r)$ | $7$ | $4$ | $4$ | `11`, $\sqrt{6}$ | $1.292481$ |

#### Complete Elementary Proof for the Rank-$3$ Hero `W03` ($m = 2$)

**Theorem 4A (Exact Rank-$3$ Characterization of `W03`).**
*Let $a(0)=0, a(1)=1$, and for $n \ge 1$ define $a(2n) = a(n) + a(n + 1 - (a(n)\bmod 2))$, $a(2n+1) = 2a(n) + a(n + 1 - (a(n)\bmod 2))$. Then $B(n) = (a(n), a(2n), a(2n+1))^T$ satisfies $B(0) = (0, 0, 1)^T$ and $B(2n+r) = A_r B(n)$ for all $n \ge 0$ with*
$$A_0 = \begin{pmatrix} 0 & 1 & 0 \\ 5 & 0 & 0 \\ 4 & 0 & 1 \end{pmatrix}, \qquad A_1 = \begin{pmatrix} 0 & 0 & 1 \\ 0 & 0 & 2 \\ 0 & 0 & 3 \end{pmatrix}.$$
*Moreover, $\limsup_{n\to\infty} \frac{\log a(n)}{\log n} = \log_2 3$ (attained at $a(2^k-1) = 3^{k-1}$) and $\sum_{n < 2^k} a(n) = \Theta(((3+\sqrt{57})/2)^k)$.*

**Proof.**
Strong induction on $n \ge 1$ proves simultaneously: (i) $a(m)$ is odd for all odd $m \ge 1$; (ii) $a(n)$ is odd iff $v_2(n)$ is even; (iii) whenever $a(n)$ is even ($n \ge 1$), $n$ is even, $a(n) = 2a(n/2)$, and $a(n+1) = 3a(n/2) = \frac{3}{2}a(n)$.
- *For $r = 1$*: Since $a(2n+1)$ is always odd, $a(4n+2) = 2a(2n+1)$ and $a(4n+3) = 3a(2n+1)$, giving $B(2n+1) = A_1 B(n)$.
- *For $r = 0$*: $B(0) = A_0 B(0)$. For $n \ge 1$: if $a(n)$ is odd, $a(2n)=2a(n)$ (even) and $a(2n+1)=3a(n)$, so $a(4n) = 5a(n)$ and $a(4n+1) = 7a(n) = 4a(n) + a(2n+1)$; if $a(n)$ is even, by (iii) $a(n+1) = \frac{3}{2}a(n)$, so $a(2n) = \frac{5}{2}a(n)$ (odd) and $a(2n+1) = \frac{7}{2}a(n)$, hence $a(4n) = 2a(2n) = 5a(n)$ and $a(4n+1) = 3a(2n) = \frac{15}{2}a(n) = 4a(n) + a(2n+1)$.

Finally, $\det(xI - (A_0+A_1)) = (x-1)(x^2 - 3x - 12)$ has dominant root $(3+\sqrt{57})/2$, and $\|A_0\|_\infty$ and $A_1^k$ yield $\max_{2^k \le n < 2^{k+1}} a(n) = O(3^k)$ with exact attainment $a(2^k-1) = 3^{k-1}$. $\blacksquare$

### 4.2 Family B2: Base-$4$ Stern-Type Mod-$m$ Feedback & Strict Branching Audit (`exp3_scan_B2_B3.py`, `exp6_audit_and_exact.py`)

Scanning $948$ base-$4$ parameter sets at $m = 2$ yielded $444$ verified $2$-regular winners. Applying our **strict genuine-branching filter** exposed silent no-op feedback degeneracies (`B2-01`, `B2-06`) and isolated **`B2-14`**:
$$a(4n) = a(4n+1) = a(2n+r), \qquad a(4n+2) = a(2n+1-r) + a(n), \qquad a(4n+3) = a(2n+r) + a(n),$$
strictly branching on all four residue classes mod $4$, exact rank $5$, minimal MSB $2$-DFAO size $7$ (LSB size $16$), $\rho(M_0+M_1) = 1+\sqrt{3}$, exact SMP `1` with rate $\varphi$.

### 4.3 Family B3: Balanced Lifts of $\mathcal{M}_1, \mathcal{M}_2$ and Exact JSR Equality for `V1_TM_Stern`

All $25$ balanced unbounded lifts of Campbell–Cloitre's $\mathcal{M}_1, \mathcal{M}_2$, `CC5a`, `CC5b` preserve $a(n) \bmod 2$ identically and are $2$-regular by Theorem 1A, spanning:
- **Logarithmic (`M2_min_lift`, rank $8$)**: $a(4n)=a(2n+r), a(4n+1)=a(4n)+1, a(4n+2)=a(2n+1-r), a(4n+3)=a(4n+2)+1$ has $a(2n+1)-a(2n)=1$ ($n \ge 2$) and exact $\max_{0 \le n < 2^e} a(n) = e - 1$.
- **Algebraic fractal (`M2_add_c2_2`, rank $8$)**: adding $+4a(n)$ to $a(4n)$ and $a(4n+2)$ yields $\rho(M_0+M_1) = 1+\sqrt{17}$ and exact SMP `0` with $\rho(M_0) = (1+\sqrt{17})/2$, so both average and maximal growth exponents equal $\log_2((1+\sqrt{17})/2) \approx 1.357019$.
- **Multiplicative (`M2_mul3_both`, rank $8$)**: $a(4n+1)=3a(4n)+1, a(4n+3)=3a(4n+2)+1$ has $\rho(M_0+M_1) = 4$ and exact SMP `0011` with rate $3$ (exponent $\log_2 3$, attained along `1111(0011)^k` with $a(n)=(3^k-1)/2$).

**Theorem 4B (Exact JSR Equality for Thue–Morse-Coupled Stern `V1_TM_Stern`).**
*Define $a_{\mathrm{V1}}(0) = 0$, $a_{\mathrm{V1}}(1) = 1$, and for $n \ge 1$:*
$$a_{\mathrm{V1}}(2n) = a_{\mathrm{V1}}(n), \qquad a_{\mathrm{V1}}(2n+1) = a_{\mathrm{V1}}(n) + 2 a_{\mathrm{V1}}\big(n + (a_{\mathrm{V1}}(n) \bmod 2)\big) + 1. \tag{7}$$
*Then:*
1. *$a_{\mathrm{V1}}(n) \bmod 2 = \mathbf{t}(n)$ (the Thue–Morse sequence) for all $n \ge 0$, and $a_{\mathrm{V1}}$ is unbounded $2$-regular of exact rank $5$ with $\rho(M_0+M_1) = 4$ (linear average growth).*
2. *Its minimal linear representation $(M_0, M_1)$ has exact non-defective Joint Spectral Radius*
   $$\rho^*(M_0, M_1) = \left(\frac{25 + \sqrt{577}}{2}\right)^{1/4} \approx 2.22503913,$$
   *giving the sharp maximal growth law*
   $$a_{\mathrm{V1}}(n) = O\left(n^{\frac{1}{4}\log_2((25+\sqrt{577})/2)}\right), \qquad \limsup_{n \to \infty} \frac{\log a_{\mathrm{V1}}(n)}{\log n} = \frac{1}{4}\log_2\left(\frac{25 + \sqrt{577}}{2}\right) \approx 1.153831,$$
   *attained along $n_k = (1(0011)^k)_2$ (`67, 1669, 40927, 1003153, ...`, obeying $u_{k+2} = 25 u_{k+1} - 12 u_k + 6$).*

**Proof.**
Reducing (7) modulo $2$ gives $a_{\mathrm{V1}}(2n) \equiv a_{\mathrm{V1}}(n)$ and $a_{\mathrm{V1}}(2n+1) \equiv a_{\mathrm{V1}}(n) + 1 \pmod 2$, proving $a_{\mathrm{V1}}(n) \bmod 2 = \mathbf{t}(n)$. By Theorem 1A, $a_{\mathrm{V1}}$ is $2$-regular; exact RREF (`exp6b_window_check.py`) extracts the exact $5$-dimensional representation verified identically to $n = 50,000$, with $\det(xI - M_{0011}) = x(x-1)(x-9)(x^2 - 25x + 12)$ and dominant eigenvalue $\lambda = \frac{25+\sqrt{577}}{2}$.

For the matching upper bound (`exp9b_jsr_exact_certs.py`), the $(M_0, M_1)$-invariant subspace generated by $\ker(M_0)$ has dimension $4$, giving an exact block-triangular decomposition $5 = 4 \oplus 1$:
- **$1 \times 1$ quotient block**: $\{[1], [1]\}$, with JSR $= 1 < \lambda^{1/4}$.
- **$4 \times 4$ dominant block**:
  $$B_0 = \begin{pmatrix} 0 & 0 & 0 & 5 \\ 0 & 0 & -2 & 0 \\ 0 & 1 & 3 & 0 \\ 0 & 0 & 0 & 1 \end{pmatrix}, \qquad B_1 = \begin{pmatrix} 0 & 0 & 5/4 & 0 \\ 1 & 0 & 0 & 47/5 \\ 0 & 0 & 0 & -12/5 \\ 0 & 1 & 9/4 & 0 \end{pmatrix},$$
  satisfying $\det(xI - B_{0011}) = x(x-9)(x^2 - 25x + 12)$. Seeding with the four exact cyclic-shift eigenvectors of $B_{0011}, B_{1001}, B_{1100}, B_{0110}$ in $\mathbb{Q}(\sqrt{577})^4$, the length-$4$ scaled semigroup $\{B_u / \lambda : u \in \{0, 1\}^4\}$ leaves invariant a compact, full-rank centrally symmetric polytope $P = \operatorname{conv}(\pm \mathcal{V})$ with **exactly $K = 10$ extreme vertices**. All $16 \times 10 = 160$ inclusions $(B_u / \lambda) v_i \in P$ are verified in **exact $\mathbb{Q}(\sqrt{577})$ arithmetic** (`exp9b_jsr_exact_certs.py`) with exact $\max \|\cdot\|_1 = 1$ ($10$ tight hits). Hence $\rho^*(M_0, M_1) = \lambda^{1/4}$ is non-defective, proving both the sharp $O$-bound and exact $\limsup$ equality. $\blacksquare$

---

## 5. The True Dichotomy: Complexity Blow-Up Inside $i_0 < t$ vs. Unconditional Non-$b$-Regularity at $i_0 = t$

### 5.1 Complexity Explosion and Exponential MSB-to-LSB Blow-Up Inside $i_0 < t$

By **Theorem 1B (Grand Unconditional Collapse)**, every strictly contractive mod-$m$-feedback recurrence ($i_{j,\ell} < t$) remains **provably $2$-regular for EVERY modulus $m \ge 2$** — there is NO regularity phase transition across $m = 2 \to 3, 4$ inside $i_0 < t$. Instead, increasing $m$ triggers a rapid **MSB automaton complexity / $2$-kernel rank explosion**, which is dramatically amplified by **exponential MSB-to-LSB subset-construction blow-up** when inspected via naive LSB-first $2$-kernels!

Exact MSB-first minimal $2$-DFAO sizes (compiled constructively via `compile_msb_dfao_B1`/`B2` + Moore minimization and verified on $20,000$ terms in `exp8_collapse_and_rank_proof.py`) vs. LSB-first $2$-kernel sizes and exact verified $2$-regular ranks (`exp9a_inspect_subspaces.py`):

| Recurrence Skeleton ($r = a(n)\bmod m$) | $m$ | Min MSB Mod-$m$ DFAO | LSB Mod-$m$ $2$-Kernel ($e \le 8$) | Exact $2$-Regular Rank $d$ (Verified $50,000$) |
| :--- | :---: | :---: | :---: | :---: |
| **`Prototype plus`**: $a(2n)=a(n)$, $a(2n+1)=a(n)+a(n+r)$ | $2$ | **$4$** | $7$ (closed) | **$6$** (exact, verified) |
| **`Prototype plus`** | $3$ | **$15$** | $223+$ (MSB-to-LSB blow-up!) | **$32$** (exact, verified at $w=512$) |
| **`Prototype plus`** | $4$ | **$59$** | $401+$ (MSB-to-LSB blow-up!) | Finite by Thm 1B ($\ge 85$) |
| **`W03`**: $a(2n)=a(n)+a(n+1-r)$, $a(2n+1)=2a(n)+a(n+1-r)$ | $2$ | **$3$** | $4$ (closed) | **$3$** (exact, verified) |
| **`W03`** | $3$ | **$24$** | $401+$ (MSB-to-LSB blow-up!) | **$66$** (exact, verified) |
| **`W03`** | $4$ | **$70$** | $401+$ (MSB-to-LSB blow-up!) | Finite by Thm 1B ($\ge 194$) |
| **`W39`**: $a(2n)=a(n)+a(n-1+r)$, $a(2n+1)=2a(n)+a(n+1-r)$ | $2$ | **$3$** | $4$ (closed) | **$5$** (exact, verified) |
| **`W39`** | $3$ | **$72$** | $401+$ (`1,3,7,...,255`) | Finite by Thm 1B ($\ge 164$) |
| **`W39`** | $4$ | **$384$** | $401+$ (`1,3,7,...,255`) | Finite by Thm 1B ($\ge 261$) |
| **`B2-14`** (base-$4$ strictly branching) | $2$ | **$7$** | $16$ (closed) | **$5$** (exact, verified) |
| **`B2-14`** | $3$ | **$208$** | $401+$ | Finite by Thm 1B ($\ge 233$) |

**Methodological lesson (Problems 5 & 11.2)**: Naive LSB-first $k$-kernel screening produces massive **false negatives** ("fake kernel explosions" like `Prototype plus` at $m=3$ having $223+$ LSB mod-$3$ states despite a $15$-state MSB DFAO and exact rank $32$, or `W03` at $m=3$ having $401+$ LSB states despite a $24$-state MSB DFAO and exact rank $66$), while small-window rank checks produce **false low-rank plateaus** (`Prototype plus` at $m=3$ closed at $26$ on $w=128$ and $30$ on $w=256$ before hitting its true exact rank $32$ at $w=512$). Exact MSB-first window compilation (Theorem 1B) combined with exact `Fraction` RREF verification on large prefixes eliminates both failure modes completely.

### 5.2 Main Theorem 5: Sharp Phase Boundary at $i_0 = t$ (Unconditional Non-$b$-Regularity for ALL $b \ge 2$)

The Grand Unconditional Collapse Theorem requires strict contraction $i_{j,\ell} < t$. We now prove that this boundary is **razor-sharp**: relaxing $i_0 < t$ by the smallest possible step to same-level causal mod-$2$ feedback ($i_0 = t = 2$, pure base $k = 2$, smallest modulus $m = 2$) immediately breaks $b$-regularity across **EVERY integer base $b \ge 2$**, even while maintaining strictly linear growth $B(n) = \Theta(n)$!

**Theorem 5 (Unconditional Non-$b$-Regular Counterexample at the Same-Level Boundary $i_0 = t = 2$).**
*Define the causal integer sequence $(B(n))_{n \ge 0}$ by $B(0) = B(1) = B(3) = 0$, $B(2) = 1$, and for all $n \ge 1$:*
$$\begin{aligned}
B(4n) &= B(2n) + 2 B(n), \\
B(4n+1) &= B(2n) + \big(B(4n-1) \bmod 2\big), \\
B(4n+2) &= B(4n+1) + B\big(4n + 1 - (B(2n) \bmod 2)\big) - 2 B(2n), \\
B(4n+3) &= B(4n+1) + 2 B(n).
\end{aligned} \tag{8}$$
*Then:*
1. *$(B(n))_{n \ge 0}$ is well-defined, nonnegative, unbounded, and of **strictly linear growth**: $0 \le B(n) \le \frac{1}{2} n$ for all $n \ge 0$, with $B(2^k) = \frac{2^k - (-1)^k}{3}$ for all $k \ge 1$ (so $\limsup_{n\to\infty} B(n)/n \ge 1/3$).*
2. *$(B(n))_{n \ge 0}$ is **NOT $b$-regular for ANY integer base $b \ge 2$**.*

*(Companion purely homogeneous Stern-type counterexample: omitting the $-2B(2n)$ and $2B(n)$ terms and replacing $B(4n+1)$ with $A(4n-1)+A(2n)$ gives the purely additive Stern-type recurrence $A(4n)=A(2n)$, $A(4n+1)=A(4n-1)+A(2n)$, $A(4n+2)=A(4n+1)+A(4n+1-(A(2n)\bmod 2))$, $A(4n+3)=A(4n+1)$, which also satisfies $A(n)\bmod 2 \equiv B(n)\bmod 2$ and is non-$b$-regular for all $b \ge 2$.)*

**Proof.**
*(1) Well-definedness, nonnegativity, and linear growth.*
Causal well-definedness holds because for every $n \ge 1$, all RHS indices satisfy $n, 2n < 4n$, $4n-1 < 4n+1$, and $4n, 4n+1 < 4n+2$. Let $r_1 := B(4n-1) \bmod 2 \in \{0, 1\}$ and $u := B(2n) \bmod 2 \in \{0, 1\}$. We prove $0 \le B(m) \le m/2$ by strong induction on $m$:
- *Base $m \le 3$*: $B(0)=0, B(1)=0, B(2)=1 \le 1, B(3)=0$.
- *Step $4n + j$ ($n \ge 1$)*:
  - $B(4n) = B(2n) + 2B(n) \le n + n = 2n = \frac{4n}{2}$, and $B(4n) \ge 0$.
  - $B(4n+1) = B(2n) + r_1 \in [0, n + 1] \subseteq [0, \frac{4n+1}{2}]$ (since $n \ge 1 \implies n+1 \le 2n$).
  - For $B(4n+2)$:
    - If $u = 0$: $B(4n+2) = 2B(4n+1) - 2B(2n) = 2r_1 \in \{0, 2\} \subseteq [0, 2n+1]$.
    - If $u = 1$: $B(4n+2) = B(4n+1) + B(4n) - 2B(2n) = (B(2n)+r_1) + (B(2n)+2B(n)) - 2B(2n) = 2B(n) + r_1 \in [0, n+1] \subseteq [0, 2n+1]$.
  - $B(4n+3) = B(4n+1) + 2B(n) \in [0, n + 1 + n] = [0, 2n+1] \subseteq [0, \frac{4n+3}{2}]$.

Along powers of $2$, $B(2) = 1$, $B(4) = B(2) + 2B(1) = 1$, and $B(2^{k+2}) = B(2^{k+1}) + 2B(2^k)$ for $k \ge 1$, giving the Jacobsthal numbers $B(2^k) = \frac{2^k - (-1)^k}{3}$.

*(2) Universal non-$b$-regularity.*
Set $a(n) := B(n) \bmod 2 \in \{0, 1\}$. Directly reducing (8) modulo $2$ gives $a(0)=a(1)=a(3)=0$, $a(2)=1$, and for all $n \ge 1$:
- $a(4n) = a(2n)$,
- $a(4n+1) = a(2n) \oplus a(4n-1)$,
- $a(4n+3) = a(4n+1)$,
- $a(4n+2) \equiv B(4n+1) + B(4n + 1 - a(2n)) \pmod 2$:
  - if $a(2n) = 0$, this is $2B(4n+1) \equiv 0 = a(2n) \cdot a(4n-1) \pmod 2$;
  - if $a(2n) = 1$, this is $B(4n+1) + B(4n) \equiv (1 \oplus a(4n-1)) \oplus 1 = a(4n-1) = a(2n) \cdot a(4n-1) \pmod 2$.

Thus $(B(n) \bmod 2)_{n \ge 0}$ coincides **identically** with the sequence of Theorem 3 in Agent A2's report (`/data/projects/Sequence/experiments/A2_meta_auto_boundary/report_A2.md`, Section 4), which is unconditionally proven to be **not $b$-automatic for any integer base $b \ge 2$** (via the Rational Root Theorem on dyadic marker counts $M_k = C_0(3/2)^k + O(1)$ for $b = 2^r$, and Kronecker density plus empty dyadic tails for non-powers of $2$). By Allouche & Shallit (1992, Theorem 2.2), if $(B(n))$ were $b$-regular for any integer base $b \ge 2$, then $(B(n) \bmod 2)$ would be $b$-automatic — contradiction! Hence $(B(n))$ is **not $b$-regular for any integer base $b \ge 2$**. $\blacksquare$

*(Computational verification in `exp9a_inspect_subspaces.py`: verified $B(n) \bmod 2 \equiv a_{\text{Thm 3}}(n)$, $0 \le B(n) \le n/2$, and $B(2^k) = (2^k - (-1)^k)/3$ on all $0 \le n < 131,072$.)*

### Complete Sharp Phase-Boundary Map for Meta-Regular Recurrences

| Structural Regime | Example / Reference | $k$-Regularity / $b$-Regularity Status |
| :--- | :--- | :--- |
| **$i_{j,\ell} < t$, pure base $k$, bounded mod-$m$ offsets** | All of Families B1, B2, B3, `Prototype plus`, `W03`, `W39`, `B2-14`, $a_m$, $b_{2^r}$ | **ALWAYS $k$-regular for EVERY $m \ge 2$** (**Theorem 1B: Grand Collapse**) |
| **$i_0 = t$, pure base $k = 2$, causal mod-$2$ feedback** | $B(n)$ in (8) (strictly linear growth $0 \le B(n) \le n/2$) and homogeneous $A(n)$ | **NOT $b$-regular for ANY integer base $b \ge 2$** (**Theorem 5**) |

---

## 6. Reproducible Code Inventory

All scripts are self-contained Python 3 (stdlib-only) files in `/data/projects/Sequence/experiments/B_meta_regular_stern/`:

- `/data/projects/Sequence/experiments/B_meta_regular_stern/kreg_tools.py` — Two-prime modular Gaussian elimination, BFS $k$-kernel rank profiler, $k$-automatic DFAO kernel builder & verifier, exact `Fraction` RREF linear representation extractor, and denominator-cleared exact integer verifier.
- `/data/projects/Sequence/experiments/B_meta_regular_stern/exp1_prototype.py` — Prototype analysis, initial-value sweep, dual `minus`, and $m = 2, 3, 4, 5$.
- `/data/projects/Sequence/experiments/B_meta_regular_stern/exp1b_verify_am_theorem.py` — Verification of Prefix-Freezing Theorem for $a_m(n)$ ($m = 2 \dots 7$) and dual family $b_m(n)$ ($m = 2 \dots 6$).
- `/data/projects/Sequence/experiments/B_meta_regular_stern/exp2_scan_B1.py` — Full Family B1 grid scan ($2,256$ configs, $306$ verified winners).
- `/data/projects/Sequence/experiments/B_meta_regular_stern/exp3_scan_B2_B3.py` — Family B3 balanced Campbell–Cloitre lifts ($25$ configs) and Family B2 base-$4$ scan ($948$ configs, $444$ verified winners).
- `/data/projects/Sequence/experiments/B_meta_regular_stern/exp4_converse_skew.py` — Converse skew-product stress test (Thue–Morse-coupled recurrences, shifted/multiplicative $\mathcal{M}_2$ lifts, external Thue–Morse-driven Stern).
- `/data/projects/Sequence/experiments/B_meta_regular_stern/exp5_jsr_and_proofs.py` — Projective rank law check ($p = 2, 3, 5, 7, 11$) and $b_{2^r}$ check.
- `/data/projects/Sequence/experiments/B_meta_regular_stern/exp6_audit_and_exact.py` — Strict genuine-branching audit, exact Faddeev–LeVerrier characteristic polynomials, Durand–Kerner spectral radii, and exact SMP search.
- `/data/projects/Sequence/experiments/B_meta_regular_stern/exp6b_window_check.py` — Window-safe ($w = 256, 512$, $N = 262,144$) rank verification and full matrix/DFAO export.
- `/data/projects/Sequence/experiments/B_meta_regular_stern/exp7_verify_proof_identities.py` — Verification of `11(011)^k` trajectory for $b_2$, `W03` proof lemmas, `1(0011)^k` trajectory for `V1_TM_Stern`, and exact growth bounds for Family B3 lifts.
- `/data/projects/Sequence/experiments/B_meta_regular_stern/exp8_collapse_and_rank_proof.py` — Constructive MSB-first minimal $2$-DFAO compiler (Moore minimization), exact verification of `W03` ($m=3$, rank $66$), same-level boundary counterexample $A(n)$, and verification of $\Omega_{w_\theta}$ lower-bound words for $m = 2 \dots 6$.
- `/data/projects/Sequence/experiments/B_meta_regular_stern/exp9a_inspect_subspaces.py` — Exact rank-$32$ verification for `Prototype plus` ($m=3$), verification of linear-growth boundary counterexample $B(n)$ ($0 \le B(n) \le n/2$), and invariant subspace decomposition of `b_2` and `V1_TM_Stern`.
- `/data/projects/Sequence/experiments/B_meta_regular_stern/exp9_jsr_polytopes.py` & `/data/projects/Sequence/experiments/B_meta_regular_stern/exp9b_jsr_exact_certs.py` — Exact `QExt` arithmetic in $\mathbb{Q}(\sqrt{D})$, block-triangular decomposition, cyclic-seeded Protasov–Guglielmi polytope construction, and 100% exact algebraic JSR certification for `b_2` ($K=8$ & $K=5$ in $\mathbb{Q}(\sqrt{17})$) and `V1_TM_Stern` ($K=10$ in $\mathbb{Q}(\sqrt{577})$).

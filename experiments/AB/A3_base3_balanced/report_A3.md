# Problem 3 Report: Base-3 Balanced, Base-9, and Modular Meta-Automatic Sequences

**Workspace & Reproducible Scripts**: All experiments and verification scripts are stored in `/data/projects/Sequence/experiments/A3_base3_balanced/` ([exp1_depth1_base3.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp1_depth1_base3.py), [exp1b_depth1_detail.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp1b_depth1_detail.py), [exp2_base9_zerocarry.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp2_base9_zerocarry.py), [exp3_base9_struct_and_boundary.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp3_base9_struct_and_boundary.py), [exp4_modular_balance.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp4_modular_balance.py), [exp5_deep_checks.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp5_deep_checks.py), [exp6_same_level_S3.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp6_same_level_S3.py), [exp6b_same_level_theorem.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp6b_same_level_theorem.py), [exp7_final_checks.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp7_final_checks.py), [exp8_exact_M2m_complexity.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp8_exact_M2m_complexity.py), [exp9_inspect_RS.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp9_inspect_RS.py), [exp10_verify_universal_theorem.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp10_verify_universal_theorem.py)).

---

## Executive Summary

We resolve all three parts of Problem 3, directly answering and extending the Section 6 open proposal of Campbell and Cloitre (*Meta-Automatic Sequences*, `arXiv:2602.23395`):

1. **Exact Algebra of Base-$3$ Balance & Automaticity Theorem (Section 1)**:
   - Under the base-$3$ binary balance constraint $a(3n) + a(3n+1) + a(3n+2) = 2$ ($a(m) \in \{0,1\}$), we derive the exact algebraic identities over $\mathbb{F}_2$ and $\mathbb{Z}$ for $a(3n + r - a(n))$ and $a(3n + r + a(n))$. Unlike Lemma 6 of Campbell–Cloitre ($a(2n+1-a(n)) = a(2n+1) \oplus a(n)$, which is $\mathbb{F}_2$-affine), the base-$3$ identities are **strictly quadratic (nonlinear) Boolean functions**, e.g.
     $$a(3n+1-a(n)) = a(3n+1) \oplus a(n) a(3n+2), \qquad a(3n+2-a(n)) = a(3n+2) \oplus a(n) a(3n),$$
     and no $\mathbb{F}_2$-affine function agrees with them on the valid domain $T_2 \times \{0,1\}$.
   - We prove a general **Finite-Alphabet Shift-Closure Theorem (Theorem 1.2)**: *every* well-defined finite-alphabet sequence satisfying Campbell–Cloitre's Definition 4 (with $i_k < i_0 \le t$) is **necessarily $q$-automatic** — whether balanced or not — because finiteness of the alphabet forces every nested offset to take finitely many values and therefore reduces the recurrence to a bounded-shift fixed-argument system whose shift window closes under $n \mapsto qn + d$.
   - We prove that **Lemma 7 of Campbell–Cloitre fails dramatically in base $3$**: non-periodic $3$-automatic sequences already arise at **depth $1$** (base-$3$ skeletons), even using purely positive doubly-nested rules with no complements or constants.

2. **Complete Classification of Base-$3$ (Depth-$1$) and Base-$9$ (Depth-$2$) Balanced Families (Sections 2–3)**:
   - **Depth $1$ (Base $3$)**: Exhaustive scan of 441 purely positive configurations yields 169 valid binary-balanced sequences: 33 ultimately periodic and **136 non-periodic $3$-automatic** (**81 distinct sequences**, minimal MSB-first $3$-DFAO sizes $2$ to $10$). We prove exact Boolean identities $a(n+a(n)) = a(n) \wedge a(n+1)$ and $a(n+1-a(n)) = a(n) \vee a(n+1)$, explaining both a **primitive 5-state** doubly-nested sequence $D_1^{\mathrm{prim}}$ and a **6-state** doubly-nested sequence $D_1^{\mathrm{full}}$ in which $00$ occurs infinitely often and all three residues mod $3$ visit $0$ infinitely often.
   - **Depth $2$ (Base $9$, Zero-Carry)**: Parameterizing each balanced triple $(a(3n), a(3n+1), a(3n+2)) \in T_2$ by its unique-zero position $p(n) \in \{0,1,2\}$, we prove the **6-State Closure Theorem (Theorem 3.1)**: every zero-carry base-$9$ balanced rule built from the 8 in-block expressions $\mathcal{E}_8$ reduces to a transition system on $s(n) = (a(n), p(n)) \in \{0,1\} \times \{0,1,2\}$, guaranteeing global well-definedness can be decided finitely and every valid sequence has minimal MSB-first $3$-DFAO of size $\le 7$ ($\le 6$ if consistent at $n=0$, and $\le 6$ whenever dynamically balanced only).
   - **Exhaustive Base-$9$ Enumeration**: Across all **21,233,664** zero-carry rule configurations in $(\mathcal{E}_8^2 \times 3)^3 \times 3$ (156 distinct block maps: 30 structurally valid permutations in $S_3 \times S_3$ plus 126 partially valid maps):
     - **1,637,244** rule configurations (321,078 block-map triples) are globally well-defined (81,000 structurally valid, 240,078 **dynamically valid only** — their reachable orbit avoids failing states).
     - They produce exactly **219,080 distinct non-periodic $3$-automatic sequences**, with minimal MSB-first $3$-DFAO size distribution $\{2: 6,\ 3: 524,\ 4: 12401,\ 5: 65076,\ 6: 106958,\ 7: 34115\}$.
     - **215,782** (98.5%) strictly require nesting (impossible with plain non-nested rules in $\mathcal{E}_8$), and **140,847** are strictly dynamically balanced. Unlike base $2$ ($\mathcal{M}_1, \mathcal{M}_2$ have affine transition monoids of size $\le 24$), the quadratic base-$3$ nonlinearity yields non-affine transition monoids up to size $1900$ on 6 states.
   - **Boundary-Crossing Base-$9$ ($r=0$, $a(3n-a(n))$)**: Allowing $a(3n-a(n)) \in \{a(3n-1), a(3n)\}$ breaks the 7-state barrier, producing verified $3$-DFAOs up to **16 states** (verified up to $450{,}000$ terms).

3. **Modular Balance over $\mathbb{Z}/m\mathbb{Z}$, Rigidity of Lemma 6, Universal Fibonacci-Digit Theorem, and Non-Automatic Same-Level Boundary (Sections 4–5)**:
   - **Rigidity of Lemma 6 (Theorem 4.1)**: Under modular sum-balance $\sum_{r=0}^{b-1} a(bn+r) \equiv c \pmod m$ on $\mathcal{A} = \mathbb{Z}/m\mathbb{Z}$, a non-constant nested evaluation $a(bn + \phi(a(n)))$ is $\mathbb{Z}/m\mathbb{Z}$-affine **if and only if $b = m = 2$**. For prime $b = m = p$, sum-balance cancels the unique top-degree monomial $(\sum u_r) x^{p-1}$, dropping the interpolation degree from $p$ to $p-1$ (quadratic for $p = 3$, yielding 27-state non-affine $3$-DFAOs over $\mathbb{F}_3^3$).
   - **True Affine Generalization — AP-Balance & Universal Fibonacci-Digit Theorem (Theorem 4.2 & 4.3)**: For general $m \ge 2$, the condition that splits off from $b=m=2$ balance and preserves exact $\mathbb{Z}/m\mathbb{Z}$-linearization is **arithmetic-progression (AP) balance**: $a(mn+r) \equiv a(mn) + d r \pmod m$. In base $3$ ($d=1$), all $6^3 = 216$ rules in the $\mathbb{F}_3$-analogue of Campbell–Cloitre's Table 1 yield 1 periodic and 215 non-periodic $3$-automatic sequences (214 distinct, minimal DFAO sizes $3$ to $10$). Its crown jewel $\mathcal{M}_2^{(m)}$ ($a(m^2 n + mk + r) \equiv a(mn + a(n)) + r \pmod m$) has constant linear part $A = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{Z}/m\mathbb{Z})$ of order equal to the **Pisano period $\pi(m)$**, giving the universal closed-form digit formula
     $$\mathcal{M}_2^{(m)}(n) \equiv \sum_{j \ge 0} F_{j-1} d_j \pmod m \qquad \Big(n = \sum_{j \ge 0} d_j m^j\Big).$$
     For $m = 3$, $\pi(3) = 8$, giving a 9-state minimal $3$-DFAO with period-8 Fibonacci weights $(1,0,1,1,2,0,2,2)$ (verified on $0 \le n < 90{,}000$) and two-slope factor complexity $p(n+1) - p(n) \in \{6, 9\}$.
   - **Breaking Definition 4 ($i_0 = t+1$, Same-Level Feedback) Yields Non-Automatic Sequences (Section 5)**: When we allow same-level balanced nesting $p(n) = \sigma_{a(n)}(p(n-1))$ ($\sigma_0, \sigma_1 \in S_3$, $a(3n+r) = \mathbf{1}_{r \ne p(n)}$), an exhaustive scan of all 108 systems reveals a sharp **group-theoretic phase transition**:
     - Whenever $\langle \sigma_0, \sigma_1 \rangle \le S_3$ is **abelian** (48 systems), **100%** are provably $3$-automatic or periodic (Theorem 5.1).
     - When $\langle \sigma_0, \sigma_1 \rangle = S_3$ is **non-abelian**, 37 systems exhibit exponential $3$-kernel explosion; in particular, the 1-line structurally binary-balanced recurrence
       $$a(3n) = a(3n-1-a(n)), \qquad a(3n+1) = a(3n-2-a(n)), \qquad a(3n+2) = 2 - a(3n) - a(3n+1), \qquad a(0..2) = (0,1,1)$$
       satisfies $p(n) \equiv 2 - a(n) - p(n-1) \pmod 3$, has saturated $2$-, $3$-, $5$-, and $6$-kernel growth, and exhibits **quadratic factor complexity $p(n) \approx 0.48 n^2$** ($p(80) = 3032$), strongly refuting $k$-automaticity for *every* base $k \ge 2$ (since every $k$-automatic sequence has $p(n) = O(n)$).

---

## 1. Algebraic Scrutiny of Campbell–Cloitre's Base-3 Balance Proposal

### 1.1 Exact Algebraic Identities and Proof of Nonlinearity

In Section 6 of `arXiv:2602.23395`, Campbell and Cloitre propose replacing the binary balance constraint $a(2n) + a(2n+1) = 1$ with the base-$3$ binary balance constraint
$$a(3n) + a(3n+1) + a(3n+2) = 2, \qquad a(m) \in \{0, 1\} \quad (n \ge 0),$$
noting that it gives rise to expressions $a(3n + r - a(n))$ and remarking that *"the analogue of Lemma 6 converts each such expression into a fixed-argument expression."*

We now make this remark algebraically precise and pinpoint where **nonlinearity** enters. Let $u_0 = a(3n)$, $u_1 = a(3n+1)$, $u_2 = a(3n+2)$, and $x = a(n)$. The balance constraint restricts $(u_0, u_1, u_2)$ to the $3$-element set
$$T_2 = \{(0, 1, 1),\ (1, 0, 1),\ (1, 1, 0)\} \subset \{0, 1\}^3.$$
Notice that $T_2$ is **not** an affine subspace of $\mathbb{F}_2^3$ (its cardinality is $3$, not a power of $2$). Over $\mathbb{F}_2$ (where $\oplus$ denotes addition mod $2$ and juxtaposition denotes multiplication/AND), every triple $(u_0, u_1, u_2) \in T_2$ satisfies two relations:
1. The linear parity identity $u_0 \oplus u_1 \oplus u_2 = 0$, equivalently
   $$u_0 \oplus u_1 = u_2, \qquad u_1 \oplus u_2 = u_0, \qquad u_0 \oplus u_2 = u_1.$$
2. The quadratic exclusion constraint $(1 \oplus u_0)(1 \oplus u_1) = 0$ (ruling out $(0,0,0)$), equivalently $u_0 u_1 = 1 \oplus u_2$ (and cyclically $u_1 u_2 = 1 \oplus u_0$, $u_0 u_2 = 1 \oplus u_1$).

**Proposition 1.1 (Base-$3$ Balance Identities and Non-Affineness).**
Let $a: \mathbb{N}_0 \to \{0,1\}$ satisfy $a(3n) + a(3n+1) + a(3n+2) = 2$ for all $n \ge 0$, and let $p(n) \in \{0,1,2\}$ denote the unique index such that $a(3n + p(n)) = 0$. Then for every $n \ge 0$:
1. Over $\mathbb{F}_2$, the four in-block nested expressions satisfy the exact **quadratic** Boolean identities:
   $$\begin{aligned}
   a(3n + 1 - a(n)) &= a(3n+1) \oplus a(n) a(3n+2), \\
   a(3n + 2 - a(n)) &= a(3n+2) \oplus a(n) a(3n), \\
   a(3n + a(n)) &= a(3n) \oplus a(n) a(3n+2), \\
   a(3n + 1 + a(n)) &= a(3n+1) \oplus a(n) a(3n).
   \end{aligned}$$
2. Over $\mathbb{Z}$, each is quadratic: $a(3n + r - a(n)) = a(3n+r) + a(n)(a(3n+r-1) - a(3n+r))$ for $r \in \{1, 2\}$.
3. In terms of $p(n) \in \mathbb{F}_3 = \{0,1,2\}$, we have $a(3n + k) = \mathbf{1}_{k \ne p(n)} \equiv (k - p(n))^2 \pmod 3$, hence
   $$a(3n + r - a(n)) = \mathbf{1}_{p(n) \ne r - a(n)} \equiv (r - a(n) - p(n))^2 \pmod 3 \qquad (r \in \{1, 2\}).$$
4. **Non-affineness**: None of the four expressions in (1) agrees on $T_2 \times \{0,1\}$ with any $\mathbb{F}_2$-affine function $c \oplus \alpha_0 u_0 \oplus \alpha_1 u_1 \oplus \alpha_2 u_2 \oplus \beta x$.

*Proof.* For any binary sequence (even without balance), case analysis on $x = a(n) \in \{0,1\}$ gives $a(3n+r-x) = u_r \oplus x(u_r \oplus u_{r-1})$. Applying the balance parity relation $u_1 \oplus u_0 = u_2$ (for $r=1$) and $u_2 \oplus u_1 = u_0$ (for $r=2$) yields (1); the $+a(n)$ identities follow identically. Statements (2) and (3) are direct checks on the three elements of $T_2$. For (4), consider $f(u_0, u_1, u_2, x) = u_1 \oplus x u_2 = a(3n+1-x)$. If $f$ agreed with an $\mathbb{F}_2$-affine function on $T_2 \times \{0,1\}$, then the discrete derivative $f(u, 1) \oplus f(u, 0)$ would equal the constant $\beta \in \mathbb{F}_2$ for all $u \in T_2$. However, for $u = (1,1,0) \in T_2$ we have $f(u,1) \oplus f(u,0) = u_2 = 0$, whereas for $u = (1,0,1) \in T_2$ we have $f(u,1) \oplus f(u,0) = u_2 = 1$, a contradiction. The same argument holds for the other three expressions. $\square$

**Clarification of Campbell–Cloitre's Section 6 Remark**: Two distinct facts are bundled in Campbell–Cloitre's Lemma 6 for base $2$:
- *(i) De-nesting to a fixed-argument expression*: This holds trivially for *any* finite-alphabet sequence (even unbalanced!), via case-splitting $a(3n+r-a(n)) = (1-a(n)) a(3n+r) + a(n) a(3n+r-1)$. The base-$3$ balance constraint simplifies $u_r \oplus u_{r-1}$ to the single remaining coordinate $u_{3 - (2r-1)}$, giving the compact quadratic formulas in Proposition 1.1(1).
- *(ii) Linearization to an $\mathbb{F}_2$-affine transition system*: This **fails** in base $3$. Whereas in base $2$ the factor $u_1 \oplus u_0 \equiv 1$ is constant (so $x(u_1 \oplus u_0) = x$ is linear), in base $3$ the factor $u_1 \oplus u_0 = u_2$ varies over $\{0,1\}$, making the de-nested expression genuinely **quadratic**.

**Duality with Sum $= 1$**: Setting $\bar{a}(n) = 1 - a(n)$ gives an exact bijection between sequences satisfying $a(3n)+a(3n+1)+a(3n+2) = 2$ and sequences satisfying $\bar{a}(3n)+\bar{a}(3n+1)+\bar{a}(3n+2) = 1$, under which $a(3n+r-a(n)) = 1 - \bar{a}(3n+(r-1)+\bar{a}(n))$. Thus all structural results for sum $= 2$ dualize verbatim to sum $= 1$.

---

### 1.2 Automaticity of All Finite-Alphabet Definition-4 Recurrences

Before classifying base-$3$ and base-$9$ families, we establish a structural theorem that immediately clarifies which nested recurrences can *ever* be non-$q$-automatic.

**Theorem 1.2 (Finite-Alphabet Shift-Closure Theorem).**
Let $\mathcal{A} \subset \mathbb{N}_0$ be a finite alphabet and $q \ge 2$. Every well-defined sequence $U: \mathbb{N}_0 \to \mathcal{A}$ that is $q$-meta-automatic in the sense of Definition 4 of Campbell–Cloitre (`arXiv:2602.23395`) — i.e., for all $n \ge n_0$ and $0 \le j < q^{t+1}$, $U(q^{t+1} n + j)$ is a function of $U(n-a), \dots, U(n+b)$ and finitely many nested terms $U(q^{i_0} n + j_0 + \sum_{k=1}^v c_k U(q^{i_k} n + j_k))$ with $i_k < i_0 \le t$ — is **$q$-automatic** (whether balanced or not).

*Proof.* Since $\mathcal{A}$ is finite, each inner offset $\Delta(n) = j_0 + \sum_{k=1}^v c_k U(q^{i_k} n + j_k)$ takes values in a finite integer set $I \subset \mathbb{Z}$. Hence each nested term $U(q^{i_0} n + \Delta(n))$ is a fixed function of the finitely many fixed-argument terms $\{U(q^{i_k} n + j_k)\}_{k=1}^v \cup \{U(q^{i_0} n + \delta)\}_{\delta \in I}$. Writing each constant shift $\delta = q^{i_0} m + r$ ($0 \le r < q^{i_0}$), there exist integers $M_0 \ge 0$ and $n_1 \ge \max(n_0, M_0)$ and functions $F_j$ such that for all $n \ge n_1$ and $0 \le j < q^{t+1}$,
$$U(q^{t+1} n + j) = F_j\Big(\big(U(q^i(n+m) + r)\big)_{0 \le i \le t,\ |m| \le M_0,\ 0 \le r < q^i}\Big).$$
Choose $M = 2(n_1 + M_0 + 2)$. For all $n \ge M$, define the finite state tuple
$$X(n) = \big(U(q^i(n+m) + r)\big)_{0 \le i \le t,\ -M \le m \le M,\ 0 \le r < q^i} \in \mathcal{A}^D,$$
where $D = (2M+1)(q^{t+1}-1)/(q-1)$. Let $d \in \{0, \dots, q-1\}$ and consider any entry $(i, m, r)$ of $X(qn+d)$, namely $U(q^i(qn+d+m)+r)$. Writing $d+m = q m' + d'$ with $0 \le d' < q$, we have
$$q^i(qn+d+m)+r = q^{i+1}(n+m') + (q^i d' + r), \qquad 0 \le q^i d' + r < q^{i+1}.$$
Because $q \ge 2$ and $M = 2(n_1 + M_0 + 2)$, we have the strict contraction bounds
$$-\left\lceil \frac{M}{q} \right\rceil \le m' \le \left\lfloor \frac{M-1}{q} \right\rfloor + 1,$$
which satisfy $|m'| \le M$, $n + m' \ge M - \lceil M/q \rceil \ge n_1$, and $|m' + m_0| \le M$ whenever $|m_0| \le M_0$.
- If $i < t$, then $(i+1, m', q^i d' + r)$ is already a coordinate of $X(n)$.
- If $i = t$, then $j' = q^t d' + r \in \{0, \dots, q^{t+1}-1\}$ and $n+m' \ge n_1$, so $U(q^{t+1}(n+m')+j')$ equals $F_{j'}$ applied to coordinates of $X(n)$ with shifts $m' + m_0 \in [-M, M]$.

Thus $X(qn+d) = \Phi_d(X(n))$ for all $n \ge M$ and $d \in \{0, \dots, q-1\}$. Adjoining the finite prefix states $\{0, 1, \dots, M-1\}$ (with transition $k \mapsto qk+d$ if $qk+d < M$, else $X(qk+d)$) yields an explicit finite MSB-first base-$q$ DFAO computing $U(n)$ for all $n \ge 0$. $\square$

**Consequence for Problem 3**: Every well-defined base-$3$ or base-$9$ recurrence of the form $a(3^t n + j) = f_j(\dots, a(3^i n + r \pm a(3^{i'} n + s)), \dots)$ with $i' < i < t$ is guaranteed to be $3$-automatic (its $3$-kernel cannot explode). Non-$3$-automatic balanced sequences can arise *only* when a hypothesis of Definition 4 is broken — for instance, by allowing **same-level feedback** ($i_0 = t+1$, as we demonstrate with an explicit quadratic-complexity counterexample in Section 5) or unbounded alphabets.

---

## 2. Failure of Lemma 7 in Base 3: Exhaustive Depth-1 Classification

In base $2$, Lemma 7 of Campbell–Cloitre proves that the depth-$1$ balanced nested recurrences $a(2n) = a(n+a(n))$ and $a(2n) = a(n+1-a(n))$ (with $a(2n+1) = 1 - a(2n)$) both collapse to ultimately $2$-periodic sequences. We prove that this collapse is a base-$2$ artifact and fails completely in base $3$.

### 2.1 Depth-1 Boolean Identities and Why Base $3$ Differs from Base $2$

For *any* binary sequence $a: \mathbb{N}_0 \to \{0,1\}$, direct case analysis on $a(n) \in \{0,1\}$ yields four exact Boolean identities:
$$\begin{aligned}
a(n + a(n)) &= a(n) \wedge a(n+1), & a(n + 1 - a(n)) &= a(n) \vee a(n+1), \\
a(n - a(n)) &= a(n) \wedge a(n-1), & a(n - 1 + a(n)) &= a(n) \vee a(n-1).
\end{aligned}$$
In base $2$ with $a(2m) + a(2m+1) = 1$, every adjacent pair $(a(2m), a(2m+1))$ contains a $0$, so $a(2m + a(2m)) = a(2m) \wedge a(2m+1) = 0$ identically, triggering the collapse in Lemma 7. In base $3$ with $a(3m) + a(3m+1) + a(3m+2) = 2$, by contrast:
- $a(3m) \wedge a(3m+1) = 1 - a(3m+2)$ does **not** vanish (it equals $1$ whenever $p(m) = 2$),
- $a(3m+1) \wedge a(3m+2) = 1 - a(3m)$ does **not** vanish (it equals $1$ whenever $p(m) = 0$),
- **Forbidding $000$**: No three consecutive terms $(a(n-1), a(n), a(n+1))$ can all be $0$, because any three consecutive indices span at most two $3$-blocks, each containing a unique $0$. Hence $a(n+1-a(n)) + a(n-1+a(n)) = (a(n) \vee a(n+1)) + (a(n-1) \vee a(n)) \in \{1, 2\}$ holds **identically** for every base-$3$ balanced sequence!

### 2.2 Exhaustive Depth-1 Scans and Two Doubly-Nested Theorems

In [exp1_depth1_base3.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp1_depth1_base3.py) and [exp1b_depth1_detail.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp1b_depth1_detail.py), we exhaustively scanned depth-$1$ base-$3$ balanced skeletons: for $n \ge 1$, two chosen residues mod $3$ are assigned expressions $(E_0, E_1)$ and the third (dependent) residue is set to $2 - E_0 - E_1$, across all $3$ choices of dependent slot and all $3$ initial triples $(a(0),a(1),a(2)) \in T_2$.

| Scan | Expression Pool | Total Configs | Valid ($\in \{0,1\}$) | Ultimately Periodic | Non-Periodic $3$-Automatic | Distinct Non-Periodic | Min MSB-First $3$-DFAO Sizes |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| **Scan A** (pure positive) | $\{a(n), a(n\pm 1), a(n\pm a(n)), a(n\pm(1-a(n)))\}$ (7) | 441 | 169 | 33 | 136 | **81** | $\{2:4, 3:19, 4:12, 5:11, 6:15, 7:9, 8:3, 9:5, 10:3\}$ |
| **Scan A (both nested)** | $\{a(n+a(n)), a(n+1-a(n)), a(n-a(n)), a(n-1+a(n))\}$ (4) | 144 | 45 (non-per) | — | 45 | **23** | $3$ to $7$ |
| **Scan B** (with $0, 1, 1-a(\cdot)$) | Full 16 depth-$1$ expressions | 2,304 | 876 | 226 | 650 | **224** | $\{2:6, 3:26, 4:36, 5:40, 6:33, 7:34, 8:28, 9:17, 10:4\}$ |

All 650 non-periodic sequences in Scan B were verified directly against their exact minimal MSB-first base-$3$ DFAOs up to $n = 12{,}000$ (with zero unverified cases). In particular, we highlight two structurally well-defined, purely positive, **doubly-nested** depth-$1$ counterexamples to a base-$3$ Lemma 7 (verified in [exp5_deep_checks.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp5_deep_checks.py) and [exp7_final_checks.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp7_final_checks.py)):

**Theorem 2.1 (Failure of Lemma 7 in Base $3$ — Two Canonical Depth-$1$ Doubly-Nested Sequences).**
1. **Primitive $5$-state sequence $D_1^{\mathrm{prim}}$**: Define $a(0)=1, a(1)=0, a(2)=1$, and for $n \ge 1$,
   $$a(3n+1) = a(n + a(n)), \qquad a(3n+2) = a(n + 1 - a(n)), \qquad a(3n) = 2 - a(3n+1) - a(3n+2).$$
   Then $a$ is globally well-defined, binary-balanced ($a(3n)+a(3n+1)+a(3n+2) = 2$), avoids $00$ (so $a(3n+2) = 1$ for all $n \ge 0$), and is a **non-periodic $3$-automatic** sequence computed by a **primitive (strongly connected) $5$-state** MSB-first base-$3$ DFAO with outputs $\tau = (1,0,1,0,1)$ and transitions
   $$0 \mapsto 012, \quad 1 \mapsto 030, \quad 2 \mapsto 142, \quad 3 \mapsto 012, \quad 4 \mapsto 120.$$
2. **Full-residue $6$-state sequence $D_1^{\mathrm{full}}$**: Define $a(0)=1, a(1)=1, a(2)=0$, and for $n \ge 1$,
   $$a(3n+1) = a(n + 1 - a(n)), \qquad a(3n+2) = a(n - 1 + a(n)), \qquad a(3n) = 2 - a(3n+1) - a(3n+2).$$
   Because no base-$3$ balanced sequence can contain $000$, $a(3n+1) + a(3n+2) \in \{1,2\}$ holds structurally for all $n \ge 1$. Starting from $(1,1,0)$ creates $a(2)=a(3)=0$, which propagates so that $00$ occurs infinitely often and **all three residue classes mod $3$ take the value $0$ infinitely often**. The sequence is non-periodic and $3$-automatic, with minimal $6$-state MSB-first $3$-DFAO ($\tau = (1,1,0,0,1,0)$, $3$-uniform morphism $0 \mapsto 012$, $1 \mapsto 314$, $2 \mapsto 454$, $3 \mapsto 442$, $4 \mapsto 544$, $5 \mapsto 544$), prefix `110011101110011011011011011...`, and sparse factor complexity $p(1..25) = (2,4,6,8,11,14,17,19,20,21,\dots,33,35,37,39)$. (By contrast, the other two initial triples $(1,0,1)$ and $(0,1,1)$ never form $00$ and collapse to the periodic tail $(011)^\omega$.)

---

## 3. Exhaustive Classification of Base-9 Balanced Meta-Automatic Families

We now treat the depth-$2$ (base-$9$) balanced skeleton — the direct base-$3$ analogue of Campbell–Cloitre's base-$4$ skeleton `a(4n), a(4n+1), a(4n+2), a(4n+3)` in Table 1.

### 3.1 Parameterization and the 6-State Closure Theorem

In base $9$, each $n \ge 0$ produces three balanced $3$-blocks $(a(9n+3k), a(9n+3k+1), a(9n+3k+2)) \in T_2$ for $k \in \{0, 1, 2\}$. Consider the natural zero-carry expression pool $\mathcal{E}_8$ of all positive expressions whose indices stay inside $\{n, 3n, 3n+1, 3n+2\}$:
$$\mathcal{E}_8 = \big\{a(n),\ a(3n),\ a(3n+1),\ a(3n+2),\ a(3n+a(n)),\ a(3n+1-a(n)),\ a(3n+1+a(n)),\ a(3n+2-a(n))\big\}.$$
Each block $k \in \{0, 1, 2\}$ chooses a pair $(E_{k,0}, E_{k,1}) \in \mathcal{E}_8^2$ and a dependent slot $d_k \in \{0, 1, 2\}$ assigned $2 - E_{k,0} - E_{k,1}$, yielding $(8^2 \times 3)^3 \times 3 = 21{,}233{,}664$ total rule configurations (with $3$ choices of initial triple $p(0) \in \{0,1,2\}$).

Unlike base $2$ (where $a(2n+1) = 1 - a(2n)$ is always binary), well-definedness here is nontrivial: $2 - E_{k,0}(n) - E_{k,1}(n) \in \{0,1\}$ holds if and only if $E_{k,0}(n)$ and $E_{k,1}(n)$ are **not both $0$**. Let $s(n) = (a(n), p(n)) \in \{0,1\} \times \{0,1,2\}$ be the $6$-element state recording $a(n)$ and the unique-zero index $p(n)$ of $(a(3n), a(3n+1), a(3n+2))$.

**Theorem 3.1 (6-State Closure & Structural vs. Dynamic Balance for Zero-Carry Base-$9$ Systems).**
1. Every block rule $(E_0, E_1, d)$ built from $\mathcal{E}_8$ induces a deterministic partial map $\Phi: \{0,1\} \times \{0,1,2\} \to \{0,1,2\} \cup \{\mathsf{FAIL}\}$, where $\Phi(x, p) = \mathsf{FAIL}$ iff $E_0 = E_1 = 0$ at state $(x, p)$.
2. **Exact Classification of Structurally Balanced Block Maps**: A block rule from $\mathcal{E}_8$ has $\Phi(x, p) \ne \mathsf{FAIL}$ for *all* $6$ states $(x,p)$ **if and only if** $E_0 = a(3n + \phi_0(a(n)))$ and $E_1 = a(3n + \phi_1(a(n)))$ with $\phi_0(x) \ne \phi_1(x)$ for both $x \in \{0,1\}$ (in particular, $a(n)$ can never appear in a structurally balanced pair from $\mathcal{E}_8$). Equivalently, the block applies an $a(n)$-controlled permutation $\sigma_{a(n)} \in S_3$ to $p(n)$:
   $$p(3n + k) = \sigma_{k, a(n)}\big(p(n)\big).$$
   Of the $36$ pairs in $S_3 \times S_3$, exactly **30** are realized by $\mathcal{E}_8$ (the $6$ excluded pairs swap $0 \leftrightarrow 2$, which would require step $\pm 2 a(n)$), and **24** of these $30$ are realized using only Campbell–Cloitre's $-a(n)$ pool $\{a(3n+r), a(3n+r-a(n))\}$.
3. **Global Well-Definedness & Automaton Bound**: For *any* zero-carry base-$9$ recurrence $(\Phi_0, \Phi_1, \Phi_2)$ from $\mathcal{E}_8$ with initial triple $p(0)$, the state obeys
   $$s(3n + k) = \big(\mathbf{1}_{k \ne p(n)},\ \Phi_k(s(n))\big) \qquad (n \ge 1,\ k \in \{0, 1, 2\}),$$
   with $s(1) = (\mathbf{1}_{1 \ne p(0)}, \Phi_1(s(0)))$ and $s(2) = (\mathbf{1}_{2 \ne p(0)}, \Phi_2(s(0)))$. Consequently:
   - The sequence stays in $\{0,1\}$ for *all* $n \ge 0$ **if and only if** no state reachable from $s(0)$ under this $6$-state graph hits $\mathsf{FAIL}$.
   - Every globally well-defined sequence is **$3$-automatic** with minimal MSB-first base-$3$ DFAO of size **at most $6$** if consistent at $n=0$ ($\Phi_0(s(0)) = p(0)$), and **at most $7$** otherwise (one transient initial state for $n=0$).
   - **Dynamic-Balance Size Ceiling**: Every sequence that is *dynamically balanced only* (at least one $\Phi_k$ has a $\mathsf{FAIL}$ state, which must therefore be unreachable) has at most $5$ reachable states in $\{0,1\} \times \{0,1,2\}$, hence minimal MSB-first $3$-DFAO of size **at most $6$** (never $7$).

*Proof.* Every expression in $\mathcal{E}_8$ depends only on $(a(n), p(n))$. The zero-set $Z(a(n)) = \{(0,0),(0,1),(0,2)\}$ intersects $Z(E)$ for every $E \in \mathcal{E}_8$, so structural validity requires both $E_0, E_1$ to be $3n$-level selections $a(3n+\phi_i(x))$ with disjoint zero-sets, i.e. $\phi_0(x) \ne \phi_1(x)$ for $x \in \{0,1\}$, which forces the third slot to be the remaining index of $\{0,1,2\}$ and induces a permutation $\sigma_x \in S_3$ on $p(n)$. The transition formula for $s(3n+k)$ follows directly from $a(3n+k) = \mathbf{1}_{k \ne p(n)}$ and the definition of $\Phi_k$. If $\Phi_0(s(0)) = p(0)$, then $s(0)$ itself loops on digit $0$, giving at most $6$ reachable states; otherwise a single transient initial state looping on $0$ and transitioning to $s(1), s(2)$ on digits $1, 2$ yields at most $7$ states (and at most $5 + 1 = 6$ when at least one of the $6$ states is forbidden by $\mathsf{FAIL}$). $\square$

### 3.2 Exhaustive Enumeration Results (All 21,233,664 Zero-Carry Configs)

Using exact block-map deduplication ([exp2_base9_zerocarry.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp2_base9_zerocarry.py) and [exp3_base9_struct_and_boundary.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp3_base9_struct_and_boundary.py)), the 192 single-block rules from $\mathcal{E}_8$ collapse to **156 distinct non-empty block maps** (30 structurally valid + 126 partially valid). Exhaustive evaluation of all $156^3 \times 3 = 11{,}389{,}248$ block-map triples (covering all $21{,}233{,}664$ rule configurations) yields the following exact census (with exact periodicity verification up to period $750$ confirmed with $0$ hidden periodic sequences in [exp5_deep_checks.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp5_deep_checks.py), since any ultimately periodic sequence from a $\le 7$-state base-$3$ DFAO has minimal period $3^e m \le 729$):

| Subclass (Zero-Carry Base $9$, $\mathcal{E}_8$) | Block-Map Configs | Distinct Non-Periodic Seqs | Min MSB-First $3$-DFAO Size Distribution |
| :--- | ---: | ---: | :--- |
| **All valid** ($1{,}637{,}244$ rule configs) | 321,078 | — | — |
| Ultimately periodic | 10,151 | — | — |
| **All non-periodic $3$-automatic** ($1{,}604{,}713$ rule configs) | **310,927** | **219,080** | $\{2:6,\ 3:524,\ 4:12401,\ 5:65076,\ 6:106958,\ 7:34115\}$ |
| Structurally valid ($30^3 \times 3 = 81{,}000$ total) | 81,000 | **78,233** | $\{2:6,\ 3:122,\ 4:1133,\ 5:9588,\ 6:33269,\ 7:34115\}$ |
| Dynamically valid only (orbit avoids $\mathsf{FAIL}$) | 240,078 | **141,758** | $\{2:6,\ 3:522,\ 4:11621,\ 5:55920,\ 6:73689\}$ (zero of size 7!) |
| Strictly dynamically balanced (impossible structurally) | — | **140,847** | $\{3:402,\ 4:11268,\ 5:55488,\ 6:73689\}$ |
| Achievable without nesting (`min_nest == 0`) | — | **3,298** | (includes all 6 size-2 sequences) |
| **Strictly requiring nesting** (impossible with plain $\mathcal{E}_8$) | — | **215,782** | $\{3:308,\ 4:11773,\ 5:63902,\ 6:105768,\ 7:34031\}$ |

**Key Structural Findings**:
1. **Explosive Nesting Expressivity**: Over **98.5%** (215,782 of 219,080) of distinct zero-carry base-$9$ balanced sequences *strictly require* nested rules. Even within the 81,000 structurally valid triples, plain rules generate only 618 sequences whereas nested rules generate 77,615 strictly new sequences.
2. **Non-Affine Transition Monoids & Absence of Simple Bit-Mask Formulas**: Among the 30 structurally valid block maps, 9 are cyclic-shift maps $p' \equiv p + c_0 + d x \pmod 3$. When $d = 0$ on all three blocks (non-nested), $p(n)$ reduces to a base-$3$ digit sum mod $3$ and $a(n) = \mathbf{1}(d_0 \ne p(0) + \sum_{j \ge 1} c_{d_j} \bmod 3)$. As soon as $d \ne 0$, the feedback $x = \mathbf{1}_{k \ne p} \equiv (k-p)^2 \pmod 3$ is quadratic, destroying affine closure and generating large non-abelian transition monoids (e.g., $|\mathrm{Mon}| = 27$ on 3 states, $43$ on 4 states, $431$ on 5 states, and **$1900$ on 6 states**, compared to $|\mathrm{Mon}| \le 24$ for Campbell–Cloitre's $\mathcal{M}_1, \mathcal{M}_2$).
3. **Representative Campbell–Cloitre $-a(n)$ Examples (Consistent at $n=0$, Structurally Balanced, Strictly Requiring Nesting)**:
   - **3-state hero (`B9-Size3`)**: Initial $(a(0),a(1),a(2)) = (1,0,1)$ ($p(0)=1$), blocks:
     - $9n+0..2$: $(2 - \text{sum},\ a(3n+2-a(n)),\ a(3n+1-a(n)))$
     - $9n+3..5$: $(a(3n+2),\ a(3n+1-a(n)),\ 2 - \text{sum})$
     - $9n+6..8$: $(2 - \text{sum},\ a(3n+1-a(n)),\ a(3n+2))$
     - Minimal $3$-DFAO ($|\mathrm{Mon}| = 27$): $\tau = (1,0,1)$, $3$-uniform morphism $0 \mapsto 012$, $1 \mapsto 021$, $2 \mapsto 100$. Prefix `101110011101011110110101101...`, factor complexity $p(1..15) = (2,4,7,11,16,24,33,41,49,57,64,70,76,83,90)$, $\#\mathrm{RS}(n) \in \{6,7,8,9\}$ for $n \ge 5$.
   - **4-state hero (`B9-Size4`)**: Initial $(1,0,1)$, blocks $(a(3n+1-a(n)), a(3n+2-a(n)), \text{dep})$, $(a(3n+1-a(n)), \text{dep}, a(3n+2-a(n)))$, $(\text{dep}, a(3n+a(n)), a(3n+1+a(n)))$. Minimal $3$-DFAO: $\tau = (1,0,1,0)$, morphism $0 \mapsto 010$, $1 \mapsto 023$, $2 \mapsto 201$, $3 \mapsto 100$. Prefix `101110101101110011101110101...`, $p(1..15) = (2,4,7,10,13,18,24,30,35,40,45,50,56,62,69)$.
   - **6-state hero (`B9-Size6`)**: Initial $(1,0,1)$, all three blocks doubly nested in $\{a(3n+1-a(n)), a(3n+2-a(n))\}$:
     - $9n+0..2$: $(\text{dep},\ a(3n+2-a(n)),\ a(3n+1-a(n)))$
     - $9n+3..5$: $(a(3n+2-a(n)),\ a(3n+1-a(n)),\ \text{dep})$
     - $9n+6..8$: $(a(3n+1-a(n)),\ a(3n+2-a(n)),\ \text{dep})$
     - Minimal $3$-DFAO: $\tau = (1,0,1,1,0,0)$, morphism $0 \mapsto 010$, $1 \mapsto 122$, $2 \mapsto 324$, $3 \mapsto 403$, $4 \mapsto 035$, $5 \mapsto 253$. Prefix `101011101011110110101011101...`, $p(1..15) = (2,4,7,11,16,23,33,43,53,63,75,90,108,126,143)$.

### 3.3 Boundary-Crossing Base-9 Rules ($r = 0$: $a(3n - a(n))$)

When $r = 0$ is included in Campbell–Cloitre's expression $a(3n + r - a(n))$, the term $a(3n - a(n)) \in \{a(3n-1), a(3n)\}$ crosses into the previous $3$-block $3(n-1)+2$. By Theorem 1.2, every valid sequence remains $3$-automatic, but the $6$-state barrier of Theorem 3.1 no longer applies because the state must also track neighboring block positions $p(n-1)$. In [exp3_base9_struct_and_boundary.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp3_base9_struct_and_boundary.py) and [exp7_final_checks.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp7_final_checks.py), scanning boundary-crossing combinations yields 187 distinct non-periodic sequences with verified minimal MSB-first $3$-DFAOs of sizes $4$ through **$16$**. For example, with initial prefix `011 110 101` and blocks
- $9n+0..2$: $(a(3n), a(3n+1), 2 - \text{sum})$,
- $9n+3..5$: $(a(3n+1-a(n)), a(3n+2-a(n)), 2 - \text{sum})$,
- $9n+6..8$: $(2 - \text{sum}, a(3n+1-a(n)), a(3n-a(n)))$,

the sequence is verified up to $n = 450{,}000$ to be generated by an exact **16-state** minimal MSB-first base-$3$ DFAO (`exp7_final_checks.py`).

---

## 4. Modular Balance over $\mathbb{Z}/m\mathbb{Z}$ and the True Affine Generalization of Lemma 6

### 4.1 Rigidity Theorem: When Does Modular Sum-Balance Linearize?

Consider an $m$-letter alphabet $\mathcal{A} = \mathbb{Z}/m\mathbb{Z} = \{0, 1, \dots, m-1\}$ ($m \ge 2$), base $b \ge 2$, and the modular sum-balance constraint
$$\sum_{r=0}^{b-1} a(bn + r) \equiv c \pmod m \qquad (n \ge 0).$$
Write $u_r = a(bn + r) \in \mathbb{Z}/m\mathbb{Z}$ and $x = a(n) \in \mathbb{Z}/m\mathbb{Z}$.

**Theorem 4.1 (Rigidity of Lemma 6 under Modular Sum-Balance).**
Let $b \ge 2$, $m \ge 2$, $c \in \mathbb{Z}/m\mathbb{Z}$, and let $\phi: \mathbb{Z}/m\mathbb{Z} \to \{0, \dots, b-1\}$ be any non-constant indexing function.
1. The nested term $a(bn + \phi(a(n))) = u_{\phi(x)}$ agrees with a $\mathbb{Z}/m\mathbb{Z}$-affine function $\alpha_0 + \beta x + \sum_{r=0}^{b-1} \gamma_r u_r \pmod m$ on all tuples satisfying $\sum_{r=0}^{b-1} u_r \equiv c \pmod m$ **if and only if $b = 2$ and $m = 2$**.
2. **Degree Drop for Prime $b = m = p$**: When $b = m = p$ is prime and $\phi(x) = x$, Lagrange interpolation over $\mathbb{F}_p$ gives
   $$a(pn + a(n)) \equiv \sum_{r=0}^{p-1} u_r \big(1 - (x - r)^{p-1}\big) \equiv u_0 + \dots - \Big(\sum_{r=0}^{p-1} u_r\Big) x^{p-1} \pmod p.$$
   Without balance, $a(pn+a(n))$ has total degree $p$ over $\mathbb{F}_p$. Imposing $\sum_{r=0}^{p-1} u_r \equiv c \pmod p$ cancels the unique degree-$p$ monomial $(\sum u_r) x^{p-1}$ to $-c x^{p-1}$, reducing the total degree from $p$ to **$p - 1$**. In particular, for $b = m = 3$:
   $$a(3n + a(n)) \equiv u_0 + (u_2 - u_1) x - c x^2 \pmod 3,$$
   which is **strictly quadratic** (degree $2$, purely bilinear when $c = 0$), never affine.

*Proof.* For (1), choose $x_1, x_2 \in \mathbb{Z}/m\mathbb{Z}$ with $i = \phi(x_1) \ne \phi(x_2) = j$. If $u_{\phi(x)}$ were affine on $H_c = \{u \in (\mathbb{Z}/m\mathbb{Z})^b : \sum u_r \equiv c\}$, then subtracting the identities at $x_1$ and $x_2$ would force $u_i - u_j \equiv \beta(x_1 - x_2) \pmod m$ to be constant on $H_c$. If $b \ge 3$, pick $k \notin \{i, j\}$; changing $(u_i, u_k) \mapsto (u_i + 1, u_k - 1)$ preserves $H_c$ while shifting $u_i - u_j$ by $+1 \not\equiv 0 \pmod m$, a contradiction. If $b = 2$, then $u_1 \equiv c - u_0$, so $u_0 - u_1 \equiv 2 u_0 - c \pmod m$, which is independent of $u_0 \in \mathbb{Z}/m\mathbb{Z}$ iff $2 \equiv 0 \pmod m$, i.e. $m = 2$. Statement (2) follows directly from Fermat's Little Theorem: $\mathbf{1}_{x = r} = 1 - (x - r)^{p-1}$ in $\mathbb{F}_p[x]$, whose leading term is $-x^{p-1}$ for every $r \in \mathbb{F}_p$; for $p = 3$, expanding $(1-x^2) u_0 + (-x^2-x) u_1 + (-x^2+x) u_2$ gives the displayed formula. $\square$

### 4.2 True $\mathbb{Z}/m\mathbb{Z}$-Affine Generalization: AP-Balance and the Universal Fibonacci-Digit Family $\mathcal{M}_2^{(m)}$

Inspection of the $p = 3$ formula $a(3n+a(n)) \equiv u_0 + (u_2 - u_1) x - (u_0 + u_1 + u_2) x^2 \pmod 3$ immediately reveals *which* balance condition actually linearizes $a(mn + a(n))$ over $\mathbb{Z}/m\mathbb{Z}$: we need $u_r - u_{r-1} \equiv d \pmod m$ to be constant! For $m = 2$, sum-balance ($u_0 + u_1 \equiv 1$) and arithmetic-progression (AP) balance ($u_1 - u_0 \equiv 1$) coincide; for $m \ge 3$, they bifurcate.

**Theorem 4.2 (AP-Balance Linearization).**
Let $m \ge 2$ and $d \in \mathbb{Z}/m\mathbb{Z}$. If $a: \mathbb{N}_0 \to \mathbb{Z}/m\mathbb{Z}$ satisfies the **AP-balance constraint**
$$a(mn + r) \equiv a(mn) + d r \pmod m \qquad (0 \le r < m,\ n \ge 0),$$
then every in-block nested evaluation linearizes **exactly** over $\mathbb{Z}/m\mathbb{Z}$:
$$a(mn + a(n)) \equiv a(mn) + d a(n) \pmod m, \qquad a(mn + m - 1 - a(n)) \equiv a(mn + m - 1) - d a(n) \pmod m.$$
Moreover, when $m$ is odd (such as $m = 3$), AP-balance automatically implies modular sum-balance $\sum_{r=0}^{m-1} a(mn+r) \equiv 0 \pmod m$.

**Theorem 4.3 (Universal Fibonacci-Digit Family $\mathcal{M}_2^{(m)}$ and Pisano Period).**
For any integer $m \ge 2$, define $\mathcal{M}_2^{(m)}: \mathbb{N}_0 \to \mathbb{Z}/m\mathbb{Z}$ by $\mathcal{M}_2^{(m)}(r) = r$ for $0 \le r < m$ and, for all $n \ge 0$, $0 \le k, r < m$ (with $(n, k) \ne (0, 0)$),
$$\mathcal{M}_2^{(m)}(m^2 n + m k + r) \equiv \mathcal{M}_2^{(m)}\big(mn + \mathcal{M}_2^{(m)}(n)\big) + r \pmod m.$$
Let $s(n) = (\mathcal{M}_2^{(m)}(n), \mathcal{M}_2^{(m)}(mn)) \in (\mathbb{Z}/m\mathbb{Z})^2$. Then:
1. **Exact Affine Transition System**: For all $n \ge 0$ and $0 \le k < m$,
   $$s(mn + k) \equiv A s(n) + \begin{pmatrix} k \\ 0 \end{pmatrix} \pmod m, \qquad A = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{Z}/m\mathbb{Z}).$$
2. **Closed-Form Fibonacci-Digit Formula**: Writing the base-$m$ expansion $n = \sum_{j \ge 0} d_j m^j$ ($d_j \in \{0, \dots, m-1\}$),
   $$\mathcal{M}_2^{(m)}(n) \equiv \sum_{j \ge 0} F_{j-1} d_j \pmod m,$$
   where $(F_j)_{j \ge -1} = (1, 0, 1, 1, 2, 3, 5, \dots)$ is the Fibonacci sequence, whose weights mod $m$ are purely periodic with period equal to the **Pisano period $\pi(m)$**.
3. **Minimal Base-$m$ DFAO**: $\mathcal{M}_2^{(m)}$ is $m$-automatic with minimal MSB-first base-$m$ DFAO of exactly **$m^2$ states** (for $m = 2$, $4$ states with $\pi(2) = 3$; for $m = 3$, **$9$ states** with $\pi(3) = 8$).

*Proof.* By induction, $\mathcal{M}_2^{(m)}$ satisfies AP-balance with $d = 1$ (since $n=0, k=0$ gives $(0,1,\dots,m-1)$ and every other $(n,k)$ shifts by $+r$). Applying Theorem 4.2 gives $\mathcal{M}_2^{(m)}(mn + \mathcal{M}_2^{(m)}(n)) \equiv \mathcal{M}_2^{(m)}(mn) + \mathcal{M}_2^{(m)}(n) \pmod m$. Since $s(0) = (0,0)$ is fixed under $k = 0$, for every $n \ge 0$ and $k \in \{0,\dots,m-1\}$ we obtain $s(mn+k) = (\mathcal{M}_2^{(m)}(mn)+k,\ \mathcal{M}_2^{(m)}(n)+\mathcal{M}_2^{(m)}(mn)) = A s(n) + (k, 0)^T \pmod m$. Unrolling MSB-first from $s(0) = (0,0)$ yields $s(n) \equiv \sum_{j \ge 0} A^j (d_j, 0)^T \pmod m$. By induction on $j \ge 0$, $A^j = \begin{pmatrix} F_{j-1} & F_j \\ F_j & F_{j+1} \end{pmatrix}$, whose $(1,1)$-entry is $F_{j-1}$. Extracting the first coordinate yields (2). For minimality (3), $s(k) = (k, 0)$ and $s(m k + r) = (r, k)$, so every state $(r, k) \in (\mathbb{Z}/m\mathbb{Z})^2$ is reached at $n = m k + r$; and two states $(x, y), (x', y')$ agree on output $\implies x = x'$, and agree after reading digit $0$ on output $\implies y = y'$. Thus all $m^2$ states are pairwise inequivalent. $\square$

### 4.3 Computational Classification of $\mathbb{F}_3$ AP-Balance, $\mathbb{F}_3$ Sum-Balance, and Mixed $(b=2, m=3)$

All three modular balance regimes were classified in [exp4_modular_balance.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp4_modular_balance.py), [exp5_deep_checks.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp5_deep_checks.py), and [exp7_final_checks.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp7_final_checks.py):

1. **AP-Balance over $\mathbb{F}_3$ ($6^3 = 216$ rules, exact $\mathbb{F}_3$-analogue of Campbell–Cloitre Table 1)**:
   - Skeleton: $a(9n + 3k + r) \equiv F_k(n) + r \pmod 3$ with $F_k \in \{a(n), a(3n), a(3n+1), a(3n+2), a(3n+a(n)), a(3n+2-a(n))\}$ and $a(0)=0$.
   - Result: Exactly **1** ultimately periodic sequence ($F_0 = F_1 = F_2 = a(3n)$) and **215 non-periodic $3$-automatic** sequences (**214 distinct**), with minimal MSB-first $3$-DFAO size distribution $\{3:1,\ 4:2,\ 6:10,\ 7:20,\ 8:10,\ 9:95,\ 10:76\}$.
   - **$\mathcal{M}_2^{(3)}$** ($F_0=F_1=F_2=a(3n+a(n))$): Verified with **0 mismatches** on $0 \le n < 90{,}000$ against $\sum_{j \ge 0} F_{j-1} d_j \bmod 3$ (weights $(1,0,1,1,2,0,2,2)$ of period $\pi(3) = 8$). Its minimal $9$-state $3$-DFAO has $\tau = (0,1,2,0,1,2,0,1,2)$ and primitive $3$-uniform morphism
     $$0 \mapsto 012, \ 1 \mapsto 345, \ 2 \mapsto 678, \ 3 \mapsto 453, \ 4 \mapsto 786, \ 5 \mapsto 120, \ 6 \mapsto 867, \ 7 \mapsto 201, \ 8 \mapsto 534.$$
     Remarkably, its factor complexity $p_{\mathcal{M}_2^{(3)}}(n)$ up to $n = 90$ exhibits **only two slopes** $p(n+1) - p(n) \in \{6, 9\}$ (exact analogue of $\{2, 4\}$ for $\mathcal{M}_2$!), switching cleanly at base-$3$ breakpoints: slope $6$ on $[1,9]$, $9$ on $[10,17]$, $6$ on $[18,27]$, $9$ on $[28,45]$, $6$ on $[46,81]$, $9$ on $[82,89]$, with $p(3^k) = 3, 15, 51, 183, 561$ ($k = 0..4$).
   - **Order-6 Constant-Linear Partner**: Setting $F_0 = F_1 = F_2 = a(3n+2-a(n))$ yields constant linear part $A' = \begin{pmatrix} 0 & 1 \\ 2 & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{F}_3)$ of **order $6$**, minimal $10$-state $3$-DFAO (transient at $n=0$), and an explicit period-$6$ digit formula $a(n) \equiv \sum_{j=0}^{L-1} (u_j d_j + 2 v_j) \pmod 3$ where $(u_j, v_j) = (1,0), (0,1), (2,1), (2,0), (0,2), (1,2)$ (verified with $0$ mismatches on $1 \le n < 90{,}000$).

2. **Sum-Balance over $\mathbb{F}_3$ ($a(3n)+a(3n+1)+a(3n+2) \equiv c \pmod 3$, quadratic 27-state space)**:
   - Unlike binary sum $= 2$, modular sum-balance over $\mathbb{F}_3$ is **always well-defined** (zero $\mathsf{FAIL}$ states!), with state space $s(n) = (a(n), a(3n), a(3n+1)) \in \mathbb{F}_3^3$ of size $27$ and genuinely quadratic transitions (Theorem 4.1(2)).
   - Scanning 256 base-$9$ rules with Block $0 = (a(3n), a(3n+1))$ and Blocks $1, 2 \in \{a(n), a(3n), a(3n+a(n)), a(3n+2-a(n))\}^2$ yields:
     - $c = 0$: **209** distinct non-periodic $3$-automatic sequences, achieving all the way up to **68 distinct maximal 27-state** $3$-DFAOs!
     - $c = 1$: **226** distinct non-periodic sequences (18 of size 27).
     - $c = 2$: **253** distinct non-periodic sequences (20 of size 27).

3. **Mixed Case $b = 2, m = 3$ ($a(2n) + a(2n+1) \equiv c \pmod 3$, $\mathcal{A} = \{0,1,2\}$)**:
   - By Theorem 4.1(1), nesting does not linearize here. Initializing with all three symbols $(a(0),a(1),a(2),a(3)) = (0,1,2,2)$ under $c = 1$:
     - Zero-carry $F = a(n)$, $G = a(2n + (a(n) \bmod 2))$ visits all of $\{0,1,2\}$ infinitely often and is verified to have a minimal **$8$-state** $2$-DFAO (`exp7_final_checks.py`).
     - Boundary-crossing $F = a(n)$, $G = a(2n + a(n))$ (which accesses $a(2n+2)$ whenever $a(n) = 2$) visits all of $\{0,1,2\}$ infinitely often and is verified to have a minimal **$17$-state** $2$-DFAO (and for $c = 2$, init $(0,2)$, a verified **$9$-state** $2$-DFAO up to $240{,}000$ terms).

---

## 5. Beyond Definition 4: Same-Level Balanced Feedback and Quadratic-Complexity Non-Automaticity

Theorem 1.2 proved that no Definition-4 recurrence ($i_k < i_0 \le t$) over a finite alphabet can ever produce a non-$q$-automatic sequence. What happens the moment we relax $i_0 \le t$ to **same-level feedback** ($i_0 = t+1$) while preserving the exact base-$3$ binary balance $a(3n)+a(3n+1)+a(3n+2) = 2$?

Consider all $6 \times 6 \times 3 = 108$ **structurally balanced same-level $S_3$ systems**, where block $n \ge 1$ applies an $a(n)$-controlled permutation $\sigma_{a(n)} \in S_3$ to the previous block $n-1$:
$$p(n) = \sigma_{a(n)}\big(p(n-1)\big), \qquad a(3n + r) = \mathbf{1}_{r \ne p(n)} \qquad (n \ge 1,\ r \in \{0, 1, 2\}).$$
Every such recurrence is globally well-defined and satisfies $a(3n)+a(3n+1)+a(3n+2) = 2$. Let $B_0 = \sigma_1^2 \sigma_0$, $B_1 = \sigma_1 \sigma_0 \sigma_1$, $B_2 = \sigma_0 \sigma_1^2$ be the net $3$-block transition permutations corresponding to $p(k) \in \{0, 1, 2\}$, and define $G_{\mathrm{full}} = \langle \sigma_0, \sigma_1 \rangle \le S_3$ and $G_{\mathrm{blk}} = \langle B_0, B_1, B_2 \rangle \le S_3$.

**Theorem 5.1 (Abelian-vs-Non-Abelian Phase Transition for Same-Level Balanced Recurrences).**
1. **Abelian Automaticity Theorem**: Whenever $G_{\mathrm{full}} = \langle \sigma_0, \sigma_1 \rangle$ is abelian (48 of the 108 systems), $B_0 = B_1 = B_2 = \sigma_1^2 \sigma_0$ is independent of $p(k)$, so $p(3m) = B_0^m(p(0))$ is purely periodic in $m$ of period $P = \operatorname{ord}(B_0) \in \{1, 2, 3\}$. Consequently, $p(3m+1)$ and $p(3m+2)$ depend only on $(p(m), m \bmod P)$, and **every such sequence is provably $3$-automatic** (or ultimately periodic).
2. **Non-Abelian Kernel Explosion & Quadratic Factor Complexity**: In [exp6_same_level_S3.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp6_same_level_S3.py) and [exp6b_same_level_theorem.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp6b_same_level_theorem.py), exhaustive classification of all 108 systems yields:

| Group Type $(|G_{\mathrm{full}}|, |G_{\mathrm{blk}}|, G_{\mathrm{blk}}\text{ abelian})$ | Total | Periodic | $3$-Automatic | Exploding $3$-Kernel |
| :--- | ---: | ---: | ---: | ---: |
| Abelian $G_{\mathrm{full}}$ ($|G_{\mathrm{full}}| \in \{1, 2, 3\}$, $B_0=B_1=B_2$) | 48 | 24 | 24 | **0** |
| Non-abelian $G_{\mathrm{full}} = S_3$, abelian $G_{\mathrm{blk}} = A_3$ ($|G_{\mathrm{blk}}| = 3$) | 18 | 6 | 4 (incl. verified 54-state DFAO!) | 8 |
| Non-abelian $G_{\mathrm{full}} = S_3$, non-abelian $G_{\mathrm{blk}} = S_3$ ($|G_{\mathrm{blk}}| = 6$) | 42 | 3 | 4 (degenerate) | **29** |

3. **Explicit Binary-Balanced Quadratic-Complexity Example (`Bin-same-level-2`)**: Taking the two non-commuting transpositions $\sigma_0 = (2,1,0)$ and $\sigma_1 = (1,0,2)$ with $p(0) = 0$ corresponds directly to the compact nested recurrence
   $$a(3n) = a(3n - 1 - a(n)), \qquad a(3n+1) = a(3n - 2 - a(n)), \qquad a(3n+2) = 2 - a(3n) - a(3n+1),$$
   with $(a(0), a(1), a(2)) = (0, 1, 1)$. Equivalently, $p(n) \equiv 2 - a(n) - p(n-1) \pmod 3$ for all $n \ge 1$ (verified up to $n = 100{,}000$). Over $300{,}000$ terms ([exp5_deep_checks.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp5_deep_checks.py) and [exp6b_same_level_theorem.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp6b_same_level_theorem.py)):
   - **Saturated $k$-kernel explosion in every tested base**:
     - $2$-kernel ($e = 0..10$): $1, 3, 7, 15, 31, 63, 127, 255, 511, 1023, 2047$ (100% saturated, $2^{e+1}-1$),
     - $3$-kernel ($e = 0..8$): $1, 4, 13, 40, 121, 364, 1090, 3272, 9817$ (99.8% saturated out of $9841$),
     - $5$-kernel ($e = 0..5$): $1, 6, 31, 156, 781, 3906$ (100% saturated),
     - $6$-kernel ($e = 0..5$): $1, 7, 43, 258, 1553, 9322$ (99.9% saturated).
   - **Quadratic factor complexity**: $p(10) = 55$, $p(20) = 204$, $p(30) = 445$, $p(40) = 795$, $p(60) = 1746$, $p(80) = 3032$, tracking $p(n)/n^2 \approx 0.48$ stably across $20 \le n \le 80$ (and $p(80)/80 = 37.9$). Since every $k$-automatic sequence satisfies $p(n) = O(n)$ (Cobham 1972), this provides overwhelming evidence that `Bin-same-level-2` is **not $k$-automatic for any integer base $k \ge 2$**.
   - **Remarkable Intermediate Case**: For $\sigma_0 = (1,2,0)$ and $\sigma_1 = (2,1,0)$ with $p(0) = 0$, $G_{\mathrm{full}} = S_3$ is non-abelian while $G_{\mathrm{blk}} = A_3 \cong C_3$ is abelian; its $3$-kernel stabilizes at $82$ and we verified an exact **54-state** minimal MSB-first base-$3$ DFAO!

---

## 6. Exact Factor Complexity of $\mathcal{M}_2^{(3)}$ and Universal Theorem for All $\mathcal{M}_2^{(m)}$

We now completely determine and rigorously prove the exact factor complexity $p_{\mathcal{M}_2^{(m)}}(n)$ for **every** integer $m \ge 2$ and **every** $n \ge 1$ — without Walnut or computer-assisted determinization — via a purely elementary reduction to the **Fibonacci $m$-adic ruler word**. This resolves our Round 2 goal for $\mathcal{M}_2^{(3)}$ and simultaneously generalizes Propositions 19–20 of Campbell–Cloitre (`arXiv:2602.23395`) from $m = 2$ to every integer modulus $m \ge 2$ (both prime and composite, including defective Fibonacci residue systems).

### 6.1 First-Difference Reduction to the Fibonacci $m$-Adic Ruler Word

For any integer $m \ge 2$, define three classical Fibonacci arithmetic invariants modulo $m$:
- $\pi(m)$: the **Pisano period** (minimal positive period of $(F_r \bmod m)_{r \ge 0}$),
- $\alpha(m) := \min\{r \ge 1 : m \mid F_r\}$: the **rank of apparition** (entry point) of $m$ in the Fibonacci sequence (note $\alpha(m) \ge 3$ for all $m \ge 2$ since $F_1 = F_2 = 1$, and $m \mid F_r \iff \alpha(m) \mid r$),
- $s_m := |\Sigma_m|$ where $\Sigma_m := \{F_r \bmod m : r \ge 1\} \subseteq \mathbb{Z}/m\mathbb{Z}$ is the set of residues attained by the Fibonacci sequence modulo $m$ ($2 \le s_m \le m$; by Burr 1971, $s_m = m$ for $m \in \{2,3,4,5,6,7,9,10,14,15,\dots\}$, whereas $s_8 = 6$, $s_{11} = 7$, $s_{12} = 11$, $s_{13} = 9$).

Define the **Fibonacci $m$-adic ruler word** $D_m: \mathbb{N}_0 \to \Sigma_m$ by
$$D_m(n) := S_m\big(v_m(n+1)\big), \qquad S_m(r) := F_{r+1} \bmod m \quad (r \ge 0),$$
where $v_m(t)$ denotes the $m$-adic valuation of $t$ (the largest $e \ge 0$ with $m^e \mid t$).

**Lemma 6.1 (First-Difference Ruler Reduction).**
For every integer $m \ge 2$:
1. For all $n \ge 0$, the first difference of $\mathcal{M}_2^{(m)}$ modulo $m$ is exactly the Fibonacci $m$-adic ruler word:
   $$\Delta \mathcal{M}_2^{(m)}(n) := \mathcal{M}_2^{(m)}(n+1) - \mathcal{M}_2^{(m)}(n) \equiv F_{v_m(n+1) + 1} = D_m(n) \pmod m.$$
2. For all $L \ge 1$, the factor set $\mathrm{Fac}_L(\mathcal{M}_2^{(m)})$ is invariant under constant shifts $v \mapsto v + c \pmod m$ ($c \in \mathbb{Z}/m\mathbb{Z}$), and consequently
   $$p_{\mathcal{M}_2^{(m)}}(L) = m \cdot p_{D_m}(L - 1) \qquad (L \ge 1),$$
   with the convention $p_{D_m}(0) = 1$.

*Proof.* (1) Write $n = \sum_{j \ge 0} d_j m^j$ and let $r = v_m(n+1) \ge 0$, so $d_0 = \dots = d_{r-1} = m - 1$ and $d_r < m - 1$. Adding $1$ to $n$ replaces $d_0, \dots, d_{r-1}$ by $0$ (each changing by $-(m-1) \equiv +1 \pmod m$), increases $d_r$ by $+1$, and leaves $d_j$ unchanged for $j > r$. By Theorem 4.3(2),
$$\mathcal{M}_2^{(m)}(n+1) - \mathcal{M}_2^{(m)}(n) \equiv F_{r-1} + \sum_{j=0}^{r-1} F_{j-1} = \sum_{j=0}^{r} F_{j-1} \pmod m.$$
By induction on $r \ge 0$, $\sum_{j=0}^{r} F_{j-1} = F_{-1} + \sum_{i=0}^{r-1} F_i = 1 + (F_{r+1} - 1) = F_{r+1}$, proving (1).

(2) Let $v = (\mathcal{M}_2^{(m)}(i), \dots, \mathcal{M}_2^{(m)}(i + L - 1)) \in \mathrm{Fac}_L(\mathcal{M}_2^{(m)})$. Pick any $J \equiv 0 \pmod{\pi(m)}$ with $m^J > i + L - 1$. Then $F_{J-1} \equiv F_{-1} = 1 \pmod m$. For any $c \in \{0, \dots, m-1\}$ and every $0 \le s < L$, adding $c m^J$ to $i + s$ changes only the $J$-th base-$m$ digit from $0$ to $c$, so $\mathcal{M}_2^{(m)}(i + s + c m^J) \equiv \mathcal{M}_2^{(m)}(i + s) + c \pmod m$. Hence all $m$ constant shifts $v + c \pmod m$ belong to $\mathrm{Fac}_L(\mathcal{M}_2^{(m)})$. Because a word $v \in (\mathbb{Z}/m\mathbb{Z})^L$ is uniquely determined by $(v_0, \Delta v)$ and $\Delta(v + c) = \Delta v$, the map $v \mapsto \Delta v$ is an exact $m$-to-$1$ surjection $\mathrm{Fac}_L(\mathcal{M}_2^{(m)}) \to \mathrm{Fac}_{L-1}(D_m)$, giving $p_{\mathcal{M}_2^{(m)}}(L) = m \cdot p_{D_m}(L - 1)$. $\square$

### 6.2 Universal Right-Special Theorem for Purely Periodic $m$-Adic Ruler Words

Let $D(n) = S(v_m(n+1))$ be *any* $m$-adic ruler word where $S: \mathbb{N}_0 \to \Sigma$ is purely periodic with image $\Sigma$ of cardinality $s = |\Sigma| \ge 2$. For each $k \ge 1$, define the **run-back length** $\ell(k)$ of $S$ at $k$:
$$\ell(k) := \begin{cases}
0, & \text{if } S(k) = S(k - 1), \\
\max\big\{d \in \{1, \dots, k\} : S(k - 1) = S(k - 2) = \dots = S(k - d)\big\}, & \text{if } S(k) \ne S(k - 1),
\end{cases}$$
and set $\ell(0) := 0$.

**Theorem 6.2 (Exact First-Difference Complexity of Purely Periodic $m$-Adic Ruler Words).**
For every $L \ge 1$, let $k = \lfloor \log_m L \rfloor \ge 0$ (so $m^k \le L < m^{k+1}$). Then:
$$p_D(L + 1) - p_D(L) = \begin{cases}
s, & \text{if } \ell(k) \ge 1 \text{ and } m^k \le L < 2 m^k - m^{k - \ell(k)}, \\
s - 1, & \text{otherwise.}
\end{cases}$$
Moreover, $p_D(1) - p_D(0) = s - 1$.

*Proof.* Recall that $p_D(L+1) - p_D(L) = \sum_{u \in \mathrm{Fac}_L(D)} (|E_R(u)| - 1)$, where $E_R(u) = \{c \in \Sigma : u c \in \mathrm{Fac}_{L+1}(D)\}$. For an occurrence of $u = D[i, i+L-1]$, write $N := i + L + 1 > L$ for the $1$-based index of its right extension $D(i+L) = S(v_m(N))$, and index $u$ backward by $t \in \{1, \dots, L\}$:
$$u[t] := D(i + L - t) = S\big(v_m(N - t)\big) \qquad (1 \le t \le L).$$
Define the canonical factor $u_L^* \in \Sigma^L$ by $u_L^*[t] := S(v_m(t))$ ($1 \le t \le L$).

**Step 1 ($u_L^*$ always contributes $s - 1$).** Whenever $v_m(N) \ge k + 1$, every $t \in [1, L]$ satisfies $v_m(t) \le k < v_m(N)$, so $v_m(N - t) = v_m(t)$ and hence $u = u_L^*$. Because $S$ is purely periodic, every $c \in \Sigma$ equals $S(r)$ for some $r \ge k + 1$; taking $N = m^r$ shows $E_R(u_L^*) = \Sigma$, contributing $|E_R(u_L^*)| - 1 = s - 1$.

**Step 2 (Constraints on any extra right-special factor $u \ne u_L^*$).** Suppose $u \ne u_L^*$ has $|E_R(u)| \ge 2$, occurring at right-endpoints $N_1, N_2 > L$ with $r_1 := v_m(N_1) < v_m(N_2) =: r_2$ and $S(r_1) \ne S(r_2)$.
- We cannot have $r_2 \ge k + 1$, since then Step 1 forces $u = u_L^*$.
- We cannot have $r_2 \le k - 1$: otherwise $t = m^{r_2 + 1} \le m^k \le L$ lies in $[1, L]$; since $r_1 < r_2 < r_2 + 1$, we have $v_m(N_1 - m^{r_2 + 1}) = r_1$ whereas $v_m(N_2 - m^{r_2 + 1}) = r_2$, forcing $S(r_1) = u[m^{r_2 + 1}] = S(r_2)$, a contradiction.

Hence **$r_2 = k$** is forced (in particular, no extra right-special factor exists when $k = 0$). Next, for every integer $q$ with $r_1 < q < k$, we have $m^q < m^k \le L$, so at $t = m^q \in [1, L]$ we get $v_m(N_1 - m^q) = r_1$ and $v_m(N_2 - m^q) = q$, forcing
$$S(r_1) = S(r_1 + 1) = \dots = S(k - 1) \ne S(k).$$
Thus if $S(k) = S(k - 1)$ (i.e. $\ell(k) = 0$), no $u \ne u_L^*$ exists. If $\ell(k) \ge 1$, then $r_1 \in \{k - \ell(k), \dots, k - 1\}$, so $S(r_1) = S(k - 1)$ is uniquely fixed and $E_R(u) = \{S(k - 1), S(k)\}$ (size $2$).

**Step 3 (Uniqueness of $v_L$ and exact support interval).** Write $N_2 = a_2 m^k$ with $m \nmid a_2$. For every $t \in [1, L]$ with $t \not\equiv N_2 \pmod{m^{k+1}}$, we have $v_m(N_2 - t) = v_m(t)$, so $u[t] = u_L^*[t]$. On the other hand, at every multiple $t = j m^k \in [1, L]$, $v_m(N_1 - j m^k) = r_1 < k$, so $u[j m^k] = S(k - 1) \ne S(k) = u_L^*[j m^k]$.
- If $L \ge 2 m^k$, then both $m^k$ and $2 m^k$ lie in $[1, L]$, yet at most one of them is congruent to $N_2 \pmod{m^{k+1}}$, a contradiction.
- If $m^k \le L < 2 m^k$, then $t = m^k$ is the unique multiple of $m^k$ in $[1, L]$, forcing $u = v_L := u_L^*(m^k \leftarrow S(k - 1))$ (agreeing with $u_L^*$ everywhere except $v_L[m^k] = S(k - 1)$).

It remains to determine when $v_L$ actually occurs with both extensions $S(k)$ and $S(k - 1)$:
- *Extension $S(k)$*: Choosing $r^* \ge k + 1$ with $S(r^*) = S(k - 1)$ and setting $N_2 = m^{r^*} + m^k$ gives $v_m(N_2) = k$, $N_2 - m^k = m^{r^*}$ (so $u[m^k] = S(k-1)$), and $v_m(N_2 - t) = v_m(t)$ for all $t \in [1, L] \setminus \{m^k\}$. Thus $S(k) \in E_R(v_L)$ for all $m^k \le L < 2 m^k$.
- *Extension $S(k - 1)$*: Suppose $N_1$ realizes $v_L$ with $r_1 = v_m(N_1) \in \{k - \ell(k), \dots, k - 1\}$, and let $t_1 := N_1 \bmod m^k \in [1, m^k - 1]$. Then $m^{r_1} \parallel t_1$, so $t_1 \le m^k - m^{r_1} \le m^k - m^{k - \ell(k)}$. If $L \ge t_1 + m^k$, then both $t_1$ and $t_2 = t_1 + m^k$ lie in $[1, L]$; since $N_1 - t_1$ and $N_1 - t_2 = (N_1 - t_1) - m^k$ are two consecutive multiples of $m^k$, at least one of them has exact valuation $k$, forcing $S(k) \in \{v_L[t_1], v_L[t_2]\}$, contradicting $v_L[t_1] = v_L[t_2] = S(k - 1) \ne S(k)$. Hence $L < t_1 + m^k \le 2 m^k - m^{k - \ell(k)}$ is necessary.
- Conversely, if $m^k \le L < 2 m^k - m^{k - \ell(k)}$, set $r_1 = k - \ell(k)$, $t_1 = m^k - m^{k - \ell(k)}$ (so $m^{r_1} \parallel t_1$ and $t_1 + m^k > L$), choose $r^* \ge k + 1$ with $S(r^*) = S(k - 1)$, and set $N_1 = m^{r^*} + t_1$. Then $v_m(N_1) = r_1$ (extension $S(k - 1)$), $N_1 - t_1 = m^{r^*}$ (giving $u[t_1] = S(k - 1) = v_L[t_1]$), $v_m(N_1 - m^k) = r_1$ (giving $u[m^k] = S(k - 1) = v_L[m^k]$), and for every $t \in [1, L] \setminus \{t_1, m^k\}$: if $m^{r_1} \nmid t$ then $v_m(N_1 - t) = v_m(t)$, while if $m^{r_1} \mid t$ then both $v_m(N_1 - t)$ and $v_m(t)$ lie in $\{r_1, \dots, k - 1\}$ on which $S$ is constant equal to $S(k - 1)$. Thus $N_1$ realizes $v_L$ with extension $S(k - 1)$.

Summing $|E_R(u)| - 1$ over $u_L^*$ (contributing $s - 1$) and the unique extra right-special factor $v_L$ (contributing $1$ iff $\ell(k) \ge 1$ and $m^k \le L < 2 m^k - m^{k - \ell(k)}$) completes the proof. $\square$

### 6.3 Exact Closed-Form Complexity of $\mathcal{M}_2^{(m)}$ and Specialization to $\mathcal{M}_2^{(3)}$

For the Fibonacci sequence $S_m(r) = F_{r+1} \bmod m$, we have $S_m(k) = S_m(k - 1) \iff F_{k-1} \equiv 0 \pmod m \iff k \equiv 1 \pmod{\alpha(m)}$. Since $\alpha(m) \ge 3$ for every $m \ge 2$, no three consecutive terms of $S_m$ are equal, so the run-back length is purely periodic of period $\alpha(m)$ (not $\pi(m)$!):
$$\ell_m(k) = \begin{cases}
0, & \text{if } k \equiv 1 \pmod{\alpha(m)}, \\
2, & \text{if } k \equiv 2 \pmod{\alpha(m)}, \\
1, & \text{if } k \ge 3 \text{ and } k \not\equiv 1, 2 \pmod{\alpha(m)}.
\end{cases}$$

**Theorem 6.3 (Universal Exact Factor Complexity of $\mathcal{M}_2^{(m)}$ for All $m \ge 2$).**
Let $m \ge 2$, $\alpha = \alpha(m)$, $s = s_m = |\{F_r \bmod m : r \ge 1\}|$, and set $C := m(s - 1)$. Then:
1. **Universal Two-Slope Law**: For all $n \ge 1$, the first difference $p_{\mathcal{M}_2^{(m)}}(n + 1) - p_{\mathcal{M}_2^{(m)}}(n)$ takes only the **two values** $\{C,\ C + m\} = \{m(s - 1),\ m s\}$ (for complete moduli $s_m = m$, $\{m(m-1),\ m^2\}$).
2. **Exact Values at Powers of $m$ and Period-$\alpha(m)$ Recurrence**: For all $k \ge 1$,
   $$p_{\mathcal{M}_2^{(m)}}(m^k) = \begin{cases}
   \left(C + \dfrac{1}{m}\right) m^k - C, & \text{if } k \equiv 2 \pmod{\alpha(m)}, \\[8pt]
   (C + 1) m^k - C, & \text{if } k \not\equiv 2 \pmod{\alpha(m)},
   \end{cases}$$
   with $p_{\mathcal{M}_2^{(m)}}(1) = m$, satisfying the exact recurrence
   $$p_{\mathcal{M}_2^{(m)}}(m^{k + \alpha(m)}) = m^{\alpha(m)} p_{\mathcal{M}_2^{(m)}}(m^k) + C (m^{\alpha(m)} - 1) \qquad (k \ge 1).$$
3. **Complete Piecewise-Linear Closed Form**: For $1 \le n \le m$, $p_{\mathcal{M}_2^{(m)}}(n) = C n - (C - m)$. For $k \ge 1$ and $m^k \le n \le m^{k+1}$:
   - *If $k \equiv 1 \pmod{\alpha(m)}$*:
     $$p_{\mathcal{M}_2^{(m)}}(n) = C n + m^k - C.$$
   - *If $k \equiv 2 \pmod{\alpha(m)}$*:
     $$p_{\mathcal{M}_2^{(m)}}(n) = \begin{cases}
     C n + m^{k-1} - C, & \text{if } m^k \le n \le m^k + 1, \\
     (C + m) n - (m^2 - 1) m^{k-1} - (C + m), & \text{if } m^k + 1 \le n \le 2 m^k - m^{k-2} + 1, \\
     C n + m^{k+1} - C, & \text{if } 2 m^k - m^{k-2} + 1 \le n \le m^{k+1}.
     \end{cases}$$
   - *If $k \not\equiv 1, 2 \pmod{\alpha(m)}$ ($k \ge 3$)*:
     $$p_{\mathcal{M}_2^{(m)}}(n) = \begin{cases}
     C n + m^k - C, & \text{if } m^k \le n \le m^k + 1, \\
     (C + m) n - (m - 1) m^k - (C + m), & \text{if } m^k + 1 \le n \le 2 m^k - m^{k-1} + 1, \\
     C n + m^{k+1} - C, & \text{if } 2 m^k - m^{k-1} + 1 \le n \le m^{k+1}.
     \end{cases}$$

*Proof.* Combining Lemma 6.1 and Theorem 6.2 with $L = n - 1$ gives
$$p_{\mathcal{M}_2^{(m)}}(n+1) - p_{\mathcal{M}_2^{(m)}}(n) = m \big(p_{D_m}(n) - p_{D_m}(n-1)\big) = \begin{cases}
C + m, & \text{if } m^k + 1 \le n \le 2 m^k - m^{k - \ell_m(k)}, \\
C, & \text{otherwise,}
\end{cases}$$
where $k = \lfloor \log_m(n - 1) \rfloor \ge 0$. This yields (1) immediately. On each shell $j \ge 0$, the excess slope $+m$ acts on $E(j) := m^j - m^{j - \ell_m(j)}$ steps (with $E(0) = 0$). Over any full period of $\alpha$ shells $j = q\alpha + 1, \dots, (q+1)\alpha$, the excess sum **telescopes completely**:
$$\sum_{j = q\alpha + 1}^{(q+1)\alpha} E(j) = 0 + (m^{q\alpha + 2} - m^{q\alpha}) + (m^{q\alpha + 3} - m^{q\alpha + 2}) + \dots + (m^{(q+1)\alpha} - m^{(q+1)\alpha - 1}) = m^{(q+1)\alpha} - m^{q\alpha}.$$
Summing over $q = 0, \dots, Q - 1$ telescopes again to $\sum_{j=0}^{Q\alpha} E(j) = m^{Q\alpha} - 1$. Splitting $k = Q\alpha + r$ ($0 \le r < \alpha$) gives for all $k \ge 1$:
$$\sum_{j=0}^{k-1} E(j) = \begin{cases}
m^{k-2} - 1, & \text{if } k \equiv 2 \pmod{\alpha}, \\
m^{k-1} - 1, & \text{if } k \not\equiv 2 \pmod{\alpha}.
\end{cases}$$
Substituting into $p_{\mathcal{M}_2^{(m)}}(m^k) = m + C(m^k - 1) + m \sum_{j=0}^{k-1} E(j) = C m^k + m - C + m \sum_{j=0}^{k-1} E(j)$ yields (2), and integrating the piecewise-constant slope across $[m^k, m^{k+1}]$ yields (3). $\square$

**Corollary 6.4 (Exact Closed-Form Factor Complexity of $\mathcal{M}_2^{(3)}$).**
Specializing Theorem 6.3 to $m = 3$ ($\pi(3) = 8$, $\alpha(3) = 4$, $s_3 = 3$, $C = 6$, $C + m = 9$):
- $p_{\mathcal{M}_2^{(3)}}(n) = 6n - 3$ for $1 \le n \le 3$ (giving $3, 9, 15$).
- For all $k \ge 1$,
  $$p_{\mathcal{M}_2^{(3)}}(3^k) = \begin{cases}
  \dfrac{19}{3} \cdot 3^k - 6, & \text{if } k \equiv 2 \pmod 4, \\[8pt]
  7 \cdot 3^k - 6, & \text{if } k \not\equiv 2 \pmod 4,
  \end{cases}$$
  satisfying $p_{\mathcal{M}_2^{(3)}}(3^{k+4}) = 81 p_{\mathcal{M}_2^{(3)}}(3^k) + 480$ ($k \ge 1$), with values $p(3^k) = 3, 15, 51, 183, 561, 1695, 4611, 15303, 45921, 137775$ for $k = 0 \dots 9$.
- For $k \ge 1$ and $3^k \le n \le 3^{k+1}$:
  - *$k \equiv 1 \pmod 4$*: $p_{\mathcal{M}_2^{(3)}}(n) = 6n + 3^k - 6$.
  - *$k \equiv 2 \pmod 4$*:
    $$p_{\mathcal{M}_2^{(3)}}(n) = \begin{cases}
    6n + 3^{k-1} - 6, & 3^k \le n \le 3^k + 1, \\
    9n - 8 \cdot 3^{k-1} - 9, & 3^k + 1 \le n \le 17 \cdot 3^{k-2} + 1, \\
    6n + 3^{k+1} - 6, & 17 \cdot 3^{k-2} + 1 \le n \le 3^{k+1}.
    \end{cases}$$
  - *$k \equiv 0, 3 \pmod 4$ ($k \ge 3$)*:
    $$p_{\mathcal{M}_2^{(3)}}(n) = \begin{cases}
    6n + 3^k - 6, & 3^k \le n \le 3^k + 1, \\
    9n - 2 \cdot 3^k - 9, & 3^k + 1 \le n \le 5 \cdot 3^{k-1} + 1, \\
    6n + 3^{k+1} - 6, & 5 \cdot 3^{k-1} + 1 \le n \le 3^{k+1}.
    \end{cases}$$

### 6.4 Independent Exact Computational Verification ($m = 2 \dots 12$)

Using an exact suffix-array + Kasai LCP implementation of the ruler-word factor set ([exp8_exact_M2m_complexity.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp8_exact_M2m_complexity.py), [exp9_inspect_RS.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp9_inspect_RS.py), [exp10_verify_universal_theorem.py](file:///data/projects/Sequence/experiments/A3_base3_balanced/exp10_verify_universal_theorem.py)), we independently verified Theorem 6.3 and Corollary 6.4 with **zero mismatches** for every $n \in [1, N_{\max}]$ across all 11 moduli $m = 2 \dots 12$:

| $m$ | $\pi(m)$ | $\alpha(m)$ | $s_m$ | Complete? ($s_m = m$) | Exact Slopes $\{m(s_m-1), m s_m\}$ | $p(m^k)$ Coeff ($k \not\equiv 2$) | $p(m^k)$ Coeff ($k \equiv 2$) | Verified Range $1 \dots N_{\max}$ | Mismatches |
| ---: | ---: | ---: | ---: | :---: | :---: | ---: | :---: | ---: | ---: |
| 2 | 3 | 3 | 2 | Yes | $\{2, 4\}$ | $3$ | $5/2$ | $4{,}096$ ($2^{12}$) | **0** |
| **3** | **8** | **4** | **3** | **Yes** | **$\{6, 9\}$** | **$7$** | **$19/3$** | **$59{,}049$ ($3^{10}$)** | **0** |
| 4 | 6 | 6 | 4 | Yes | $\{12, 16\}$ | $13$ | $49/4$ | $16{,}384$ ($4^7$) | **0** |
| 5 | 20 | 5 | 5 | Yes | $\{20, 25\}$ | $21$ | $101/5$ | $15{,}625$ ($5^6$) | **0** |
| 6 | 24 | 12 | 6 | Yes | $\{30, 36\}$ | $31$ | $181/6$ | $7{,}776$ ($6^5$) | **0** |
| 7 | 16 | 8 | 7 | Yes | $\{42, 49\}$ | $43$ | $295/7$ | $2{,}401$ ($7^4$) | **0** |
| 8 | 12 | 6 | 6 | No | $\{40, 48\}$ | $41$ | $321/8$ | $4{,}096$ ($8^4$) | **0** |
| 9 | 24 | 12 | 9 | Yes | $\{72, 81\}$ | $73$ | $649/9$ | $6{,}561$ ($9^4$) | **0** |
| 10 | 60 | 15 | 10 | Yes | $\{90, 100\}$ | $91$ | $901/10$ | $1{,}000$ ($10^3$) | **0** |
| 11 | 10 | 10 | 7 | No | $\{66, 77\}$ | $67$ | $727/11$ | $1{,}331$ ($11^3$) | **0** |
| 12 | 24 | 12 | 11 | No | $\{120, 132\}$ | $121$ | $1441/12$ | $1{,}728$ ($12^3$) | **0** |

*Remark (Defective Moduli & Relation to Campbell–Cloitre's $\mathcal{M}_2$)*: Notice two subtle phenomena revealed by Theorem 6.3:
1. For **defective** Fibonacci moduli ($s_m < m$, e.g., $m = 8, 11, 12$), the slopes are NOT $\{m(m-1), m^2\}$, but rather $\{m(s_m - 1), m s_m\}$ (e.g., $\{40, 48\}$ for $m = 8$ and $\{66, 77\}$ for $m = 11$).
2. The complexity period in the scale exponent $k$ is the **rank of apparition $\alpha(m)$**, which can be strictly smaller than the Pisano period $\pi(m)$ (e.g., $\alpha(3) = 4$ vs $\pi(3) = 8$; $\alpha(5) = 5$ vs $\pi(5) = 20$).
3. Because Theorem 6.2 holds for *any* purely periodic $m$-adic ruler word, applying Lemma 6.1 and Theorem 6.2 to Campbell–Cloitre's original $\mathcal{M}_2(n) = \mathbf{t}(q(n))$ (whose first difference is the $2$-adic ruler word with period-$3$ weight mask $(1, 1, 0)$ shifted by one position) gives an immediate human-readable proof of Propositions 19–20 of `arXiv:2602.23395` without invoking Walnut or CCL(S) determinization.

---

## 7. Conclusions & Recommendations for Further Work

Problem 3 has yielded a complete, self-contained, publishable suite of theorems:
1. **Exact resolution of Campbell–Cloitre's Section 6 proposal**: We explain *why* base-$3$ binary balance fails to linearize (quadratic Boolean identities, Proposition 1.1), why Lemma 7 fails at depth $1$ (Theorem 2.1), why zero-carry base-$9$ systems obey a $6$-state closure theorem (Theorem 3.1) with an exact census of 219,080 distinct sequences (including 140,847 strictly dynamically balanced ones), and why boundary-crossing $r = 0$ breaks the $7$-state ceiling (16-state verified DFAO).
2. **Sharp theoretical boundary for Definition 4**: Theorem 1.2 proves that *every* finite-alphabet Definition-4 meta-automatic sequence is $q$-automatic (directly impacting Problem 2 as well), whereas relaxing $i_0 \le t$ to same-level feedback ($i_0 = t+1$) triggers an exact abelian/non-abelian $S_3$ phase transition (Theorem 5.1) producing binary-balanced sequences with quadratic factor complexity $p(n) \sim \frac{1}{2} n^2$.
3. **Universal $\mathbb{Z}/m\mathbb{Z}$-affine generalization & Complete Factor Complexity Theory**: Rigidity of Lemma 6 (Theorem 4.1) forces AP-balance as the true higher-modulus analogue, unifying Campbell–Cloitre's $\mathcal{M}_2$ into the universal Fibonacci-digit family $\mathcal{M}_2^{(m)}(n) \equiv \sum F_{j-1} d_j \pmod m$ with Pisano period $\pi(m)$ (Theorem 4.3). Via the Fibonacci $m$-adic ruler reduction (Lemma 6.1 and Theorem 6.2), we proved the exact universal two-slope piecewise-linear factor complexity $p_{\mathcal{M}_2^{(m)}}(n)$ for *every* $m \ge 2$ and $n \ge 1$ (Theorem 6.3 and Corollary 6.4), governed by the Fibonacci rank of apparition $\alpha(m)$ and residue count $s_m$.

### Remaining High-Value Open Directions
- **Rigorous non-automaticity proof for `Bin-same-level-2`** ($p(n) + p(n-1) \equiv 2 - a(n) \pmod 3$): prove $p(n) = \omega(n)$ (or $\Omega(n^2)$) directly to establish a 100% rigorous non-$k$-automatic binary-balanced counterexample just outside Definition 4.
- **Abelian complexity and palindromic complexity of $\mathcal{M}_2^{(m)}$**: now that the exact ruler-word structure $\Delta \mathcal{M}_2^{(m)}(n) \equiv F_{v_m(n+1)+1} \pmod m$ is known, Problem 12 (abelian complexity of $\mathcal{M}_2$ and $\mathcal{M}_2^{(m)}$) becomes directly attackable by elementary block-sum analysis.

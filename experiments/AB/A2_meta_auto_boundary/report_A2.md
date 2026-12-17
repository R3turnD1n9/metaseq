# Problem 2 Research Report: The Exact Boundary Between Meta-Automatic and Automatic Sequences

**Reference paper:** J. M. Campbell and B. Cloitre, *Meta-Automatic Sequences* (`arXiv:2602.23395`, revised May 2026).  
**Problem source:** Problem 2 in `/data/projects/Sequence/problems.md`.  
**Workspace and reproducible scripts:** `/data/projects/Sequence/experiments/A2_meta_auto_boundary/`.

---

## Executive Summary

Problem 2 asks whether Campbell and Cloitre's class of **$q$-meta-automatic sequences** (Definition 4 of `arXiv:2602.23395`) strictly contains the class of **$q$-automatic sequences**, and under what structural conditions beyond binary balancedness (Lemma 6 of `arXiv:2602.23395`) nested divide-and-conquer recurrences collapse to ordinary $q$-automaticity.

We resolve Problem 2 completely in **both** directions—proving a surprising **total collapse** inside Definition 4 and proving **two sharp, unconditional separation theorems** immediately across its two defining boundaries:

1. **Theorem 1 (Total Collapse of Definition 4 — Exact Equivalence):**
   Every $q$-meta-automatic sequence in the sense of Definition 4 of `arXiv:2602.23395`—and in fact every finite-alphabet sequence satisfying an **arbitrary-finite-depth** nested divide-and-conquer recurrence whose right-hand-side linear multipliers are all powers $q^i$ with $0 \le i \le t$—is **necessarily $q$-automatic**. No balance condition (Lemma 6) is needed at all. Consequently,
   $$\{\text{$q$-meta-automatic sequences (Definition 4)}\} = \{\text{$q$-automatic sequences}\}.$$
   The proof is completely constructive: it compiles any Definition 4 recurrence directly into an explicit MSB-first $q$-DFAO of at most $N_0 + |\mathcal{A}|^D$ states via a self-closing shifted window $W(n)$.

2. **Sharp Non-Balanced Automata Structure & the "Fake Kernel Explosion" Trap:**
   - Dropping balancedness from Campbell–Cloitre's base-4 family (no carries/borrows) enlarges the sharp maximum minimal $2$-DFAO size from $5$ (their Appendix Table 1) to $1 + 2^3 = 9$, attained by $4{,}532$ genuinely non-balanced, non-periodic rules out of $17{,}408$ tested (Proposition 1.1).
   - Allowing carries/borrows inside Definition 4 (such as $a(2n - a(n))$ or modular Stern feedback $b(2n+1) = (b(n) + b(n+b(n))) \bmod m$) yields genuinely nonlinear automata that remain provably $q$-automatic by Theorem 1 (e.g., exact minimal MSB-first $2$-DFAO sizes $4, 15, 59, 571$ for modular Stern at $m = 2, 3, 4, 5$), **even when empirical $q$-kernel screening up to depth $7$ exhibits zero collisions** (`1, 2, 4, 8, 16, 32, 64, 128` for $m = 5$; `1, 3, 7, 15, 31, 63, 127, 255` for a 59-state base-2 nested rule) due to exponential MSB-to-LSB subset-construction blow-up.
   - As an immediate corollary for Problem 5 (`/data/projects/Sequence/problems.md`), the modular Stern feedback sequence $b_m(n) = a_m(n) \bmod m$ is **provably $2$-automatic for every integer modulus $m \ge 2$**.

3. **Theorem 2 (Sharp Boundary I — Non-Power-of-$q$ Linear Scaling):**
   Keeping the alphabet binary ($\mathcal{A} = \{0, 1\}$), strict contraction ($2/3 < 1$), causality, and even zero nesting, relaxing only the requirement that RHS linear multipliers be powers of $q$:
   $$U(0) = U(1) = 0, \quad U(2) = 1, \qquad U(3n) = U(2n), \quad U(3n+1) = U(2n+1), \quad U(3n+2) = 0 \quad (n \ge 1)$$
   produces the exact support $m_0 = 2$, $m_{k+1} = \lfloor 3 m_k / 2 \rfloor$, and is **provably not $b$-automatic for any integer $b \ge 2$**.

4. **Theorem 3 (Sharp Boundary II — Same-Level Causal Reference $i_0 = t + 1$, Pure Base $q = 2$):**
   Keeping strictly base $q = 2$, binary alphabet $\mathcal{A} = \{0, 1\}$, and causal well-definedness, relaxing only the exponent bound $i_0 \le t$ to $i_0 = t + 1$:
   $$a(0) = a(1) = 0, \quad a(2) = 1, \quad a(3) = 0,$$
   $$a(4n) = a(2n), \quad a(4n+1) = a(4n-1) \oplus a(2n), \quad a(4n+2) = a(2n) \cdot a(4n-1), \quad a(4n+3) = a(4n+1) \quad (n \ge 1)$$
   (violating Definition 4 solely via the single causal term $a(4n-1)$ at $i_0 = 2 = t + 1$, with an equivalent quaternary realization at $(q, t, i_0, |\mathcal{A}|) = (2, 0, 1, 4)$) is **provably not $b$-automatic for any integer $b \ge 2$**. We prove non-$2^r$-automaticity via the Rational Root Theorem on dyadic marker counts $M_k = C_0 (3/2)^k + O(1)$, and non-$b$-automaticity for every non-power-of-$2$ base $b$ via Kronecker density combined with empty dyadic tails.

5. **Companion Purely Nested Same-Level Candidate (Quadratic Factor Complexity):**
   At the absolute minimum parameters $(q, t, i_0, |\mathcal{A}|) = (2, 0, 1, 2)$, the purely nested recurrence
   $$b(0) = 0, \quad b(1) = 1, \qquad b(2n) = 1 - b(2n - 1 - b(n)), \quad b(2n+1) = b(2n - b(n)) \quad (n \ge 1)$$
   exhibits empirical quadratic factor complexity $p_b(n) \approx 0.97 n^2$ up to $n = 128$ ($p_b(128) = 15{,}884$). We prove **exact $2$-synchronization at length $5$**, **exact injective decoding**, and **complement symmetry** of its 4-state transducer, reducing a full proof of $p_b(n) = \Omega(n^2)$ to a single cleanly isolated two-phase recurrence conjecture.

---

## 1. Theorem 1: Total Collapse of Campbell–Cloitre Definition 4

### 1.1 Exact Statement of Definition 4 and Its Generalization

In Section 2 (Definition 4) of `arXiv:2602.23395`, a sequence $U : \mathbb{N}_0 \to \mathcal{A}$ taking values in a finite subset $\mathcal{A} \subset \mathbb{N}_0$ is called **$q$-meta-automatic** ($q \ge 2$) if there exist nonnegative integers $t, a, b, n_0, w$ and functions $f_j : \mathcal{A}^{a+b+w+1} \to \mathcal{A}$ ($0 \le j < q^{t+1}$) such that for all $n \ge n_0$ and all $0 \le j < q^{t+1}$,
$$U(q^{t+1} n + j) = f_j\Big(U(n-a), \dots, U(n+b), \; T_1(n), \dots, T_w(n)\Big),$$
where each $T_r(n)$ is a nested term of the form
$$T_r(n) = U\Big(q^{i_0^{(r)}} n + j_0^{(r)} + \sum_{k=1}^{v_r} c_k^{(r)} U\big(q^{i_k^{(r)}} n + j_k^{(r)}\big)\Big)$$
with integers $i_0^{(r)} \le t$, $i_k^{(r)} < i_0^{(r)}$, $j_k^{(r)}$, and $c_k^{(r)}$. (Note: line 209 of `arXiv:2602.23395` writes $i_k > 0$, a minor typographical slip since Example 5 uses $i_0 = i_1 = 0$ and $\mathcal{M}_1, \mathcal{M}_2$ use $i_1 = 0$. Our theorem below holds under the strictly more general condition $0 \le i_k \le t$, arbitrary $j_k, c_k \in \mathbb{Z}$, and arbitrary finite nesting depth $L \ge 0$.)

To state the sharpest general result, define a **depth-$L$ bounded-offset $q$-nested expression of level $\le t$** recursively:
- Depth $0$: $U(q^i n + s)$ with $0 \le i \le t$ and $s \in \mathbb{Z}$.
- Depth $d \ge 1$: $U\big(q^{i_0} n + s_0 + \sum_{k=1}^{v} c_k E_k(n)\big)$ where $0 \le i_0 \le t$, $s_0, c_k \in \mathbb{Z}$, and each $E_k(n)$ is a $q$-nested expression of level $\le t$ and depth $< d$.

> **Theorem 1 (General Collapse Theorem for $q$-Meta-Automatic Sequences).**
> Let $q \ge 2$, $t \ge 0$, $L \ge 0$, and let $\mathcal{A} \subset \mathbb{Z}$ be a finite set. Suppose $U : \mathbb{N}_0 \to \mathcal{A}$ satisfies, for all $n \ge n_0$ and all $j \in \{0, 1, \dots, q^{t+1} - 1\}$,
> $$U(q^{t+1} n + j) = F_j\big(E_1(n), \dots, E_m(n)\big),$$
> where each $E_r(n)$ is a well-defined $q$-nested expression of level $\le t$ and depth $\le L$, and $F_j : \mathcal{A}^m \to \mathcal{A}$. Then $U$ is **$q$-automatic**.
>
> More precisely, there exist explicit constants $M, N, A, B, N_0 \in \mathbb{N}_0$ such that $U$ is computed (MSB-first, base $q$) by a deterministic finite automaton with output (DFAO) having at most $N_0 + |\mathcal{A}|^D$ states, where
> $$D = (t + 1)(A + B) + \frac{q^{t+1} - 1}{q - 1}.$$
> Conversely, every $q$-automatic sequence satisfies Definition 4 (with $w = 0$ or $v_r = 0$). Hence the class of $q$-meta-automatic sequences coincides **identically** with the class of $q$-automatic sequences.

### 1.2 Complete Proof of Theorem 1

The proof proceeds in three completely elementary steps: finite-alphabet multiplexing (de-nesting), a contracting shift-window extension of Allouche–Shallit's Theorem 2.2, and explicit MSB-first DFAO construction.

**Step 1 (De-nesting by finite-alphabet multiplexing).**
Because $\mathcal{A} \subset \mathbb{Z}$ is finite, let $\underline{a} = \min \mathcal{A}$ and $\overline{a} = \max \mathcal{A}$. We prove by induction on nesting depth $d \in \{0, \dots, L\}$ that every well-defined depth-$d$ expression $E(n)$ of level $\le t$ agrees, for all sufficiently large $n \ge n_E$, with a fixed function $g_E$ (independent of $n$) of the finite non-nested tuple
$$\big(U(q^i n + s)\big)_{0 \le i \le t, \; -M_E \le s \le N_E}$$
for some constants $M_E, N_E \in \mathbb{N}_0$.

- *Base case ($d = 0$):* $E(n) = U(q^i n + s)$ with $0 \le i \le t$ and $s \in \mathbb{Z}$. Take $M_E = \max(0, -s)$, $N_E = \max(0, s)$, $n_E = \max(n_0, M_E)$, and $g_E$ as projection onto coordinate $(i, s)$.
- *Inductive step ($d \ge 1$):* Write $E(n) = U(q^{i_0} n + \Delta(n))$ where $0 \le i_0 \le t$ and $\Delta(n) = s_0 + \sum_{k=1}^v c_k E_k(n)$ with each $E_k$ of depth $< d$. Because each $E_k(n) \in \mathcal{A}$, the integer offset $\Delta(n)$ always lies in the fixed finite interval $[\underline{\Delta}, \overline{\Delta}]$, where
  $$\underline{\Delta} = s_0 + \sum_{c_k > 0} c_k \underline{a} + \sum_{c_k < 0} c_k \overline{a}, \qquad \overline{\Delta} = s_0 + \sum_{c_k > 0} c_k \overline{a} + \sum_{c_k < 0} c_k \underline{a}.$$
  Set $M_E = \max(\max_k M_{E_k}, -\underline{\Delta}, 0)$, $N_E = \max(\max_k N_{E_k}, \overline{\Delta}, 0)$, and $n_E = \max(\max_k n_{E_k}, M_E)$. For every $n \ge n_E$ and every $s \in [\underline{\Delta}, \overline{\Delta}]$, we have $q^{i_0} n + s \ge n - M_E \ge 0$, so all values $U(q^{i_0} n + s)$ are well-defined. By the induction hypothesis, the tuple $(U(q^i n + s))_{0 \le i \le t, -M_E \le s \le N_E}$ determines every $E_k(n)$, hence determines the exact integer $\Delta(n) \in [\underline{\Delta}, \overline{\Delta}]$, and therefore determines $E(n) = U(q^{i_0} n + \Delta(n))$ by finite table lookup (multiplexing):
  $$E(n) = \sum_{\delta = \underline{\Delta}}^{\overline{\Delta}} \mathbf{1}_{\{\Delta(n) = \delta\}} \cdot U(q^{i_0} n + \delta).$$

Taking $M = \max_r M_{E_r}$, $N = \max_r N_{E_r}$, and $n_1 = \max(n_0, M, \max_r n_{E_r})$, we obtain functions $G_j : \mathcal{A}^{(t+1)(M+N+1)} \to \mathcal{A}$ ($0 \le j < q^{t+1}$) such that for all $n \ge n_1$ and all $0 \le j < q^{t+1}$,
$$U(q^{t+1} n + j) = G_j\Big( \big(U(q^i n + s)\big)_{0 \le i \le t, \; -M \le s \le N} \Big). \tag{1}$$

**Step 2 (Self-closing shifted window via $1/q$-contraction).**
Notice that equation (1) is strictly more general than Allouche and Shallit's Theorem 2.2 (`AScrit`), because (1) allows shifts $s \notin [0, q^i - 1]$ at higher levels $1 \le i \le t$. We prove that (1) still closes a finite window under the base-$q$ digit transitions $n \mapsto q n + r$ ($0 \le r \le q - 1$).

Choose integers $A, B \in \mathbb{N}_0$ satisfying
$$A \ge \frac{q(q^t + M)}{q - 1}, \qquad B \ge \frac{q(N + 1)}{q - 1}. \tag{2}$$
(In particular, $A \ge M$ and $B \ge N + 1 \ge 1$.) For each $i \in \{0, 1, \dots, t\}$, define the index interval
$$I_i := \{s \in \mathbb{Z} : -A \le s \le B + q^i - 1\},$$
so $|I_i| = A + B + q^i$ and $D := \sum_{i=0}^t |I_i| = (t + 1)(A + B) + (q^{t+1} - 1)/(q - 1)$. Define the threshold
$$N_0 := \max\left(1, \; A, \; n_1 + \left\lceil \frac{A}{q^{t+1}} \right\rceil\right).$$
For every $n \ge A$, we have $q^i n + s \ge n - A \ge 0$ for all $0 \le i \le t$ and $s \in I_i$, so the state vector
$$W(n) := \big(U(q^i n + s)\big)_{0 \le i \le t, \; s \in I_i} \in \mathcal{A}^D$$
is well-defined for all $n \ge A$ (hence for all $n \ge N_0$).

Fix any $n \ge N_0$ and $r \in \{0, 1, \dots, q - 1\}$. We show that every coordinate $(i, s)$ of $W(q n + r)$, namely $U(q^i(q n + r) + s) = U(q^{i+1} n + q^i r + s)$, is a fixed deterministic function of $W(n)$:

- *Case 1 ($0 \le i \le t - 1$):* Let $i' = i + 1 \le t$ and $s' = q^i r + s$. Since $0 \le r \le q - 1$ and $-A \le s \le B + q^i - 1$,
  $$-A \le s \le q^i r + s \le q^i(q - 1) + B + q^i - 1 = B + q^{i+1} - 1 = B + q^{i'} - 1.$$
  Hence $s' \in I_{i'}$, so $U(q^{i+1} n + q^i r + s)$ is directly the $(i', s')$-coordinate of $W(n)$.

- *Case 2 ($i = t$):* Set $u := q^t r + s$. Then
  $$-A \le u \le q^t(q - 1) + B + q^t - 1 = q^{t+1} + B - 1.$$
  Write $u = q^{t+1} d + j$ by Euclidean division with $d = \lfloor u / q^{t+1} \rfloor \in \mathbb{Z}$ and $j \in \{0, \dots, q^{t+1} - 1\}$. Then
  $$-\left\lceil \frac{A}{q^{t+1}} \right\rceil \le d \le 1 + \left\lfloor \frac{B - 1}{q^{t+1}} \right\rfloor \le 1 + \frac{B}{q^{t+1}}.$$
  In particular, $n + d \ge N_0 - \lceil A / q^{t+1} \rceil \ge n_1$, so recurrence (1) applies at $n' = n + d$:
  $$U(q^{t+1} n + u) = U\big(q^{t+1}(n + d) + j\big) = G_j\Big(\big(U(q^\ell n + q^\ell d + s_0)\big)_{0 \le \ell \le t, \; -M \le s_0 \le N}\Big).$$
  For every $\ell \in \{0, \dots, t\}$ and every $s_0 \in [-M, N]$, we verify that $\tilde{s} := q^\ell d + s_0 \in I_\ell$:
  - *Lower bound:* Using $\lceil x \rceil < x + 1$, $q^\ell \le q^t$, and (2),
    $$-\tilde{s} \le q^\ell \left\lceil \frac{A}{q^{t+1}} \right\rceil + M \le q^t\left(\frac{A}{q^{t+1}} + 1\right) + M = \frac{A}{q} + q^t + M \le A,$$
    so $\tilde{s} \ge -A$.
  - *Upper bound:* Using $q^\ell / q^{t+1} \le 1/q$ and (2),
    $$\tilde{s} \le q^\ell\left(1 + \frac{B}{q^{t+1}}\right) + N \le q^\ell + \frac{B}{q} + N \le q^\ell + B - 1,$$
    so $\tilde{s} \le B + q^\ell - 1$.

  Thus every term $U(q^\ell n + \tilde{s})$ required by $G_j$ is already a coordinate of $W(n)$.

Hence there exist deterministic transition maps $\Phi_r : \mathcal{A}^D \to \mathcal{A}^D$ ($0 \le r \le q - 1$) such that
$$W(q n + r) = \Phi_r\big(W(n)\big) \qquad (\forall n \ge N_0, \; \forall r \in \{0, \dots, q - 1\}). \tag{3}$$

**Step 3 (Explicit MSB-first $q$-DFAO construction).**
Construct the finite MSB-first $q$-DFAO $\mathcal{M} = (Q, \{0, \dots, q-1\}, \delta, q_{\text{init}}, \mathcal{A}, \tau)$ by setting:
- $Q := \{0, 1, \dots, N_0 - 1\} \sqcup \mathcal{A}^D$, with initial state $q_{\text{init}} := 0 \in \{0, \dots, N_0 - 1\}$ (valid since $N_0 \ge 1$).
- Transitions for $r \in \{0, \dots, q - 1\}$:
  - for $k \in \{0, \dots, N_0 - 1\}$: $\delta(k, r) := q k + r$ if $q k + r < N_0$, and $\delta(k, r) := W(q k + r) \in \mathcal{A}^D$ if $q k + r \ge N_0$;
  - for $v \in \mathcal{A}^D$: $\delta(v, r) := \Phi_r(v) \in \mathcal{A}^D$.
- Output map: $\tau(k) := U(k)$ for $k \in \{0, \dots, N_0 - 1\}$, and $\tau(v) := v_{(0, 0)}$ for $v \in \mathcal{A}^D$ (noting $(0, 0)$ is included since $-A \le 0 \le B$).

An immediate induction on word length $|w|$ using (3) shows that for every $w \in \{0, \dots, q - 1\}^*$ representing $n = [w]_q$ (including arbitrary leading zeros, since $\delta(0, 0) = 0$), $\delta^*(0, w) = n$ if $n < N_0$ and $\delta^*(0, w) = W(n)$ if $n \ge N_0$. Therefore $\tau(\delta^*(0, w)) = U([w]_q)$ for all $w$, proving that $U$ is $q$-automatic with $|Q| = N_0 + |\mathcal{A}|^D$ states.

Finally, if $U$ is any $q$-automatic sequence, its $q$-kernel is finite, so there exists $t \ge 0$ such that every $U(q^{t+1} n + j)$ coincides with some $U(q^i n + r)$ ($0 \le i \le t$, $0 \le r < q^i$), which is trivially an instance of Definition 4 with $v_k = 0$. $\blacksquare$

---

### 1.3 Structural Corollaries and Resolution of Problem 2(2) (De-Nesting)

Theorem 1 immediately resolves both parts of Problem 2(2) from `/data/projects/Sequence/problems.md`:

1. **Exact role of balancedness (Lemma 6) vs. non-balanced no-carry rules:**
   > **Proposition 1.1 (Sharp State Bound for No-Carry Base-4 Rules).**
   > Let $a : \mathbb{N}_0 \to \{0, 1\}$ satisfy $a(4n + j) = f_j(a(n), a(2n), a(2n+1), a(2n+a(n)), a(2n+1-a(n)))$ for all $n \ge 1$ and $j \in \{0, 1, 2, 3\}$. Then:
   > - *(Without balance):* The $3$-bit vector $V(n) = (a(n), a(2n), a(2n+1)) \in \{0, 1\}^3$ satisfies $V(2n) = (a(2n), a(4n), a(4n+1)) = \Psi_0(V(n))$ and $V(2n+1) = (a(2n+1), a(4n+2), a(4n+3)) = \Psi_1(V(n))$ for all $n \ge 1$. Hence $a$ is **$2$-automatic** (and $4$-automatic) with minimal MSB-first $2$-DFAO size **at most $1 + 2^3 = 9$**.
   > - *(With balance $a(2n) + a(2n+1) = 1$):* $V(n)$ is restricted to the $4$-element subset $\{(x, y, 1-y) : x, y \in \{0, 1\}\}$, reducing the maximum minimal DFAO size to **$1 + 4 = 5$**. This explains theoretically why every single entry in Appendix Table 1 of `arXiv:2602.23395` has minimal DFAO size $\le 5$.

   Moreover, every no-carry Definition 4 rule (where $j_0 + \Delta(n) \in [0, q^{i_0} - 1]$ for all values in $\mathcal{A}$) reduces directly to Allouche–Shallit's Theorem 2.2 (`AScrit`) at the **exact same order $(q, t)$** via Step 1 multiplexing—no balance condition is ever required.

2. **Same-order irreducibility to `AScrit` when carries/borrows occur:**
   When a Definition 4 nested offset crosses a multiple of $q^{i_0}$—for example $a(2n - a(n)) \in \{a(2n-1), a(2n)\}$ or $a(2n + 1 + a(n)) \in \{a(2n+1), a(2n+2)\}$ at $q = 2, t = 1$—the de-nested recurrence (1) involves shifted higher-level terms $U(2n - 1)$ or $U(2n + 2)$, which are **not permitted** by `AScrit` at the same order $(q, t)$ (since `AScrit` only allows shifts at level $i = 0$ and unshifted $U(q^i n + r)$ with $0 \le r < q^i$ for $1 \le i \le t$). Step 2 of Theorem 1 is precisely the strict extension of `AScrit` needed to handle carries and borrows across all levels $0 \le i \le t$.

3. **Immediate consequence for Problem 5 (Modular Stern Feedback):**
   > **Corollary 1.2.** For every integer modulus $m \ge 2$, the modular Stern feedback sequence $b_m : \mathbb{N}_0 \to \{0, 1, \dots, m-1\}$ defined by $b_m(0) = 0$, $b_m(1) = 1$, and
   > $$b_m(2n) = b_m(n), \qquad b_m(2n+1) = \big(b_m(n) + b_m(n + b_m(n))\big) \bmod m \qquad (n \ge 1)$$
   > is well-defined (since $n + b_m(n) \le 2n$ for all $n \ge m$, and directly checked for $1 \le n < m$) and is **provably $2$-automatic** by Theorem 1 (with $q = 2, t = 0, M = 0, N = m - 1$).

---

## 2. Computational Verification of Theorem 1 and Non-Balanced Surveys

All computations in this section are reproduced by `/data/projects/Sequence/experiments/A2_meta_auto_boundary/exp1_def4_collapse_and_survey.py` and `/data/projects/Sequence/experiments/A2_meta_auto_boundary/exp8_verify_all_theorems.py`. We implemented Theorem 1 directly as an exact constructive compiler (`compile_def4_to_dfao`) that computes the minimal discrete window $(A, B)$, enumerates reachable states of $Q = \{0, \dots, N_0 - 1\} \sqcup \mathcal{A}^D$, applies exact Moore minimization to obtain the provably minimal MSB-first $q$-DFAO, and verifies zero discrepancies against direct simulation on $N = 16{,}384$ to $65{,}536$ terms.

### 2.1 Survey 1A: Exhaustive Enumeration of Non-Balanced Base-4 Rules (No Carry)

We tested all $17{,}408$ nested rules $a(4n+j) = F_j(n)$ ($j \in \{0,1,2,3\}$) drawn from the $10$ Campbell–Cloitre atoms $\{a(n), 1-a(n), a(2n), 1-a(2n), a(2n+1), 1-a(2n+1), a(2n+a(n)), 1-a(2n+a(n)), a(2n+1-a(n)), 1-a(2n+1-a(n))\}$ (with at least one nested atom) for initial conditions $(0, 1, 0, 0)$ and $(0, 1, 1, 1)$.

- **Distribution of minimal $2$-DFAO sizes (non-balanced, non-periodic rules):**
  - Size $2$: $22$ rules; Size $3$: $627$; Size $4$: $802$; Size $5$: $1{,}905$; Size $6$: $1{,}770$; Size $7$: $3{,}456$; Size $8$: $3{,}443$; **Size $9$ (theoretical maximum): $4{,}532$ rules**.
- **Concrete non-balanced, nonlinear 9-state example (`NB9`):**
  $$a(0)=0, \; a(1)=1, \; a(2)=0, \; a(3)=0, \qquad a(4n)=a(n), \quad a(4n+1)=a(n), \quad a(4n+2)=1-a(2n), \quad a(4n+3)=a(2n+a(n)).$$
  Here $a(4n+3) = (1-a(n))a(2n) + a(n)a(2n+1)$ is genuinely quadratic (non-affine) over $\mathbb{F}_2$, the balance condition fails completely, and the exact minimal MSB-first $2$-DFAO (verified on $65{,}536$ terms) has $9$ states (attaining Proposition 1.1's sharp bound $1 + 2^3 = 9$), with empirical density oscillating between $\approx 0.5518$ (at $2^{14}$) and $\approx 0.5754$ (at $2^{15}$).

### 2.2 Surveys 1B–1D & Depth-2 Stress Test: The "Fake Kernel Explosion" Phenomenon

A striking computational discovery emerged when testing Definition 4 rules **with carries/borrows** and comparing our exact MSB-first Theorem 1 compiler against standard empirical $q$-kernel (LSB-first) screening up to depth $7$ on $N = 65{,}536$:

| Rule | Parameters $(q, t, |\mathcal{A}|)$ | Window $(A, B, N_0, D)$ | Raw Reachable States | **Exact Min MSB $q$-DFAO** | Empirical $q$-Kernel ($e \le 7$ for $q=2$, $e \le 5$ for $q=3$) |
| :--- | :---: | :---: | :---: | :---: | :--- |
| Ex. 5 (`A039982`) | $(2, 0, 2)$ | $(2, 0, 2, 3)$ | $7$ | **$3$** | `[1, 3, 5, 6, 6, 6, 6]` |
| Mod Stern $m = 2$ | $(2, 0, 2)$ | $(0, 2, 2, 3)$ | $9$ | **$4$** | `[1, 2, 4, 6, 7, 7, 7, 7]` |
| Mod Stern $m = 3$ | $(2, 0, 3)$ | $(0, 4, 3, 5)$ | $63$ | **$15$** | `[1, 2, 4, 8, 16, 31, 56, 96]` (no stab!) |
| Mod Stern $m = 4$ | $(2, 0, 4)$ | $(0, 6, 4, 7)$ | $410$ | **$59$** | `[1, 2, 4, 8, 16, 32, 64, 127]` (no stab!) |
| Mod Stern $m = 5$ | $(2, 0, 5)$ | $(0, 8, 5, 9)$ | $4{,}958$ | **$571$** | `[1, 2, 4, 8, 16, 32, 64, 128]` (**$0$ collisions!**) |
| B2 (base-4 borrow+carry) | $(2, 1, 2)$ | $(3, 3, 3, 15)$ | $246$ | **$53$** | `[1, 3, 7, 15, 31, 62, 118, 222]` (no stab!) |
| B5 (base-4 double-carry) | $(2, 1, 2)$ | $(3, 3, 3, 15)$ | $246$ | **$66$** | `[1, 3, 7, 15, 31, 63, 120, 212]` (no stab!) |
| T6 ($a(2n)=a(n-2a(n-1))\oplus a(n+1)$) | $(2, 0, 2)$ | $(4, 4, 6, 9)$ | $157$ | **$59$** | `[1, 3, 7, 15, 31, 63, 127, 255]` (**$0$ collisions!**) |
| Depth-2 binary ($q=2, t=0$) | $(2, 0, 2)$ | $(4, 2, 5, 7)$ | $57$ | **$13$** | `[1, 3, 7, 15, 30, 57, 104, 173]` (no stab!) |
| Depth-2 base-4 ($q=2, t=1$) | $(2, 1, 2)$ | $(3, 3, 3, 15)$ | $236$ | **$51$** | `[1, 3, 7, 15, 31, 62, 119, 222]` (no stab!) |
| Q3-A (ternary, $q=3, t=0$) | $(3, 0, 3)$ | $(3, 3, 3, 7)$ | $426$ | **$140$** | `[1, 4, 13, 40, 121, 363]` (no stab!) |
| Q3-B (ternary, $q=3, t=1$) | $(3, 1, 3)$ | $(0, 3, 1, 10)$ | $1{,}045$ | **$75$** | `[1, 4, 13, 40, 121, 364]` (**$0$ collisions!**) |

**Methodological lesson:** Because divide-and-conquer recurrences operate top-down (MSB-first), reversing the automaton to compute the $q$-kernel (LSB-first DFAO) triggers deterministic subset construction and can blow up state counts exponentially (up to $2^{59}$ for `T6`!). Naive empirical $q$-kernel screening therefore produces severe **false negatives** ("fake kernel explosions") on carry/borrow Definition 4 rules; the exact MSB-first window compiler of Theorem 1 resolves them instantaneously with zero error.

---

## 3. Theorem 2: Sharp Boundary I — Non-Power-of-$q$ Linear Scaling

Theorem 1 relies on three structural hypotheses: (i) finite alphabet $\mathcal{A}$, (ii) every RHS linear multiplier is a power of $q$, and (iii) every exponent satisfies $i_0 \le t$ (strict $1/q$ contraction). We now prove that relaxing **(ii) alone**—even with $\mathcal{A} = \{0, 1\}$, strict contraction ($2/3 < 1$), causality, and **zero nesting**—immediately produces a sequence that is **not $b$-automatic for any integer $b \ge 2$**.

> **Theorem 2 (Universal Non-Automaticity under Non-Power-of-$q$ Scaling).**
> Define $U : \mathbb{N}_0 \to \{0, 1\}$ by $U(0) = 0$, $U(1) = 0$, $U(2) = 1$, and for all $n \ge 1$,
> $$U(3n) = U(2n), \qquad U(3n+1) = U(2n+1), \qquad U(3n+2) = 0.$$
> Then:
> 1. $U$ is well-defined for all $n \ge 0$, and its support $S := \{m \ge 0 : U(m) = 1\}$ is precisely the strictly increasing sequence $m_0 < m_1 < m_2 < \cdots$ defined by $m_0 = 2$ and $m_{k+1} = \lfloor 3 m_k / 2 \rfloor$.
> 2. $U$ is **not $b$-automatic for any integer $b \ge 2$**.

### Proof of Theorem 2

**Step 1 (Exact characterization of $S$).**
First note that the map $\psi(x) := \lfloor 3x/2 \rfloor$ satisfies $\psi(2j) = 3j$ and $\psi(2j+1) = 3j+1$, so $\psi$ is strictly increasing on $\mathbb{N}_0$, satisfies $\psi(x) > x$ for all $x \ge 2$, and never takes values congruent to $2 \pmod 3$. Thus $m_0 = 2 < m_1 = 3 < m_2 = 4 < m_3 = 6 < \cdots$ is strictly increasing.

We prove $U(m) = 1 \iff m \in \{m_k : k \ge 0\}$ by strong induction on $m \ge 0$. For $m \in \{0, 1, 2\}$, $U(0) = U(1) = 0$ and $U(2) = 1 = \mathbf{1}_{2 = m_0}$. For $m \ge 3$, write $m = 3n + r$ with $n \ge 1$ and $r \in \{0, 1, 2\}$:
- If $r = 2$: $U(3n+2) = 0$, and $3n+2 \notin \{m_k\}$ since $m_0 = 2 < 3n+2$ and every $m_{k+1} = \psi(m_k) \not\equiv 2 \pmod 3$.
- If $r = 0$: $U(3n) = U(2n)$ with $2n < 3n$. By induction, $U(2n) = 1 \iff 2n = m_k$ for some $k \ge 0 \iff 3n = \psi(2n) = m_{k+1}$ (using injectivity of $\psi$).
- If $r = 1$: $U(3n+1) = U(2n+1)$ with $2n+1 < 3n+1$ (as $n \ge 1$). By induction, $U(2n+1) = 1 \iff 2n+1 = m_k$ for some $k \ge 0 \iff 3n+1 = \psi(2n+1) = m_{k+1}$.

**Step 2 (Asymptotics and logarithmic counting rate).**
For all $k \ge 0$, $\frac{3}{2} m_k - \frac{1}{2} \le m_{k+1} \le \frac{3}{2} m_k$. Setting $c_k := m_k / (3/2)^k$, we obtain
$$c_k - \frac{1}{3 (3/2)^k} \le c_{k+1} \le c_k.$$
Thus $(c_k)_{k \ge 0}$ is non-increasing, and for every $k \ge 0$,
$$c_0 - c_k = \sum_{j=0}^{k-1} (c_j - c_{j+1}) \le \sum_{j=0}^{k-1} \frac{1}{3(3/2)^j} < \frac{1}{3} \cdot \frac{1}{1 - 2/3} = 1.$$
Since $c_0 = m_0 = 2$, the limit $C := \lim_{k \to \infty} c_k$ exists and satisfies $1 \le C \le 2$ (numerically $C \approx 1.6222705029$). Moreover, $0 \le c_k - C = \sum_{j=k}^\infty (c_j - c_{j+1}) \le (3/2)^{-k}$, so
$$C \left(\frac{3}{2}\right)^k \le m_k \le C \left(\frac{3}{2}\right)^k + 1 \qquad (\forall k \ge 0),$$
and $m_{k+1} - m_k = \lfloor m_k / 2 \rfloor \to \infty$ as $k \to \infty$.

Consequently, for any integer base $b \ge 2$ and any $N \ge 1$, the condition $m_k < b^N$ holds precisely for $k = \frac{\log b}{\log(3/2)} N + O(1)$, yielding
$$\lim_{N \to \infty} \frac{|S \cap [1, b^N)|}{N} = \frac{\log b}{\log(3/2)}. \tag{4}$$

**Step 3 (Rationality obstruction for sparse $b$-automatic sets).**
Suppose for contradiction that $U$ is $b$-automatic for some integer $b \ge 2$. Let $\mathcal{M} = (Q, \Sigma_b, \delta, q_0, F)$ be an MSB-first $b$-DFA recognizing the canonical base-$b$ language $L = \{(m)_b : m \in S\} \subseteq \{1, \dots, b-1\}\Sigma_b^*$. Let $Q_{\text{inf}} \subseteq Q$ be the set of states reachable from $q_0$ by infinitely many canonical words. Because $Q$ is finite, there exists $L_0 \ge 1$ such that $\delta^*(q_0, x) \in Q_{\text{inf}}$ for every canonical word $x$ of length $L_0$.

We claim that for every $q \in Q_{\text{inf}}$ and every $r \ge 0$,
$$a_q(r) := \big|\{y \in \Sigma_b^r : \delta^*(q, y) \in F\}\big| \in \{0, 1\}.$$
Indeed, if there existed two distinct words $y_1, y_2 \in \Sigma_b^r$ accepted from $q$, then for every one of the infinitely many canonical prefixes $x$ reaching $q$, both $n_1 = [x y_1]_b$ and $n_2 = [x y_2]_b$ would lie in $S$ with $0 < |n_1 - n_2| = |[y_1]_b - [y_2]_b| < b^r$, contradicting $m_{k+1} - m_k \to \infty$.

Observe further that if $q \in Q_{\text{inf}}$, then $\delta(q, d) \in Q_{\text{inf}}$ for all $d \in \Sigma_b$. Hence the binary vector $v(r) := (a_q(r))_{q \in Q_{\text{inf}}} \in \{0, 1\}^{|Q_{\text{inf}}|}$ satisfies the deterministic recurrence
$$a_q(r + 1) = \sum_{d=0}^{b-1} a_{\delta(q, d)}(r) \qquad (\forall q \in Q_{\text{inf}}, \; \forall r \ge 0).$$
Because $v(r)$ takes values in the finite set $\{0, 1\}^{|Q_{\text{inf}}|}$, the sequence $(v(r))_{r \ge 0}$ is ultimately periodic by the Pigeonhole Principle. For every $R \ge L_0$, the count of elements of $S$ of base-$b$ length $R$ is
$$c(R) := |S \cap [b^{R-1}, b^R)| = \sum_{\substack{x \in \{1,\dots,b-1\}\Sigma_b^{L_0 - 1}}} a_{\delta^*(q_0, x)}(R - L_0),$$
which is therefore also ultimately periodic in $R$, say with period $P \ge 1$ for $R \ge R_0$. Hence
$$\lim_{N \to \infty} \frac{|S \cap [1, b^N)|}{N} = \lim_{N \to \infty} \frac{1}{N} \sum_{R=1}^{N} c(R) = \frac{1}{P} \sum_{j=0}^{P-1} c(R_0 + j) \in \mathbb{Q}.$$
Comparing with (4) gives $\frac{\log b}{\log(3/2)} = \frac{u}{v}$ for some positive integers $u, v$, so $2^u b^v = 3^u$, contradicting unique prime factorization since $2 \mid 2^u b^v$ while $2 \nmid 3^u$. $\blacksquare$

*(Computational cross-check in `exp8_verify_all_theorems.py`: verified exact agreement of $S$ and $\{m_k\}$ on $[0, 10^6)$, with $33$ terms up to $m_{32} = 699{,}913$ and $\max |m_k - C(3/2)^k| \le 0.788$; empirical $k$-kernels grow without stabilizing for all $k \in \{2, 3, 4, 5, 6\}$.)*

---

## 4. Theorem 3: Sharp Boundary II — Same-Level Causal Reference ($i_0 = t + 1$)

We now keep the base **strictly pure** ($q = 2$, every RHS multiplier is a power of $2$) and the alphabet **binary** ($\mathcal{A} = \{0, 1\}$), and relax **only** the strict-contraction bound $i_0 \le t$ of Definition 4 to $i_0 = t + 1$ (preserving causal well-definedness, i.e., every RHS index is strictly less than the LHS index).

> **Theorem 3 (Universal Non-Automaticity at the Same-Level Boundary $i_0 = t + 1$).**
> Define $a : \mathbb{N}_0 \to \{0, 1\}$ by $a(0) = 0$, $a(1) = 0$, $a(2) = 1$, $a(3) = 0$, and for all $n \ge 1$,
> $$a(4n) = a(2n), \qquad a(4n+1) = a(4n-1) \oplus a(2n), \qquad a(4n+2) = a(2n) \cdot a(4n-1), \qquad a(4n+3) = a(4n+1).$$
> *(Equivalently, at the minimal order $(q, t, i_0) = (2, 0, 1)$ over the quaternary alphabet $\mathcal{A} = \{0, 1, 2, 3\}$, the sequence $u(0) = 0$, $u(1) = 2$, $u(2n) = 2 e(n) + (c \oplus e(n))$, $u(2n+1) = 2(e(n) \cdot c) + (c \oplus e(n))$ with $e(n) = \lfloor u(n)/2 \rfloor$ and $c = u(2n-1) \bmod 2$ satisfies $\lfloor u(m)/2 \rfloor = a(2m)$ for all $m \ge 0$.)*
>
> **Then $a$ (and $u$) is well-defined for all $n \ge 0$, and is NOT $b$-automatic for ANY integer $b \ge 2$.**

### Proof of Theorem 3

**Step 1 (Decomposition into marker and parity-state streams).**
Well-definedness holds by induction on $n \ge 1$, since $2n < 4n$, $4n - 1 < 4n + 1$, and $4n + 1 < 4n + 3$. Set
$$e(m) := a(2m) \in \{0, 1\} \quad (m \ge 0), \qquad c_n := a(4n + 3) \in \{0, 1\} \quad (n \ge 0).$$
Then $e(0) = 0$, $e(1) = 1$, $c_0 = a(3) = 0$, and because $a(4n - 1) = a(4(n-1) + 3) = c_{n-1}$, the defining equations become, for all $n \ge 1$:
$$e(2n) = e(n), \qquad e(2n + 1) = e(n) \cdot c_{n-1}, \qquad c_n = c_{n-1} \oplus e(n). \tag{5}$$

We record two immediate properties of $e$:
- **Claim A (All powers of $2$ lie in the support):** $e(2^k) = 1$ for all $k \ge 0$.  
  *Proof:* $e(1) = 1$, and $e(2^{k+1}) = e(2^k)$ by (5).
- **Claim B (Empty dyadic tails):** For every $k \ge 2$ and every integer $m \in [3 \cdot 2^{k-1}, \; 2^{k+1})$, we have $e(m) = 0$.  
  *Proof:* By induction on $k \ge 2$. For $k = 2$, $[6, 8) = \{6, 7\}$; direct evaluation from (5) gives $e(2)=1, e(3)=0, c_1=1$; $e(4)=1, e(5)=1, c_2=0$; $e(6)=e(3)=0, e(7)=e(3)c_2=0$. For the inductive step, if $m \in [3 \cdot 2^k, 2^{k+2})$, then $n = \lfloor m/2 \rfloor \in [3 \cdot 2^{k-1}, 2^{k+1})$, so $e(n) = 0$ by the induction hypothesis, whence $e(m) \in \{e(n), e(n) c_{n-1}\} = \{0\}$.

Note also that if $a$ is $b$-automatic for some integer $b \ge 2$, then its arithmetic subsequence $e(m) = a(2m)$ is $b$-automatic (Allouche–Shallit, *Automatic Sequences*, Theorem 6.8.1). Thus it suffices to show that $e$ is not $b$-automatic for any integer $b \ge 2$. We split into two exhaustive cases.

---

**Case 1: $b = 2^r$ is a power of $2$ ($r \ge 1$).**
Since $2^r$-automaticity is equivalent to $2$-automaticity (Allouche–Shallit, Theorem 6.6.4), suppose for contradiction that $e$ is $2$-automatic. For each $k \ge 0$, define the dyadic marker count
$$M_k := \sum_{n=2^k}^{2^{k+1}-1} e(n).$$
By (5),
$$M_{k+1} = \sum_{n=2^k}^{2^{k+1}-1} \big(e(2n) + e(2n+1)\big) = \sum_{n=2^k}^{2^{k+1}-1} e(n)\big(1 + c_{n-1}\big).$$
Because $c_n = c_{n-1} \oplus e(n)$, the bit $c_{n-1}$ flips **if and only if** $e(n) = 1$. Therefore, along the $M_k$ indices $n \in [2^k, 2^{k+1})$ with $e(n) = 1$, the values of $c_{n-1}$ strictly alternate between $0$ and $1$. Hence the number of such indices with $c_{n-1} = 1$ is either $\lfloor M_k / 2 \rfloor$ or $\lceil M_k / 2 \rceil$, so
$$\left| M_{k+1} - \frac{3}{2} M_k \right| \le \frac{1}{2} \qquad (\forall k \ge 0).$$
Let $r_k := M_k / (3/2)^k$. Then $|r_{k+1} - r_k| \le \frac{1}{3(3/2)^k}$ for all $k \ge 0$, so $(r_k)$ is Cauchy and converges to $C_0 := \lim_{k \to \infty} r_k$. Since $M_2 = e(4) + e(5) + e(6) + e(7) = 2$, we have $r_2 = 8/9$, and
$$|C_0 - r_2| \le \sum_{j=2}^{\infty} \frac{1}{3(3/2)^j} = \frac{4}{9} \implies C_0 \in \left[\frac{4}{9}, \frac{4}{3}\right],$$
in particular $C_0 > 0$ (numerically $C_0 \approx 0.81129$). Furthermore, for all $k \ge 0$,
$$\left| M_k - C_0 \left(\frac{3}{2}\right)^k \right| = \left(\frac{3}{2}\right)^k |r_k - C_0| \le \left(\frac{3}{2}\right)^k \sum_{j=k}^{\infty} \frac{1}{3(3/2)^j} = 1. \tag{6}$$

Now let $\mathcal{M} = (Q, \{0, 1\}, \delta, q_0, F)$ be an MSB-first $2$-DFA recognizing the canonical binary language $L_2 = \{(m)_2 : e(m) = 1\}$. Let $T \in \mathbb{Z}_{\ge 0}^{|Q| \times |Q|}$ be its adjacency matrix ($T_{p, q} = |\{d \in \{0, 1\} : \delta(p, d) = q\}|$), let $u \in \mathbb{Z}^{|Q|}$ be the indicator vector of $\delta(q_0, 1)$, and let $v \in \mathbb{Z}^{|Q|}$ be the indicator vector of $F$. Every $m \in [2^k, 2^{k+1})$ has a unique canonical binary representation beginning with `1` followed by $k$ digits in $\{0, 1\}$, so $M_k = u^T T^k v$ for all $k \ge 0$. Since each row sum of $T$ is at most $2$, the generating function
$$F(x) := \sum_{k=0}^{\infty} M_k x^k = u^T (I - x T)^{-1} v = \frac{P(x)}{Q(x)}$$
converges on $|x| < 1/2$, where $Q(x) := \det(I - x T) \in \mathbb{Z}[x]$ satisfies $Q(0) = 1$, and $P(x) \in \mathbb{Z}[x]$ (by Cramer's rule).

Define $R(x) := \sum_{k=0}^{\infty} (M_k - C_0 (3/2)^k) x^k$. By (6), $R(x)$ is analytic on the entire open unit disk $|x| < 1$. On $|x| < 1/2$, $F(x) = \frac{C_0}{1 - \frac{3}{2} x} + R(x)$, so multiplying by $(1 - \frac{3}{2} x) Q(x)$ gives
$$\left(1 - \frac{3}{2} x\right) \big(P(x) - Q(x) R(x)\big) = C_0 Q(x).$$
Both sides are analytic on $|x| < 1$, so by the identity theorem this equality holds throughout $|x| < 1$. Evaluating at $x = 2/3 \in (0, 1)$ gives $0 = C_0 Q(2/3)$, hence $Q(2/3) = 0$ (since $C_0 \ge 4/9 > 0$). Writing $Q(x) = 1 + q_1 x + \cdots + q_d x^d$ with $q_i \in \mathbb{Z}$ and multiplying $Q(2/3) = 0$ by $3^d$ yields
$$3^d = -2 \sum_{i=1}^{d} q_i 2^{i-1} 3^{d-i} \in 2\mathbb{Z},$$
contradicting that $3^d$ is odd.

---

**Case 2: $b \ge 2$ is NOT a power of $2$.**
Suppose for contradiction that $e$ is $b$-automatic, and let $\mathcal{M} = (Q, \Sigma_b, \delta, q_0, F)$ be an MSB-first $b$-DFA recognizing $L_b = \{(m)_b : e(m) = 1\} \subseteq \{1, \dots, b-1\}\Sigma_b^*$. By Claim A, $L_b$ is infinite. Let $Q_{\text{inf}} \subseteq Q$ be the set of states reachable from $q_0$ by infinitely many canonical words; choose $L_0 \ge 1$ so that every canonical word of length $L_0$ ends in $Q_{\text{inf}}$. Since $L_b$ contains words of arbitrarily large length, by the Pigeonhole Principle there exists a state $q \in Q_{\text{inf}}$ whose accepted length set
$$A_q := \big\{r \ge 0 : \exists y \in \Sigma_b^r, \; \delta^*(q, y) \in F\big\}$$
is infinite.

For $r \ge 0$, define the reachable subset $S_r := \{\delta^*(q, y) : y \in \Sigma_b^r\} \subseteq Q$. Because $S_{r+1} = \{\delta(p, d) : p \in S_r, d \in \Sigma_b\}$ is a deterministic function of $S_r \in 2^Q$, the sequence $(S_r)_{r \ge 0}$ is ultimately periodic: there exist $R_0 \ge 0$ and $P \ge 1$ such that $S_{r + P} = S_r$ for all $r \ge R_0$. Since $A_q = \{r \ge 0 : S_r \cap F \ne \emptyset\}$ is infinite, there exists $r_0 \ge R_0$ with $r_0 \in A_q$, and therefore
$$r_0 + P t \in A_q \qquad (\forall t \ge 0).$$

Because $q \in Q_{\text{inf}}$ is reachable by infinitely many canonical words, choose a canonical word $w \in \{1, \dots, b-1\}\Sigma_b^*$ with $\delta^*(q_0, w) = q$ and integer value $u := [w]_b \ge 4$. Then $\frac{2u}{u+1} \ge \frac{8}{5} > \frac{3}{2}$, so the open interval
$$J := \left(\log_2 \frac{3}{2}, \; \log_2 \frac{2 u}{u + 1}\right) \subset (0, 1)$$
is nonempty. Because $b$ is not a power of $2$, $\theta := P \log_2 b$ is irrational (if $P \log_2 b = p/q$, then $b^{P q} = 2^p$, forcing $b$ to be a power of $2$). By Kronecker's theorem, the fractional parts $\{t \theta + \log_2(u b^{r_0})\}$ ($t \ge 1$) are dense in $[0, 1)$, so there exist infinitely many integers $t \ge 1$ for which $t \theta + \log_2(u b^{r_0}) \bmod 1 \in J$. Choosing $t$ sufficiently large that $k := \lfloor t \theta + \log_2(u b^{r_0}) \rfloor \ge 2$, and setting $j := r_0 + P t \in A_q$, we obtain
$$\log_2 \frac{3}{2} < \log_2(u b^j) - k < \log_2 \frac{2 u}{u + 1} \implies 3 \cdot 2^{k-1} < u b^j < (u + 1) b^j < 2^{k+1}.$$
Because $j \in A_q$, there exists $y \in \Sigma_b^j$ such that $\delta^*(q, y) \in F$, so $\delta^*(q_0, w y) \in F$. Hence $m := [w y]_b = u b^j + [y]_b \in [u b^j, (u+1)b^j)$ satisfies $e(m) = 1$. On the other hand, $[u b^j, (u+1)b^j) \subset [3 \cdot 2^{k-1}, 2^{k+1})$ with $k \ge 2$, so Claim B forces $e(m) = 0$, a contradiction. $\blacksquare$

*(Computational cross-check in `exp8_verify_all_theorems.py`: verified $a(2m) = \lfloor u(m)/2 \rfloor$, Claim A, Claim B, $|M_{k+1} - \frac{3}{2} M_k| \le \frac{1}{2}$, and $|M_k - C_0(3/2)^k| \le 1$ on all $m < 2^{19} = 524{,}288$; empirical $k$-kernels of $a$ grow without stabilizing for all $k \in \{2, 3, 4, 5, 6\}$.)*

---

## 5. Purely Nested Same-Level Candidate at Minimum Parameters $(q, t, i_0, |\mathcal{A}|) = (2, 0, 1, 2)$

Our systematic scan of purely nested binary recurrences at the absolute minimal boundary parameters $(q, t, i_0, |\mathcal{A}|) = (2, 0, 1, 2)$ (`exp2_boundary_hunt.py`, `exp4_probe_quadratic.py`, `exp5_verify_class1b_proof.py`) uncovered a remarkably clean sequence:
$$b(0) = 0, \quad b(1) = 1, \qquad b(2n) = 1 - b\big(2n - 1 - b(n)\big), \qquad b(2n+1) = b\big(2n - b(n)\big) \qquad (n \ge 1).$$

### 5.1 Proved Structural Properties

Write $P_n := (x_n, y_n) := (b(2n), b(2n+1)) \in \{0, 1\}^2$ for $n \ge 1$. Direct case analysis on $b(n) \in \{0, 1\}$ gives a 4-state $2$-uniform sequential transducer $T$:
$$P_n = \begin{cases} (1 - y_{n-1}, \; 1 - y_{n-1}) & \text{if } b(n) = 0, \\ (1 - x_{n-1}, \; y_{n-1}) & \text{if } b(n) = 1. \end{cases}$$
From this 4-state transducer, we establish three exact properties with elementary proofs:

1. **Exact running-parity & run-length identities:**
   $$y_n = y_{n-1} \oplus \big(1 - b(n)\big), \qquad d_n := x_n \oplus y_n = \begin{cases} 0 & \text{if } b(n) = 0, \\ 1 \oplus d_{n-1} & \text{if } b(n) = 1. \end{cases}$$
   Thus $y_n = b(2n+1)$ is the running parity of zeros in $b[1 \dots n]$, while $d_n = b(2n) \oplus b(2n+1)$ is the parity of the trailing run of ones at position $n$.
2. **Exact complement symmetry:** For every state $P \in \{0, 1\}^2$ and every binary word $w$, $T(\overline{P}, w) = \overline{T(P, w)}$.
3. **Exact injective decoding:** For every $m \ge 1$, both $(P_n, b[n+1 \dots n+m]) \mapsto b[2n \dots 2n+2m+1]$ and $(y_n, b[n+1 \dots n+m]) \mapsto b[2n+1 \dots 2n+2m+2]$ are strictly injective, because $b(n+k) = 1 \oplus y_{n+k} \oplus y_{n+k-1}$ recovers every input bit $b(n+k)$ uniquely from the odd-indexed output bits.
4. **Exact $2$-synchronization at length $5$ (Proposition 5.1):** No binary word of length $L \ge 5$ occurs at both an even index and an odd index in $b$.  
   *Proof:* The allowed block transitions $P_k \to P_{k+1}$ are $00 \to \{11, 10\}$, $11 \to \{00, 01\}$, $10 \to \{00, 11\}$, and $01 \to \{00, 11\}$. In particular, the only predecessor of $01$ is $11$ (ending in $1$), so `001` never starts at an odd index; symmetrically `110` never starts at an odd index. Suppose $w = c_0 c_1 c_2 c_3 c_4$ occurs at both an even and an odd index. By complement symmetry, assume $c_0 = 0$.
   - If $c_1 = 0$, even alignment gives $P_0 = 00$, forcing $c_2 = 1$; then odd alignment has `001` starting at an odd index, impossible.
   - If $c_1 = 1$, even alignment gives $P_0 = 01$, forcing $P_1 = c_2 c_3 \in \{00, 11\}$. If $c_2 c_3 = 00$, even alignment forces $c_4 = 1$, so odd alignment has $P'_1 = 10 \to P'_2 = 01$, impossible. If $c_2 c_3 = 11$, odd alignment has $P'_1 = 11$ followed by $c_3 = 1$, impossible. $\blacksquare$

### 5.2 Empirical Quadratic Complexity and Conditional Separation

On $N = 2^{19} = 524{,}288$, the factor complexity $p_b(n)$ grows cleanly quadratically:
$$p_b(8) = 58, \quad p_b(16) = 242, \quad p_b(32) = 988, \quad p_b(64) = 3{,}960, \quad p_b(128) = 15{,}884 \quad \big(p_b(n)/n^2 \approx 0.97\big).$$
Moreover, for every factor $w$ of length $L \le 12$ occurring in $b[2 \dots 2^{17}]$, the set $S(w)$ of preceding states $P_{n-1}$ is $100\%$ closed under complementation ($|S(w)| \in \{2, 4\}$; zero factors have $|S(w)| = 1$). By items 3 and 4 above, if every factor $w$ of length $m \ge 2$ occurs with both $y_n = 0$ and $y_n = 1$, then $|\mathcal{F}_{2m+2}^{\text{even}}| \ge 2 p_b(m)$ and $|\mathcal{F}_{2m+2}^{\text{odd}}| \ge 2 p_b(m)$ are disjoint, yielding $p_b(2m+2) \ge 4 p_b(m)$ and hence $p_b(n) = \Omega(n^2)$ (which independently implies non-$k$-automaticity for all $k \ge 2$ by Cobham's linear-complexity theorem). Proving this two-phase occurrence property unconditionally is a clean open problem.

---

## 6. Complete Boundary Map

The exact boundary between $q$-automaticity and non-automaticity around Campbell–Cloitre Definition 4 is now completely charted:

| Regime | Alphabet $\mathcal{A}$ | RHS Scaling Multipliers | Exponent Bound | Status | Proof / Reference |
| :--- | :---: | :---: | :---: | :--- | :--- |
| Balanced Def. 4 (Campbell–Cloitre) | $\{0, 1\}$ | $q^i$ | $i_0 \le t$, no carry | **$q$-automatic** ($\le 5$ states for $q=2, t=1$) | Lemma 6 + Prop. 1.1 |
| Non-balanced Def. 4, no carry | Finite | $q^i$ | $i_0 \le t$, no carry | **$q$-automatic** ($\le 1 + |\mathcal{A}|^3 = 9$ for $q=2, t=1, |\mathcal{A}|=2$) | Theorem 1 + Prop. 1.1 |
| General Def. 4 (with carries/borrows, arbitrary finite depth $L$) | Finite | $q^i$ | $i_0 \le t$ | **ALWAYS $q$-automatic** ($\le N_0 + |\mathcal{A}|^D$ states) | **Theorem 1** |
| Non-power-of-$q$ scaling | $\{0, 1\}$ | $2n$ in base $3$ | Contraction $2/3 < 1$ | **NOT $b$-automatic for ANY $b \ge 2$** | **Theorem 2** |
| Same-level causal ($i_0 = t + 1$) | $\{0, 1\}$ (or $\{0,1,2,3\}$) | Pure powers of $2$ | $i_0 = t + 1$ | **NOT $b$-automatic for ANY $b \ge 2$** | **Theorem 3** |
| Unbounded alphabet (Meta-Regular) | $\mathbb{N}_0$ (infinite) | $q^i$ | $i_0 \le t$ | Leaves automatic world (Problem 4–7) | Step 1 multiplexing fails |

---

## 7. Artifact & Reproducibility Index

All scripts are self-contained pure Python 3 (stdlib only) inside `/data/projects/Sequence/experiments/A2_meta_auto_boundary/`:

- `/data/projects/Sequence/experiments/A2_meta_auto_boundary/exp1_def4_collapse_and_survey.py` — Constructive Theorem 1 compiler (`compile_def4_to_dfao`), Moore minimizer, and Surveys 1A–1D (including the $17{,}408$ non-balanced base-4 rules and modular Stern $m = 2, 3, 4, 5$).
- `/data/projects/Sequence/experiments/A2_meta_auto_boundary/exp2_boundary_hunt.py` — Systematic scans across Boundary 1 (same-level $i_0 = t + 1$) and Boundary 2 (non-power-of-$q$ scaling).
- `/data/projects/Sequence/experiments/A2_meta_auto_boundary/exp3_analyze_boundary1.py` — Factor complexity and transducer analysis of top Boundary 1 candidates (`Class1a`, `Class1b`, `R7`, binary partitions mod 3).
- `/data/projects/Sequence/experiments/A2_meta_auto_boundary/exp4_probe_quadratic.py` — Exact state-pair transducer verification and quadratic factor complexity computation for `Class1b-simple`.
- `/data/projects/Sequence/experiments/A2_meta_auto_boundary/exp5_verify_class1b_proof.py` — Verification of $2$-synchronization at length $5$, complement-state closure, and $d_n$ run-length identity.
- `/data/projects/Sequence/experiments/A2_meta_auto_boundary/exp6_exact_family_proof.py` — Dyadic block inspection of `Class1b-simple` and exhaustive scan of $256$ uniform same-level rules $a(n) = f(a(n-1), a(n-2), a(\lfloor n/2 \rfloor))$.
- `/data/projects/Sequence/experiments/A2_meta_auto_boundary/exp7_test_4line_binary.py` — Verification of Theorem 3's 4-line binary recurrence and dyadic marker counts $M_k$.
- `/data/projects/Sequence/experiments/A2_meta_auto_boundary/exp8_verify_all_theorems.py` — Complete end-to-end verification suite for Theorems 1, 2, 3, depth-2 nested stress tests, and the 9-state non-balanced example `NB9`.

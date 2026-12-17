# Exact Factor Complexity of $\mathcal{M}_1$ and Complete Classification of the 25 Base-4 Balanced Meta-Automatic Sequences

**Workspace directory:** `/data/projects/Sequence/experiments/A1_M1_25family`

This report solves Problem 1 of `/data/projects/Sequence/problems.md`, building directly on Campbell and Cloitre, *Meta-Automatic Sequences* (`arXiv:2602.23395`). All computational verifications are reproducible via the pure Python 3 scripts in `/data/projects/Sequence/experiments/A1_M1_25family/`.

---

## Executive Summary of Main Results

1. **Rigorous, Walnut-free proof of the exact factor complexity $p_{\mathcal{M}_1}(n)$ of $\mathcal{M}_1$ (A392736) for all $n \ge 1$** (Section 1):
   - For all $k \ge 5$, $p_{\mathcal{M}_1}(2^k) = 7 \cdot 2^k - 18$.
   - The right-special factor count $\#\mathrm{RS}_{\mathcal{M}_1}(n) = p_{\mathcal{M}_1}(n+1) - p_{\mathcal{M}_1}(n)$ has exact range $\{2, 3, 5, 6, 7, 8, 9\}$ over $n \ge 1$ (note $4$ never occurs), and $\{6, 7, 8\}$ for all $n \ge 31$.
   - For $n \ge 32$, $p_{\mathcal{M}_1}(n)$ is given by an explicit piecewise-linear formula whose breakpoints depend on $k = \lfloor \log_2 n \rfloor \pmod 6$, with tiny constant offsets $+0, +2, +4$ on top of $2^k, 5 \cdot 2^{k-2}, 7 \cdot 2^{k-2}$ that cancel identically across each dyadic interval $[2^k, 2^{k+1})$.
   - **Conceptual explanation of the period-6 phenomenon:** The uncoded $4$-uniform fixed point $x = \sigma^\omega(\mathsf{0})$ has exact mod-$4$ synchronization length $15$, is first-letter and last-letter bijective with last-letter permutation $\pi = (\mathsf{0}\ \mathsf{2}\ \mathsf{1})(\mathsf{3})$ of order $3$, and has period-1 complexity $p_x(2^k) = 7 \cdot 2^k - 6$ ($k \ge 3$). Applying the coding $\tau$ (which yields an injective $4$-uniform morphism $\phi = \tau \circ \sigma$ with exact mod-$4$ synchronization length $29$) maps each bispecial factor $v$ of $x$ to bispecial factors of $\mathcal{M}_1$ of lengths $4|v| + L + R$ with $L, R \in \{0, 2\}$ determined by $\pi^j \cdot E_x(v)$. Because $\pi^3 = \mathrm{id}$, the offsets cycle with period $3$ in base $4$, i.e., period $6$ in $k = \lfloor \log_2 n \rfloor$.
   - The sequence $n \mapsto \#\mathrm{RS}_{\mathcal{M}_1}(n)$ has exact $2$-kernel size $48$ and exact $4$-kernel size $32$.

2. **Universal Base-2 $\mathbb{F}_2$-Affine Realization of all 25 Specializations in Appendix Table 1** (Section 2):
   - Setting $s(n) = (a(n), a(2n)) \in \mathbb{F}_2^2$, Lemma 6 converts every specialization $(F, G)$ directly into a **base-2** $\mathbb{F}_2$-affine transition system for all $n \ge 1$:
     $$s(2n) = \bigl(y, F(x,y)\bigr), \qquad s(2n+1) = \bigl(y \oplus 1, G(x,y)\bigr).$$
   - This immediately proves that every specialization has a minimal base-$4$ DFAO of at most $4$ states when $F(0,0) = 0$ and at most $5$ states when $F(0,0) = 1$, explains why the minimal base-$2$ and base-$4$ DFAO sizes are equal (`D2 = D4`) for $24$ of the $25$ sequences (all except Row 1), and gives a two-line base-$2$ proof of $\mathcal{M}_2(n) = \mathbf{t}(q_2(n))$.

3. **Two Corrections to Appendix Table 1 of `arXiv:2602.23395`** (Section 2.2):
   - **Row 1**, $(F, G) = (a(n), a(n))$, is **not** Thue–Morse. Its initial terms are $0, 1, 0, 1, 1, 0, 1, 0, \dots$ (distinct from $\mathbf{t} = 0, 1, 1, 0, 1, 0, 0, 1, \dots$). It has minimal base-$4$ DFAO size $2$ (morphism $0 \mapsto 0101, 1 \mapsto 1010$) but minimal base-$2$ DFAO size $4$, satisfies $a_1(n) = \mathbf{t}(q_{\mathrm{even}}(n)) = \bigoplus_{k \ge 0} b_{2k}$, and has $p_1(2^k) = \frac{5}{2} \cdot 2^k - 2$ (even $k \ge 4$) and $3 \cdot 2^k - 2$ (odd $k \ge 3$).
   - **Row 12**, $(F, G) = (a(2n+1), a(2n))$, is **not** the complement of $\mathcal{Q}$. Because $\mathcal{Q}(2n+1) = \mathcal{Q}(n)$ for all $n \ge 1$ and $a(0)=0, a(1)=1$ are fixed by the skeleton, Row 12 is **identically equal to $\mathcal{Q}$** for all $n \ge 0$.
   - In addition, **Row 7**, $(a(2n), a(2n))$, is purely $2$-periodic ($a_7(n) = n \bmod 2$ for all $n \ge 0$, with $2$-state DFAO), not merely ultimately periodic.

4. **All 13 Explicit Closed-Form Binary Digit Formulas (Including All 4 Doubly Nested Sequences)** (Section 3):
   - All **four** doubly nested sequences (#19, #20 = $\mathcal{M}_2$, #24, #25), including **both 5-state doubly nested sequences**, share the uniform order-$3$ base-$2$ linear matrix $L = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{F}_2)$ and admit closed-form Thue–Morse bit-masking formulas:
     - #19 $(a(2n+a(n)), a(2n+a(n)))$: $a_{19}(n) = \mathbf{t}(q_1(n))$ (zeroing bits $m \equiv 1 \pmod 3$);
     - #20 $(a(2n+a(n)), a(2n+1-a(n))) = \mathcal{M}_2$: $a_{20}(n) = \mathbf{t}(q_2(n))$ (zeroing bits $m \equiv 2 \pmod 3$);
     - #24 $(a(2n+1-a(n)), a(2n+a(n)))$ (5-state): $a_{24}(n) = \mathbf{t}(q_2(n)) \oplus \mathbf{1}[\lfloor \log_2 n \rfloor \equiv 1 \pmod 3]$ ($n \ge 1$);
     - #25 $(a(2n+1-a(n)), a(2n+1-a(n)))$ (5-state): $a_{25}(n) = \mathbf{t}(q_1(n)) \oplus \mathbf{1}[\lfloor \log_2 n \rfloor \equiv 1 \pmod 3]$ ($n \ge 1$).
   - The 5-state non-nested sequence #13 $(a(2n+1), a(2n+1))$ satisfies $a_{13}(n) = (n \bmod 2) \oplus (\lfloor \log_2 n \rfloor \bmod 2)$ for $n \ge 1$.
   - The two rank-1 + order-2 sequences #6 $(a(2n), a(n))$ and #11 $(a(2n+1), a(n))$ admit explicit closed-form binary run-length parity formulas.
   - By contrast, the four sequences #4, #5 ($\mathcal{M}_1$), #16, #21 have base-$2$ linear group $\langle L_0, L_1 \rangle = \mathrm{GL}_2(\mathbb{F}_2) \cong S_3$ and affine group $\langle B_0, B_1 \rangle = \mathrm{AGL}_2(\mathbb{F}_2) \cong S_4$ (order $24$), obstructing any linear bit-masking representation.

5. **Exact Factor Complexities Across the Entire 25-Family** (Section 4):
   - Every single one of the $24$ non-periodic sequences satisfies an exact power-of-two formula $p(2^e) = \alpha_{e \bmod P} \cdot 2^e + \beta_{e \bmod P}$ with $P \in \{1, 2, 3\}$ (verified up to $n = 16384$).
   - Exact piecewise-linear closed-form formulas are established and verified on $1 \le n \le 65536$ for #1, #4/#5 ($\mathcal{M}_1$), #6, #9/#10, #13, #16, #19, #24, and #25.
   - Exact language symmetries: $a_4(n) = 1 - \mathcal{M}_1(2^m + n)$ and $a_9(n) = 1 - a_{10}(2^m + n)$ for all $0 \le n < 2^m$, proving $p_{a_4}(n) = p_{\mathcal{M}_1}(n)$ and $p_{a_9}(n) = p_{a_{10}}(n)$ for all $n \ge 0$.

---

## Part 1: Exact Factor Complexity of $\mathcal{M}_1$ (A392736)

Recall from Corollary 11 of `arXiv:2602.23395` that $\mathcal{M}_1 = \tau(x)$, where $x = \sigma^\omega(\mathsf{0}) \in \{\mathsf{0}, \mathsf{1}, \mathsf{2}, \mathsf{3}\}^\omega$ is the fixed point of the $4$-uniform morphism
$$\sigma(\mathsf{0}) = \mathsf{0112}, \qquad \sigma(\mathsf{1}) = \mathsf{1230}, \qquad \sigma(\mathsf{2}) = \mathsf{2301}, \qquad \sigma(\mathsf{3}) = \mathsf{3023},$$
and $\tau: \{\mathsf{0}, \mathsf{1}, \mathsf{2}, \mathsf{3}\} \to \{0, 1\}$ is the coding $\tau(\mathsf{0}) = \tau(\mathsf{2}) = 0$, $\tau(\mathsf{1}) = \tau(\mathsf{3}) = 1$.

Equivalently, since $x = \sigma(x)$, we have $\mathcal{M}_1 = (\tau \circ \sigma)(x) = \phi(x)$, where $\phi = \tau \circ \sigma$ is the **injective** $4$-uniform morphism
$$\phi(\mathsf{0}) = 0110, \qquad \phi(\mathsf{1}) = 1010, \qquad \phi(\mathsf{2}) = 0101, \qquad \phi(\mathsf{3}) = 1001.$$

### 1.1 Exact Length-2 Factors, Primitivity, and Synchronization

Closing $\{\mathsf{0}\}$ under $\sigma$ shows that all four letters occur in $x$ ($L_1(x) = \{\mathsf{0}, \mathsf{1}, \mathsf{2}, \mathsf{3}\}$), and $M_{\mathcal{M}_1}^2 > 0$, so $\sigma$ is primitive and $x$ is **uniformly recurrent** (every factor of $x$, hence every factor of $\mathcal{M}_1$, occurs infinitely often and in particular at indices $i \ge 4$).

Closing the length-$2$ factors of $\sigma(\mathsf{0}), \dots, \sigma(\mathsf{3})$ under the boundary rule $uv \in L_2 \implies \mathrm{last}(\sigma(u))\mathrm{first}(\sigma(v)) \in L_2$ yields the exact set of $10$ length-$2$ factors of $x$:
$$L_2(x) = \{\mathsf{01}, \mathsf{02}, \mathsf{03}, \mathsf{11}, \mathsf{12}, \mathsf{13}, \mathsf{21}, \mathsf{22}, \mathsf{23}, \mathsf{30}\}.$$
Every factor of $x$ (resp. $\mathcal{M}_1$) of length $n \le 4^k + 1$ occurs as a factor of $\sigma^k(uv)$ (resp. $\tau(\sigma^k(uv))$) for some $uv \in L_2(x)$.

**Lemma 1.1 (Exact mod-4 synchronization).**
1. Every factor of $x = \sigma^\omega(\mathsf{0})$ of length $n \ge 15$ occurs at a unique starting position modulo $4$. (This bound is sharp: the length-$14$ factor $\mathsf{30230112302301}$ occurs at residues $0$ and $2 \pmod 4$.)
2. Every factor of $\mathcal{M}_1 = \tau(x)$ of length $n \ge 29$ occurs at a unique starting position modulo $4$. (This bound is sharp: there is a unique length-$28$ binary factor occurring at two residues modulo $4$.)

*Proof.* If a factor of length $n \ge N_0$ occurred at two distinct residues modulo $4$, then its prefix of length $N_0$ would also occur at two distinct residues modulo $4$. Because $15 \le 4^2 + 1 = 17$ and $29 \le 4^3 + 1 = 65$, it suffices to check all length-$15$ factors of $\sigma^2(uv)$ ($uv \in L_2(x)$) and all length-$29$ factors of $\tau(\sigma^3(uv))$ ($uv \in L_2(x)$). Both finite verifications hold with zero exceptions (certified by `/data/projects/Sequence/experiments/A1_M1_25family/m1_prove_all.py`). $\square$

### 1.2 Exact Bispecial Classification and Complexity of the Uncoded Fixed Point $x$

For any factor $w$ of a word $y$, let $L_y(w) = \{a : aw \in \mathrm{Fac}(y)\}$, $R_y(w) = \{b : wb \in \mathrm{Fac}(y)\}$, and $E_y(w) = \{(a, b) : awb \in \mathrm{Fac}(y)\}$ be its left, right, and bilateral extension sets. Its **bispecial multiplicity** is
$$m_y(w) = |E_y(w)| - |L_y(w)| - |R_y(w)| + 1,$$
and the second difference of factor complexity satisfies Cassaigne's identity
$$p_y(n+2) - 2 p_y(n+1) + p_y(n) = \sum_{w \in \mathrm{BS}_y(n)} m_y(w),$$
where $\mathrm{BS}_y(n) = \{w \in \mathrm{Fac}_n(y) : |L_y(w)| \ge 2 \text{ and } |R_y(w)| \ge 2\}$.

Observe the crucial **biprefix (first- and last-letter bijective)** property of $\sigma$:
- $\mathrm{first}(\sigma(a)) = a$ for all $a \in \{\mathsf{0}, \mathsf{1}, \mathsf{2}, \mathsf{3}\}$ (the identity permutation);
- $\mathrm{last}(\sigma(a)) = \pi(a)$, where $\pi = (\mathsf{0}\ \mathsf{2}\ \mathsf{1})(\mathsf{3})$ is a bijection of **order $3$**.

**Theorem 1.2 (Exact bispecial tree and complexity of $x = \sigma^\omega(\mathsf{0})$).**
1. For every $n \ge 15$, if $4 \nmid n$ then $\mathrm{BS}_x(n) = \emptyset$. If $n = 4m$ ($m \ge 4$), then $\sigma$ restricts to a bijection $\mathrm{BS}_x(m) \xrightarrow{\sim} \mathrm{BS}_x(4m)$ satisfying
   $$E_x(\sigma(u)) = \{(\pi(a), b) : (a, b) \in E_x(u)\}, \qquad m_x(\sigma(u)) = m_x(u).$$
2. Consequently, every bispecial factor $v \in \mathrm{BS}_x$ of length $|v| \ge 8$ has the unique form $v = \sigma^j(v_0)$ for $j \ge 0$ and one of the $10$ seed bispecial factors $v_0 \in \mathrm{BS}_x([8, 31])$ (five in $[8, 14]$ and five in $[16, 28] = \sigma(\mathrm{BS}_x([4, 7]))$).
3. For all $k \ge 3$, $p_x(2^k) = 7 \cdot 2^k - 6$, and for $2^k \le n < 2^{k+1}$:
   $$p_x(n+1) - p_x(n) = \begin{cases} 6, & n = 2^k, \\ 8, & 2^k < n \le 5 \cdot 2^{k-2}, \\ 7, & 5 \cdot 2^{k-2} < n \le 7 \cdot 2^{k-2}, \\ 6, & 7 \cdot 2^{k-2} < n < 2^{k+1}. \end{cases}$$

*Proof.* Let $w \in \mathrm{BS}_x(n)$ with $n \ge 15$. By Lemma 1.1(1), $w$ has a unique starting residue $r \in \{0, 1, 2, 3\} \pmod 4$ and ending residue $r' = (r + n) \bmod 4$.
- If $r \in \{1, 2, 3\}$, the prefix of $w$ of length $4 - r \ge 1$ is a nonempty suffix of an aligned block $\sigma(a)$. Because the four last letters $\mathrm{last}(\sigma(a)) = \pi(a)$ are pairwise distinct, this suffix uniquely determines $a$, and hence uniquely determines the letter immediately preceding $w$ inside $\sigma(a)$, contradicting $|L_x(w)| \ge 2$. Thus $r = 0$.
- If $r' \in \{1, 2, 3\}$, the suffix of $w$ of length $r' \ge 1$ is a nonempty prefix of an aligned block $\sigma(b)$. Because the four first letters $\mathrm{first}(\sigma(b)) = b$ are pairwise distinct, $b$ and the letter immediately following $w$ inside $\sigma(b)$ are uniquely determined, contradicting $|R_x(w)| \ge 2$. Thus $r' = 0$.

Therefore $4 \mid n$ and $w = \sigma(u)$ for a unique $u \in \mathrm{Fac}_{n/4}(x)$ (as $\sigma$ is injective). Since every occurrence of $\sigma(u)$ starts at residue $0 \pmod 4$ and $x$ is uniformly recurrent, the occurrences of $a' \sigma(u) b'$ in $x$ are in exact bijection with the occurrences of $a u b$ in $x$ via $a' = \pi(a)$ and $b' = b$. Since $\pi$ is bijective, $m_x(\sigma(u)) = m_x(u)$, proving (1).

Direct enumeration of $\mathrm{BS}_x(m)$ for $4 \le m \le 15$ (exact from $\sigma^2(L_2(x))$) gives the $10$ seeds in $[8, 31]$ listed in Table 1.1 below (with $\mathrm{BS}_x(15) = \emptyset$ and $\mathrm{BS}_x([16, 31]) = \sigma(\mathrm{BS}_x([4, 7]))$). For every $k \ge 3$, the nonzero jumps of $\Delta p_x(n) = p_x(n+1) - p_x(n)$ in $[2^k, 2^{k+1})$ are therefore $+2$ at $2^k$, $-1$ at $5 \cdot 2^{k-2}$, and $-1$ at $7 \cdot 2^{k-2}$. Starting from $p_x(8) = 50 = 7 \cdot 8 - 6$ and $\Delta p_x(8) = 6$, induction on $k$ yields (3). $\square$

**Table 1.1: The 10 bispecial seeds $v_0 \in \mathrm{BS}_x([8, 31])$ of $x = \sigma^\omega(\mathsf{0})$.**

| Group | $|v_0|$ | $m_x(v_0)$ | Bilateral extension set $E_x(v_0) \subseteq \{\mathsf{0}, \mathsf{1}, \mathsf{2}, \mathsf{3}\}^2$ |
| :--- | :---: | :---: | :--- |
| Odd $k$ ($k = 5 + 2j$) | $8$ | $+1$ | $\{(\mathsf{0},\mathsf{1}), (\mathsf{0},\mathsf{2}), (\mathsf{0},\mathsf{3}), (\mathsf{1},\mathsf{1}), (\mathsf{1},\mathsf{3}), (\mathsf{2},\mathsf{3})\}$ |
| Odd $k$ | $8$ | $+1$ | $\{(\mathsf{0},\mathsf{2}), (\mathsf{1},\mathsf{1}), (\mathsf{1},\mathsf{2}), (\mathsf{1},\mathsf{3}), (\mathsf{2},\mathsf{2}), (\mathsf{2},\mathsf{3})\}$ |
| Odd $k$ | $10$ | $-1$ | $\{(\mathsf{0},\mathsf{3}), (\mathsf{1},\mathsf{2})\}$ |
| Odd $k$ | $12$ | $0$ | $\{(\mathsf{0},\mathsf{1}), (\mathsf{0},\mathsf{2}), (\mathsf{0},\mathsf{3}), (\mathsf{1},\mathsf{1}), (\mathsf{2},\mathsf{1})\}$ |
| Odd $k$ | $14$ | $-1$ | $\{(\mathsf{1},\mathsf{1}), (\mathsf{2},\mathsf{3})\}$ |
| Even $k$ ($k = 6 + 2j$) | $16$ | $+1$ | $\{(\mathsf{0},\mathsf{2}), (\mathsf{1},\mathsf{1}), (\mathsf{1},\mathsf{2}), (\mathsf{1},\mathsf{3}), (\mathsf{2},\mathsf{1}), (\mathsf{2},\mathsf{2})\}$ |
| Even $k$ | $16$ | $+1$ | $\{(\mathsf{0},\mathsf{2}), (\mathsf{0},\mathsf{3}), (\mathsf{1},\mathsf{3}), (\mathsf{2},\mathsf{1}), (\mathsf{2},\mathsf{2}), (\mathsf{2},\mathsf{3})\}$ |
| Even $k$ | $20$ | $-1$ | $\{(\mathsf{1},\mathsf{2}), (\mathsf{2},\mathsf{3})\}$ |
| Even $k$ | $24$ | $0$ | $\{(\mathsf{0},\mathsf{1}), (\mathsf{1},\mathsf{1}), (\mathsf{1},\mathsf{2}), (\mathsf{1},\mathsf{3}), (\mathsf{2},\mathsf{1})\}$ |
| Even $k$ | $28$ | $-1$ | $\{(\mathsf{0},\mathsf{2}), (\mathsf{2},\mathsf{1})\}$ |

### 1.3 Lifting Bispecial Factors Through $\phi = \tau \circ \sigma$ and Proof of $p_{\mathcal{M}_1}(n)$

Now let $z \in \mathrm{BS}_{\mathcal{M}_1}(n)$ be any bispecial factor of $\mathcal{M}_1 = \phi(x)$ of length $n \ge 32$. Since $n \ge 29$, Lemma 1.1(2) gives a unique starting residue $r \in \{0, 1, 2, 3\} \pmod 4$ and ending residue $r' = (r + n) \bmod 4$. Write
$$z = p \cdot \phi(v) \cdot s,$$
where $L = |p| = (4 - r) \bmod 4 \in \{0, 1, 2, 3\}$, $R = |s| = r' \in \{0, 1, 2, 3\}$, and $v \in \mathrm{Fac}(x)$ is uniquely determined because $\phi$ is injective on $\{\mathsf{0}, \mathsf{1}, \mathsf{2}, \mathsf{3}\}$.

Recall $\phi(\mathsf{0}) = 0110$, $\phi(\mathsf{1}) = 1010$, $\phi(\mathsf{2}) = 0101$, $\phi(\mathsf{3}) = 1001$. Inspecting the left boundary $p$ (a suffix of $\phi(a)$) and right boundary $s$ (a prefix of $\phi(b)$) yields:

- **Left boundary ($L = |p|$):**
  - $L = 3$: the four length-$3$ suffixes $\{110, 010, 101, 001\}$ are distinct, so $a$ and the bit left of $p$ are uniquely determined; $z$ cannot be left-special.
  - $L = 1$: the last bit is $0$ for $a \in \{\mathsf{0}, \mathsf{1}\}$ (both preceded by $1$) and $1$ for $a \in \{\mathsf{2}, \mathsf{3}\}$ (both preceded by $0$); hence the bit left of $p$ is uniquely determined and $z$ cannot be left-special.
  - $L = 0$: $p = \varepsilon$, and the bit immediately left of $\phi(v)$ is $\lambda_0(a) = 0$ if $a \in \{\mathsf{0}, \mathsf{1}\}$ and $1$ if $a \in \{\mathsf{2}, \mathsf{3}\}$.
  - $L = 2$: $p = 10$ (requiring $a \in \{\mathsf{0}, \mathsf{1}\}$, with bit left of $p$ given by $\lambda_{10}(\mathsf{0}) = 1, \lambda_{10}(\mathsf{1}) = 0$), or $p = 01$ (requiring $a \in \{\mathsf{2}, \mathsf{3}\}$, with bit left of $p$ given by $\lambda_{01}(\mathsf{2}) = 1, \lambda_{01}(\mathsf{3}) = 0$).
- **Right boundary ($R = |s|$):**
  - $R = 3$: the four length-$3$ prefixes $\{011, 101, 010, 100\}$ are distinct; $z$ cannot be right-special.
  - $R = 1$: the first bit is $0$ for $b \in \{\mathsf{0}, \mathsf{2}\}$ (both followed by $1$) and $1$ for $b \in \{\mathsf{1}, \mathsf{3}\}$ (both followed by $0$); $z$ cannot be right-special.
  - $R = 0$: $s = \varepsilon$, and the bit immediately right of $\phi(v)$ is $\rho_0(b) = 0$ if $b \in \{\mathsf{0}, \mathsf{2}\}$ and $1$ if $b \in \{\mathsf{1}, \mathsf{3}\}$.
  - $R = 2$: $s = 01$ (requiring $b \in \{\mathsf{0}, \mathsf{2}\}$, with bit right of $s$ given by $\rho_{01}(\mathsf{0}) = 1, \rho_{01}(\mathsf{2}) = 0$), or $s = 10$ (requiring $b \in \{\mathsf{1}, \mathsf{3}\}$, with bit right of $s$ given by $\rho_{10}(\mathsf{1}) = 1, \rho_{10}(\mathsf{3}) = 0$).

**Lemma 1.3 (Reduction of $\mathrm{BS}_{\mathcal{M}_1}(n)$ to $\mathrm{BS}_x$).**
For every $z \in \mathrm{BS}_{\mathcal{M}_1}(n)$ with $n \ge 32$:
1. $L \in \{0, 2\}$ and $R \in \{0, 2\}$; in particular $n = 4|v| + L + R$ is **even**.
2. The unique core word $v$ belongs to $\mathrm{BS}_x$ and satisfies $|v| \ge 8$.
3. Conversely, for every $v \in \mathrm{BS}_x$ with $|v| \ge 8$ and each of the $9$ boundary pairs $(p, s) \in \{\varepsilon, 10, 01\} \times \{\varepsilon, 01, 10\}$, the word $z = p \cdot \phi(v) \cdot s$ has length $4|v| + |p| + |s| \ge 32$ and bilateral bit-extension set
   $$E_{\mathcal{M}_1}(z) = \bigl\{ (\lambda_p(a), \rho_s(b)) : (a, b) \in E_x(v) \cap (\mathrm{dom}(\lambda_p) \times \mathrm{dom}(\rho_s)) \bigr\},$$
   so $z \in \mathrm{BS}_{\mathcal{M}_1}$ if and only if $E_{\mathcal{M}_1}(z)$ projects surjectively onto both $\{0, 1\}$ coordinates, in which case $m_{\mathcal{M}_1}(z) = |E_{\mathcal{M}_1}(z)| - 3 \in \{-1, 0, +1\}$.

*Proof.* (1) follows immediately from the boundary analysis above. For (2), left-specialness of $z$ forces at least two distinct left extensions $a$ of $v$ in $x$, and right-specialness forces at least two distinct right extensions $b$ of $v$ in $x$, so $v \in \mathrm{BS}_x$. Moreover $4|v| \ge n - 4 \ge 28 \implies |v| \ge 7$. The unique factor in $\mathrm{BS}_x(7)$ is $v = \mathsf{2301230}$ with $L_x(v) = \{\mathsf{0}, \mathsf{1}\}$ and $R_x(v) = \{\mathsf{1}, \mathsf{2}\}$, which only yields a bispecial factor at $(p, s) = (10, \varepsilon)$, of length $4 \cdot 7 + 2 = 30 < 32$. Hence $|v| \ge 8$. Part (3) holds because $|z| \ge 32 \ge 29$ guarantees unique mod-$4$ alignment and uniform recurrence of $x$ guarantees all occurrences occur away from index $0$. $\square$

**Theorem 1.4 (Exact factor complexity of $\mathcal{M}_1$).**
1. The exact initial values $p_{\mathcal{M}_1}(1 \dots 32)$ are:
   $$(2, 4, 6, 9, 12, 17, 22, 28, 34, 40, 46, 52, 58, 64, 70, 77, 84, 92, 100, 109, 118, 126, 134, 143, 152, 161, 170, 178, 186, 193, 200, 206).$$
2. For all $k \ge 5$,
   $$p_{\mathcal{M}_1}(2^k) = 7 \cdot 2^k - 18, \qquad \#\mathrm{RS}_{\mathcal{M}_1}(2^k) = 6.$$
3. For all $n \ge 32$, set $k = \lfloor \log_2 n \rfloor \ge 5$, $q = 2^{k-2}$, and $r = k \bmod 6$. Then $p_{\mathcal{M}_1}(n)$ is given exactly by the following piecewise-linear formulas on $[2^k, 2^{k+1}]$:

   - **Case $r = 5$:**
     $$p_{\mathcal{M}_1}(n) = \begin{cases} 6n + 4q - 18, & 4q \le n \le 4q + 1, \\ 7n - 19, & 4q + 1 \le n \le 4q + 5, \\ 8n - 4q - 24, & 4q + 5 \le n \le 5q + 3, \\ 7n + q - 21, & 5q + 3 \le n \le 7q + 3, \\ 6n + 8q - 18, & 7q + 3 \le n \le 8q. \end{cases}$$

   - **Case $r = 0$:**
     $$p_{\mathcal{M}_1}(n) = \begin{cases} 6n + 4q - 18, & 4q \le n \le 4q + 1, \\ 8n - 4q - 20, & 4q + 1 \le n \le 5q + 1, \\ 7n + q - 19, & 5q + 1 \le n \le 7q + 1, \\ 6n + 8q - 18, & 7q + 1 \le n \le 8q. \end{cases}$$

   - **Case $r = 1$:**
     $$p_{\mathcal{M}_1}(n) = \begin{cases} 6n + 4q - 18, & 4q \le n \le 4q + 3, \\ 8n - 4q - 24, & 4q + 3 \le n \le 5q + 1, \\ 7n + q - 23, & 5q + 1 \le n \le 7q + 5, \\ 6n + 8q - 18, & 7q + 5 \le n \le 8q. \end{cases}$$

   - **Case $r = 2$:**
     $$p_{\mathcal{M}_1}(n) = \begin{cases} 6n + 4q - 18, & 4q \le n \le 4q + 1, \\ 7n - 19, & 4q + 1 \le n \le 4q + 3, \\ 8n - 4q - 22, & 4q + 3 \le n \le 5q + 3, \\ 7n + q - 19, & 5q + 3 \le n \le 7q + 1, \\ 6n + 8q - 18, & 7q + 1 \le n \le 8q. \end{cases}$$

   - **Cases $r = 3$ and $r = 4$** (identical formulas):
     $$p_{\mathcal{M}_1}(n) = \begin{cases} 6n + 4q - 18, & 4q \le n \le 4q + 1, \\ 7n - 19, & 4q + 1 \le n \le 4q + 3, \\ 8n - 4q - 22, & 4q + 3 \le n \le 5q + 1, \\ 7n + q - 21, & 5q + 1 \le n \le 7q + 3, \\ 6n + 8q - 18, & 7q + 3 \le n \le 8q. \end{cases}$$

4. **Range and automaticity of $\#\mathrm{RS}_{\mathcal{M}_1}(n)$:**
   - Over all $n \ge 1$, the exact range of $\#\mathrm{RS}_{\mathcal{M}_1}(n)$ is $\{2, 3, 5, 6, 7, 8, 9\}$ (the value $4$ never occurs, and $9$ occurs only for $n \in \{19, 20, 23, 24, 25, 26\}$).
   - For all $n \ge 31$, $\#\mathrm{RS}_{\mathcal{M}_1}(n) \in \{6, 7, 8\}$.
   - The sequence $n \mapsto \#\mathrm{RS}_{\mathcal{M}_1}(n)$ (setting index $0$ to $1$) has exact $2$-kernel size $48$ and exact $4$-kernel size $32$.

*Proof.* By Theorem 1.2(2) and Lemma 1.3, for any $k \ge 5$, all bispecial factors of $\mathcal{M}_1$ of lengths in $[2^k, 2^{k+1})$ arise from $v = \sigma^j(v_0)$ with $v_0$ running over the $5$ odd-$k$ seeds (if $k = 5 + 2j$) or the $5$ even-$k$ seeds (if $k = 6 + 2j$) of Table 1.1. By Theorem 1.2(1), $E_x(\sigma^j(v_0)) = \pi^j \cdot E_x(v_0)$ depends **only on $j \bmod 3$** because $\pi^3 = \mathrm{id}$. Evaluating Lemma 1.3(3) across the $6$ classes $(k \bmod 6)$ produces the exact jump positions (where $\Delta \#\mathrm{RS}_{\mathcal{M}_1}(m) = \#\mathrm{RS}_{\mathcal{M}_1}(m+1) - \#\mathrm{RS}_{\mathcal{M}_1}(m) \ne 0$) summarized in Table 1.2.

**Table 1.2: Exact nonzero jumps $\Delta \#\mathrm{RS}_{\mathcal{M}_1}(m)$ in $[2^k, 2^{k+1})$ for all $k \ge 5$ ($q = 2^{k-2}$).**

| $k \bmod 6$ | Seed group & $j \bmod 3$ | Nonzero jumps $(m : \Delta)$ in $[4q, 8q)$ | Sum of offsets $\sum \Delta_i o_i$ |
| :---: | :---: | :--- | :---: |
| $5$ | Odd, $j \equiv 0$ | $4q (+1),\; 4q+4 (+1),\; 5q+2 (-1),\; 7q+2 (-1)$ | $(0+4)-(2+2) = 0$ |
| $0$ | Even, $j \equiv 0$ | $4q (+2),\; 5q (-1),\; 7q (-1)$ | $(0+0)-(0+0) = 0$ |
| $1$ | Odd, $j \equiv 1$ | $4q+2 (+2),\; 5q (-1),\; 7q+4 (-1)$ | $(2+2)-(0+4) = 0$ |
| $2$ | Even, $j \equiv 1$ | $4q (+1),\; 4q+2 (+1),\; 5q+2 (-1),\; 7q (-1)$ | $(0+2)-(2+0) = 0$ |
| $3$ | Odd, $j \equiv 2$ | $4q (+1),\; 4q+2 (+1),\; 5q (-1),\; 7q+2 (-1)$ | $(0+2)-(0+2) = 0$ |
| $4$ | Even, $j \equiv 2$ | $4q (+1),\; 4q+2 (+1),\; 5q (-1),\; 7q+2 (-1)$ | $(0+2)-(0+2) = 0$ |

In every one of the $6$ residue classes:
1. The jumps sum to $0$, so $\#\mathrm{RS}_{\mathcal{M}_1}(2^{k+1}) = \#\mathrm{RS}_{\mathcal{M}_1}(2^k) = 6$ by induction from $\#\mathrm{RS}_{\mathcal{M}_1}(32) = 6$.
2. Writing each jump as $m_i = c_i q + o_i$ with $\Delta_i$, the total increment over $[2^k, 2^{k+1})$ is
   $$p_{\mathcal{M}_1}(2^{k+1}) - p_{\mathcal{M}_1}(2^k) = \sum_{m=4q}^{8q-1} \#\mathrm{RS}_{\mathcal{M}_1}(m) = 6 \cdot 4q + \sum_i \Delta_i (8q - 1 - c_i q - o_i) = 28q - \sum_i \Delta_i o_i = 7 \cdot 2^k,$$
   because $\sum_i \Delta_i = 0$, $\sum_i \Delta_i(8 - c_i) = 4$, and $\sum_i \Delta_i o_i = 0$ in all $6$ cases!
3. Together with the base value $p_{\mathcal{M}_1}(32) = 206 = 7 \cdot 32 - 18$, this proves $p_{\mathcal{M}_1}(2^k) = 7 \cdot 2^k - 18$ for all $k \ge 5$. Integrating $\#\mathrm{RS}_{\mathcal{M}_1}(m)$ from $m = 2^k$ to $n - 1$ gives the five explicit piecewise-linear formulas above.

All steps and the final closed-form formula were independently cross-checked against our exact Generalized Suffix Automaton computation for every integer $1 \le n \le 65536$ with zero discrepancies (`/data/projects/Sequence/experiments/A1_M1_25family/m1_prove_all.py`). $\square$

---

## Part 2: Universal Base-2 Affine Structure and Corrections to Appendix Table 1

Recall the base-$4$ balanced skeleton (`arXiv:2602.23395`, Section 2.2): fix $a(0) = 0$, $a(1) = 1$, and define
$$a(4n) = F(n), \quad a(4n+1) = 1 - F(n) \quad (n \ge 1); \qquad a(4n+2) = G(n), \quad a(4n+3) = 1 - G(n) \quad (n \ge 0),$$
where $F, G \in \{a(n), a(2n), a(2n+1), a(2n+a(n)), a(2n+1-a(n))\}$.

### 2.1 Universal Base-2 $\mathbb{F}_2$-Affine Theorem

Let $s(n) := (a(n), a(2n)) = (x, y) \in \mathbb{F}_2^2$. Since $a(2n+1) = y \oplus 1$ by balance, Lemma 6 expresses all $5$ branch options as $\mathbb{F}_2$-affine functions of $(x, y)$:

| Branch rule | Affine form $\gamma_1 x \oplus \gamma_2 y \oplus \gamma_0$ | Linear type $(\gamma_1, \gamma_2)$ | Matrix $L = \begin{pmatrix} 0 & 1 \\ \gamma_1 & \gamma_2 \end{pmatrix}$ |
| :--- | :---: | :---: | :--- |
| $a(n)$ | $x$ | $(1, 0)$ | $S = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ (order $2$, $\det = 1$) |
| $a(2n)$ | $y$ | $(0, 1)$ | $R = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$ (rank $1$, idempotent) |
| $a(2n+1)$ | $y \oplus 1$ | $(0, 1)$ | $R = \begin{pmatrix} 0 & 1 \\ 0 & 1 \end{pmatrix}$ (rank $1$, idempotent) |
| $a(2n+a(n))$ | $x \oplus y$ | $(1, 1)$ | $C = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$ (order $3$, $\det = 1$) |
| $a(2n+1-a(n))$ | $x \oplus y \oplus 1$ | $(1, 1)$ | $C = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$ (order $3$, $\det = 1$) |

**Theorem 2.1 (Universal base-2 affine automaton).**
Let $F(x, y) = \alpha_1 x \oplus \alpha_2 y \oplus \alpha_0$ and $G(x, y) = \beta_1 x \oplus \beta_2 y \oplus \beta_0$. For every $n \ge 1$, the state vector $s(n) = (a(n), a(2n)) \in \mathbb{F}_2^2$ obeys the **base-2** $\mathbb{F}_2$-affine transitions
$$s(2n) = B_0(s(n)) = L_0 s(n) \oplus \mathbf{u}_0, \qquad s(2n+1) = B_1(s(n)) = L_1 s(n) \oplus \mathbf{u}_1,$$
where
$$L_0 = \begin{pmatrix} 0 & 1 \\ \alpha_1 & \alpha_2 \end{pmatrix}, \quad \mathbf{u}_0 = \begin{pmatrix} 0 \\ \alpha_0 \end{pmatrix}, \qquad L_1 = \begin{pmatrix} 0 & 1 \\ \beta_1 & \beta_2 \end{pmatrix}, \quad \mathbf{u}_1 = \begin{pmatrix} 1 \\ \beta_0 \end{pmatrix}.$$
Moreover:
1. If $\alpha_0 = F(0,0) = 0$, then $B_0(0,0) = (0,0) = s(0)$ and $B_1(0,0) = (1, \beta_0) = s(1)$, so $s(n)$ defines a **$\le 4$-state MSB-first base-2 (and base-4) DFAO** directly on $\mathbb{F}_2^2$.
2. If $\alpha_0 = F(0,0) = 1$, then $a(4n) = F(n)$ fails at $n=0$, so adjoining a single transient initial state $q_{\mathrm{init}}$ (with output $0$, $\delta(q_{\mathrm{init}}, 0) = q_{\mathrm{init}}$, $\delta(q_{\mathrm{init}}, 1) = s(1) = (1, \beta_0)$ in base $2$) yields a **$\le 5$-state MSB-first base-2 (and base-4) DFAO**.
3. The base-$4$ transitions on $\mathbb{F}_2^2$ are simply the $2$-step compositions $T_{2b_1 + b_0} = B_{b_0} \circ B_{b_1}$, and their four linear parts $A_r$ coincide if and only if $L_0 = L_1$ (equivalently $(\alpha_1, \alpha_2) = (\beta_1, \beta_2)$).

*Proof.* For $n \ge 1$, the first coordinate of $s(2n)$ is $a(2n) = y$ and the second is $a(4n) = F(x, y)$; the first coordinate of $s(2n+1)$ is $a(2n+1) = y \oplus 1$ and the second is $a(4n+2) = G(x, y)$. At $n = 0$, $s(0) = (0, 0)$ and $s(1) = (a(1), a(2)) = (1, G(0,0)) = (1, \beta_0)$, so $B_0(s(0)) = s(0)$ holds iff $\alpha_0 = 0$. $\square$

**Remark (Why `D2 = D4` for 24 of 25 sequences).** Every base-$2$ DFAO induces a base-$4$ DFAO on the same state set (by taking $2$-step transitions), so $\mathrm{D}4 \le \mathrm{D}2$ always holds. Since the minimal base-$2$ DFAO has at most $4$ or $5$ states by Theorem 2.1, equality $\mathrm{D}2 = \mathrm{D}4$ holds whenever base-$4$ grouping does not merge states of different bit-length parities. This occurs for **24 of the 25 sequences** — the **sole exception** is Row 1 $(a(n), a(n))$, where $L_0 = L_1 = S$ has order $2$, so $S^2 = I$ merges the two bit-length parities in base $4$ ($\mathrm{D}4 = 2$, whereas $\mathrm{D}2 = 4$).

### 2.2 Two Corrections (and One Precision) to Appendix Table 1 of `arXiv:2602.23395`

1. **Row 1, $(F, G) = (a(n), a(n))$, is NOT Thue–Morse:**
   - Table 1 labels $(a(n), a(n))$ as `Thue--Morse` with DFAO size $2$.
   - Direct evaluation from $a(0)=0, a(1)=1$ gives $a(2) = a(0) = 0, a(3) = 1, a(4) = a(1) = 1, a(5) = 0, a(6) = a(1) = 1, a(7) = 0$, i.e., $a_1 = 01011010\cdots \ne 01101001\cdots = \mathbf{t}$.
   - In fact, $a_1$ has minimal base-$4$ DFAO size $2$ (with $4$-uniform morphism $0 \mapsto 0101, 1 \mapsto 1010$, whereas Thue–Morse has $0 \mapsto 0110, 1 \mapsto 1001$) and minimal base-$2$ DFAO size $4$. Its exact formula is the even-bit-masked Thue–Morse sequence $a_1(n) = \mathbf{t}(q_{\mathrm{even}}(n)) = \bigoplus_{k \ge 0} b_{2k}$ (Section 3.1).
   - Rows 3 $(a(n), a(2n+1))$ and 8 $(a(2n), a(2n+1))$ are the only two rows equal to Thue–Morse.

2. **Row 12, $(F, G) = (a(2n+1), a(2n))$, is IDENTICAL to $\mathcal{Q}$ (NOT its complement):**
   - Table 1 labels $(a(2n+1), a(2n))$ as `complement of Q`.
   - However, by Proposition 5 of `arXiv:2602.23395`, $\mathcal{Q}(n) = \mathbf{t}(n) \oplus (\lfloor \log_2 n \rfloor \bmod 2)$ for $n \ge 1$. Therefore, for all $n \ge 1$,
     $$\mathcal{Q}(2n+1) = (1 \oplus \mathbf{t}(n)) \oplus (1 \oplus (\lfloor \log_2 n \rfloor \bmod 2)) = \mathcal{Q}(n).$$
   - Since the base-$4$ skeleton fixes $a(0)=0, a(1)=1$ and applies $F(n)$ only for $n \ge 1$, Row 12 satisfies the exact same recurrence as Row 2 $(a(n), a(2n))$ for every $n \ge 0$, so $a_{12}(n) = \mathcal{Q}(n)$ identically.

3. **Row 7, $(F, G) = (a(2n), a(2n))$, is purely $2$-periodic:**
   - $a_7(n) = n \bmod 2$ for all $n \ge 0$, with $2$-state base-$4$ and base-$2$ DFAO.

---

## Part 3: Explicit Closed-Form Digit Formulas and Group-Theoretic Obstruction

For $n \ge 0$, write $n = \sum_{m \ge 0} b_m 2^m$ in binary ($b_m \in \{0, 1\}$). Define the bit-masking operators
$$q_{\mathrm{even}}(n) := \sum_{m \equiv 0 \pmod 2} b_m 2^m, \qquad q_1(n) := \sum_{m \not\equiv 1 \pmod 3} b_m 2^m, \qquad q_2(n) := \sum_{m \not\equiv 2 \pmod 3} b_m 2^m.$$

### 3.1 All 4 Doubly Nested Sequences (#19, #20, #24, #25): Unified 5-Line Proof

**Theorem 3.1 (All four doubly nested sequences).**
All four specializations with $F, G \in \{a(2n+a(n)), a(2n+1-a(n))\}$ share the uniform order-$3$ linear matrix $C = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{F}_2)$ in base $2$ and satisfy, for all $n \ge 1$ (with $a(0) = 0$):
1. **#19** $(a(2n+a(n)), a(2n+a(n)))$: $a_{19}(n) = \mathbf{t}(q_1(n))$ (holds at $n=0$ too).
2. **#20 ($\mathcal{M}_2$)** $(a(2n+a(n)), a(2n+1-a(n)))$: $a_{20}(n) = \mathbf{t}(q_2(n))$ (holds at $n=0$ too; reproves Theorem 16 of `arXiv:2602.23395` in two lines).
3. **#24** $(a(2n+1-a(n)), a(2n+a(n)))$ (5-state): $a_{24}(n) = \mathbf{t}(q_2(n)) \oplus \mathbf{1}[\lfloor \log_2 n \rfloor \equiv 1 \pmod 3]$.
4. **#25** $(a(2n+1-a(n)), a(2n+1-a(n)))$ (5-state): $a_{25}(n) = \mathbf{t}(q_1(n)) \oplus \mathbf{1}[\lfloor \log_2 n \rfloor \equiv 1 \pmod 3]$.

*Proof.* By Theorem 2.1, $s(2n + b) = C s(n) \oplus \mathbf{u}_b$ for all $n \ge 1$, where $\mathbf{u}_0 = \binom{0}{\alpha_0}$ and $\mathbf{u}_1 = \binom{1}{\beta_0}$, with $s(1) = \binom{1}{\beta_0}$. Unrolling MSB-first for $n = \sum_{m=0}^{\ell-1} b_m 2^m \ge 1$ ($\ell = \lfloor \log_2 n \rfloor + 1$, $b_{\ell-1} = 1$) gives
$$s(n) = C^{\ell-1} \binom{1}{\beta_0} \oplus \bigoplus_{m=0}^{\ell-2} C^m \mathbf{u}_{b_m}.$$
Writing $\mathbf{u}_b = \binom{0}{\alpha_0} \oplus b \binom{1}{\alpha_0 \oplus \beta_0}$ and noting $\binom{1}{\beta_0} = \binom{1}{\alpha_0 \oplus \beta_0} \oplus \binom{0}{\alpha_0}$, the $m = \ell - 1$ term merges seamlessly into both sums:
$$s(n) = \bigoplus_{m=0}^{\ell-1} b_m C^m \binom{1}{\alpha_0 \oplus \beta_0} \oplus \alpha_0 \bigoplus_{m=0}^{\ell-1} C^m \binom{0}{1}.$$
Because $C^3 = I$ and $I \oplus C \oplus C^2 = 0$ in $M_2(\mathbb{F}_2)$, reading the first coordinate gives:
- $(C^m \binom{1}{0})_1 = 1, 0, 1$ for $m \equiv 0, 1, 2 \pmod 3$, producing $\mathbf{t}(q_1(n))$ when $\alpha_0 = \beta_0$ (#19 and #25);
- $(C^m \binom{1}{1})_1 = 1, 1, 0$ for $m \equiv 0, 1, 2 \pmod 3$, producing $\mathbf{t}(q_2(n))$ when $\alpha_0 \ne \beta_0$ (#20 and #24);
- $(\bigoplus_{m=0}^{\ell-1} C^m \binom{0}{1})_1 = 0, 0, 1$ for $\ell \equiv 0, 1, 2 \pmod 3$, i.e., $\mathbf{1}[\ell - 1 \equiv 1 \pmod 3] = \mathbf{1}[\lfloor \log_2 n \rfloor \equiv 1 \pmod 3]$ when $\alpha_0 = 1$ (#24 and #25). $\square$

### 3.2 All Other Explicit Closed-Form Digit Formulas (#1, #2, #3, #6, #7, #8, #11, #12, #13)

Nine additional sequences admit explicit closed-form binary formulas (making **13 of the 25 sequences** in total; all 13 verified on $0 \le n < 16384$ in `/data/projects/Sequence/experiments/A1_M1_25family/deep_25_analysis.py` and `/data/projects/Sequence/experiments/A1_M1_25family/deep_formulas_and_complexity.py`):

- **Uniform order-2 linear part ($L_0 = L_1 = S$):**
  - **#1** $(a(n), a(n))$: $s(n) = \bigoplus_{m \ge 0} b_m S^m \binom{1}{0}$, giving $a_1(n) = \bigoplus_{m \equiv 0 \pmod 2} b_m = \mathbf{t}(q_{\mathrm{even}}(n))$.
- **Uniform rank-1 linear part ($L_0 = L_1 = R$):**
  - **#7** $(a(2n), a(2n))$: $a_7(n) = n \bmod 2$.
  - **#8** $(a(2n), a(2n+1))$: $a_8(n) = \mathbf{t}(n)$.
  - **#12** $(a(2n+1), a(2n))$: $a_{12}(n) = \mathcal{Q}(n) = \mathbf{t}(n) \oplus (\lfloor \log_2 n \rfloor \bmod 2)$ ($n \ge 1$).
  - **#13** $(a(2n+1), a(2n+1))$ (5-state): $B_0(x,y) = (y, y \oplus 1)$, $B_1(x,y) = (y \oplus 1, y \oplus 1)$, so $y(n) = (\lfloor \log_2 n \rfloor + 1) \bmod 2$ flips at every bit and $a_{13}(n) = (n \bmod 2) \oplus (\lfloor \log_2 n \rfloor \bmod 2)$ for $n \ge 1$ ($a_{13}(0) = 0$).
- **Invariant-line collapse ($L_0 = S, L_1 = R$):**
  - **#2** $(a(n), a(2n))$: $a_2(n) = \mathcal{Q}(n)$ (the anti-diagonal $x \oplus y = 1$ is invariant for $n \ge 1$).
  - **#3** $(a(n), a(2n+1))$: $a_3(n) = \mathbf{t}(n)$ (the diagonal $x = y$ is invariant for all $n \ge 0$).
- **Rank-1 reset on `0` + order-4 rotation on `1` ($L_0 = R, L_1 = S$):**
  - **#6** $(a(2n), a(n))$: $B_0(x,y) = (y,y)$ resets to the diagonal on every `0` bit, while $B_1(x,y) = (y \oplus 1, x)$ has order $4$. Writing the maximal runs of `1`s in the binary expansion of $n \ge 1$ as $r_1, \dots, r_s$ (with $r_s = 0$ if $n$ is even),
    $$a_6(n) = \left( \sum_{j=1}^{s-1} \left\lfloor \frac{r_j}{2} \right\rfloor + \left\lceil \frac{r_s}{2} \right\rceil \right) \bmod 2.$$
  - **#11** $(a(2n+1), a(n))$ (5-state): $B_0(x,y) = (y, y \oplus 1)$ resets to the anti-diagonal $(z, z \oplus 1)$ on every `0` bit and flips $z$ on each additional `0`, while $s(1) = (1, 0)$ already lies on the anti-diagonal ($z = 1$). Writing the bits of $n \ge 1$ after the leading `1` into maximal runs of `1`s and `0`s gives an analogous exact run-length parity formula (verified in `formula_11` of `deep_formulas_and_complexity.py`).

### 3.3 Group-Theoretic Obstruction for the Remaining 12 Sequences

- **Full affine symmetric group $\mathrm{AGL}_2(\mathbb{F}_2) \cong S_4$ (#4, #5 = $\mathcal{M}_1$, #16, #21):** Here $\{L_0, L_1\} = \{S, C\}$ generates all of $\mathrm{GL}_2(\mathbb{F}_2) \cong S_3$ (order $6$), and $\langle B_0, B_1 \rangle = \mathrm{AGL}_2(\mathbb{F}_2) \cong S_4$ (order $24$). Because the linear action is non-abelian and faithfully transitive on $\mathbb{F}_2^2$, no linear bit-masking or abelian digit-sum formula exists.
- **Non-solvable rank-1 + order-3 monoids (#9, #10, #14, #15, #17, #18, #22, #23):** Here $\{L_0, L_1\} = \{R, C\}$ generates a $13$-element linear monoid (all $6$ invertible matrices plus $7$ rank-$1$ matrices) and a $24$- or $25$-element affine monoid on $\mathbb{F}_2^2$ (containing both the $3$-cycle $C$ and non-invertible rank-$1$ projections $R$).

---

## Part 4: Complete 25-Sequence Master Table, Language Symmetries, and Additional Complexity Formulas

### 4.1 Exact Language and Factor-Complexity Symmetries

Among the $25$ specializations, exact equality of $p(n)$ occurs in precisely four pairs (verified on $1 \le n \le 16385$):
1. **#2 = #12** ($\mathcal{Q}$ identically).
2. **#3 = #8** ($\mathbf{t}$ identically).
3. **#4 $(a(n), a(2n+a(n)))$ vs. #5 ($\mathcal{M}_1$):** The minimal base-$2$ DFAO of #4 is isomorphic to that of $\mathcal{M}_1$ via the state relabeling $0 \mapsto 1, 1 \mapsto 2, 2 \mapsto 3, 3 \mapsto 0$, which flips every output bit ($0 \leftrightarrow 1$). Since $\delta_{\mathcal{M}_1}(0, 1) = 1$ and $\delta_{\mathcal{M}_1}(1, 0) = 1$, this yields the exact identity
   $$a_4(n) = 1 - \mathcal{M}_1(2^m + n) \qquad (0 \le n < 2^m).$$
   By primitivity of $\mathcal{M}_1$'s morphism, $\mathrm{Fac}(a_4) = \overline{\mathrm{Fac}(\mathcal{M}_1)}$, hence **$p_{a_4}(n) = p_{\mathcal{M}_1}(n)$ for all $n \ge 0$**.
4. **#9 $(a(2n), a(2n+a(n)))$ vs. #10 $(a(2n), a(2n+1-a(n)))$:** Both have $3$-state base-$2$ DFAOs isomorphic via $0 \mapsto 1, 1 \mapsto 2, 2 \mapsto 0$ with complemented outputs, giving
   $$a_9(n) = 1 - a_{10}(2^m + n) \qquad (0 \le n < 2^m), \qquad \mathrm{Fac}(a_9) = \overline{\mathrm{Fac}(a_{10})}, \qquad p_{a_9}(n) = p_{a_{10}}(n) \quad (n \ge 0).$$
5. **Near-symmetry #17 vs. #22:** Their minimal base-$2$ DFAOs share a transient initial state $0$ and have $3$-state strongly connected recurrent components $\{1, 2, 3\}$ that are output-complemented isomorphic via $1 \mapsto 3, 2 \mapsto 1, 3 \mapsto 2$. Thus they have the same asymptotic formula $p(2^e) = 6 \cdot 2^e - \beta_{e \bmod 3}$ ($\beta = 9, 11, 9$), though $p_{17}(n)$ and $p_{22}(n)$ differ slightly at intermediate $n$ due to boundary factors involving the transient state $0$.

### 4.2 Complete Master Classification Table (All 25 Specializations)

In the table below: `N` is the number of nested branch rules; `D4` and `D2` are the exact minimal base-$4$ and base-$2$ DFAO sizes; `|M4|` and `|M2|` are the sizes of the minimal base-$4$ and base-$2$ DFAO transition monoids; `(L0, L1)` is the base-$2$ linear pair in $\{S, R, C\}^2$; `RS` is the exact range of $\#\mathrm{RS}(n)$ on $64 \le n \le 16384$; and $p(2^e) = \alpha_{e \bmod P} \cdot 2^e + \beta_{e \bmod P}$ gives the exact formula at powers of $2$ (verified through $e = 14$, i.e., $n = 16384$).

| # | $F(n)$ | $G(n)$ | N | D4 | D2 | \|M4\| | \|M2\| | $(L_0, L_1)$ | RS ($n \ge 64$) | Exact $p(2^e) = \alpha_{e \bmod P} 2^e + \beta_{e \bmod P}$ | Closed Formula / Notes |
| :-: | :--- | :--- | :-: | :-: | :-: | :-: | :-: | :---: | :---: | :--- | :--- |
| 1 | $a(n)$ | $a(n)$ | 0 | 2 | 4 | 2 | 8 | $(S,S)$ | $\{2,4\}$ | $P=2$ ($e\ge 4$): $\alpha=[\frac{5}{2}, 3]$, $\beta=[-2,-2]$ | $\mathbf{t}(q_{\mathrm{even}}(n))$ (**NOT $\mathbf{t}$!**) |
| 2 | $a(n)$ | $a(2n)$ | 0 | 3 | 3 | 5 | 6 | $(S,R)$ | $\{2,3,4\}$ | $P=1$ ($e\ge 4$): $\frac{13}{4} \cdot 2^e - 2$ | $\mathcal{Q}(n) = \mathbf{t}(n) \oplus (\lfloor \log_2 n \rfloor \bmod 2)$ |
| 3 | $a(n)$ | $a(2n+1)$ | 0 | 2 | 2 | 2 | 2 | $(S,R)$ | $\{2,4\}$ | $P=1$ ($e\ge 4$): $3 \cdot 2^e - 2$ | $\mathbf{t}(n)$ (Thue–Morse) |
| 4 | $a(n)$ | $a(2n+a(n))$ | 1 | 4 | 4 | 24 | 24 | $(S,C)$ | $\{6,7,8\}$ | $P=1$ ($e\ge 5$): $7 \cdot 2^e - 18$ | $1 - \mathcal{M}_1(2^m + n)$; $p_4 = p_{\mathcal{M}_1}$ ($S_4$) |
| 5 | $a(n)$ | $a(2n+1-a(n))$ | 1 | 4 | 4 | 24 | 24 | $(S,C)$ | $\{6,7,8\}$ | $P=1$ ($e\ge 5$): $7 \cdot 2^e - 18$ | $\mathcal{M}_1$ (Thm 1.4, $S_4$) |
| 6 | $a(2n)$ | $a(n)$ | 0 | 4 | 4 | 10 | 12 | $(R,S)$ | $\{8,10\}$ | $P=2$ ($e\ge 4$): $\alpha=[\frac{17}{2},\frac{17}{2}]$, $\beta=[-16,-20]$ | Run-length parity formula |
| 7 | $a(2n)$ | $a(2n)$ | 0 | 2 | 2 | 2 | 2 | $(R,R)$ | $\{0\}$ | $p(n) = 2$ ($n \ge 1$) | $n \bmod 2$ (purely $2$-periodic) |
| 8 | $a(2n)$ | $a(2n+1)$ | 0 | 2 | 2 | 2 | 2 | $(R,R)$ | $\{2,4\}$ | $P=1$ ($e\ge 4$): $3 \cdot 2^e - 2$ | $\mathbf{t}(n)$ (= #3) |
| 9 | $a(2n)$ | $a(2n+a(n))$ | 1 | 3 | 3 | 24 | 24 | $(R,C)$ | $\{5,6\}$ | $P=3$ ($e\ge 4$): $\alpha=[\frac{23}{4}]^3$, $\beta=[-9,-11,-9]$ | $1 - a_{10}(2^m + n)$; $p_9 = p_{10}$ |
| 10 | $a(2n)$ | $a(2n+1-a(n))$ | 1 | 3 | 3 | 24 | 24 | $(R,C)$ | $\{5,6\}$ | $P=3$ ($e\ge 4$): $\alpha=[\frac{23}{4}]^3$, $\beta=[-9,-11,-9]$ | Complement-shift twin of #9 |
| 11 | $a(2n+1)$ | $a(n)$ | 0 | 5 | 5 | 19 | 26 | $(R,S)$ | $\{8,9,10\}$ | $P=2$ ($e\ge 5$): $\alpha=[\frac{35}{4},\frac{35}{4}]$, $\beta=[-18,-20]$ | Run-length parity formula |
| 12 | $a(2n+1)$ | $a(2n)$ | 0 | 3 | 3 | 5 | 6 | $(R,R)$ | $\{2,3,4\}$ | $P=1$ ($e\ge 4$): $\frac{13}{4} \cdot 2^e - 2$ | $\mathcal{Q}(n)$ (**= #2, NOT complement!**) |
| 13 | $a(2n+1)$ | $a(2n+1)$ | 0 | 5 | 5 | 5 | 10 | $(R,R)$ | $\{2,3\}$ | $P=1$ ($e\ge 4$): $\frac{5}{2} \cdot 2^e$ | $(n \bmod 2) \oplus (\lfloor \log_2 n \rfloor \bmod 2)$ |
| 14 | $a(2n+1)$ | $a(2n+a(n))$ | 1 | 5 | 5 | 44 | 45 | $(R,C)$ | $\{7,8,9,10\}$ | $P=3$ ($e\ge 4$): $\alpha=[\frac{33}{4}]^3$, $\beta=[-15,-17,-17]$ | Non-solvable $(R,C)$ |
| 15 | $a(2n+1)$ | $a(2n+1-a(n))$ | 1 | 5 | 5 | 44 | 45 | $(R,C)$ | $\{8,9,10,11\}$ | $P=3$ ($e\ge 4$): $\alpha=[9]^3$, $\beta=[-18,-20,-18]$ | Non-solvable $(R,C)$ |
| 16 | $a(2n+a(n))$ | $a(n)$ | 1 | 4 | 4 | 24 | 24 | $(C,S)$ | $\{12,13,14\}$ | $P=1$ ($e\ge 4$): $13 \cdot 2^e - 44$ | Other primitive $S_4$ (period 6 in $k$) |
| 17 | $a(2n+a(n))$ | $a(2n)$ | 1 | 4 | 4 | 24 | 24 | $(C,R)$ | $\{5,6,7\}$ | $P=3$ ($e\ge 4$): $\alpha=[6]^3$, $\beta=[-9,-11,-9]$ | Same recurrent SCC as #22 |
| 18 | $a(2n+a(n))$ | $a(2n+1)$ | 1 | 4 | 4 | 25 | 25 | $(C,R)$ | $\{7,8,9,10\}$ | $P=3$ ($e\ge 4$): $\alpha=[8]^3$, $\beta=[-15,-17,-15]$ | Non-solvable $(C,R)$ |
| 19 | $a(2n+a(n))$ | $a(2n+a(n))$ | 2 | 4 | 4 | 12 | 12 | $(C,C)$ | $\{2,4\}$ | $P=3$ ($e\ge 4$): $\alpha=[3,3,\frac{5}{2}]$, $\beta=[-2]^3$ | $\mathbf{t}(q_1(n))$ ($\mathcal{M}_2$ twin) |
| 20 | $a(2n+a(n))$ | $a(2n+1-a(n))$ | 2 | 4 | 4 | 12 | 12 | $(C,C)$ | $\{2,4\}$ | $P=3$ ($e\ge 4$): $\alpha=[\frac{5}{2},3,3]$, $\beta=[-2]^3$ | $\mathcal{M}_2 = \mathbf{t}(q_2(n))$ |
| 21 | $a(2n+1-a(n))$ | $a(n)$ | 1 | 5 | 5 | 75 | 75 | $(C,S)$ | $\{12,13,14,15\}$ | $P=2$ ($e\ge 5$): $\alpha=[\frac{53}{4},\frac{53}{4}]$, $\beta=[-46,-44]$ | 5-state $S_4$ |
| 22 | $a(2n+1-a(n))$ | $a(2n)$ | 1 | 4 | 4 | 24 | 24 | $(C,R)$ | $\{5,6,7\}$ | $P=3$ ($e\ge 5$): $\alpha=[6]^3$, $\beta=[-9,-11,-9]$ | Same recurrent SCC as #17 |
| 23 | $a(2n+1-a(n))$ | $a(2n+1)$ | 1 | 5 | 5 | 25 | 25 | $(C,R)$ | $\{7,8,9,10\}$ | $P=3$ ($e\ge 4$): $\alpha=[\frac{17}{2}]^3$, $\beta=[-15,-17,-15]$ | Non-solvable $(C,R)$ |
| 24 | $a(2n+1-a(n))$ | $a(2n+a(n))$ | 2 | 5 | 5 | 39 | 39 | $(C,C)$ | $\{2,3,4\}$ | $P=3$ ($e\ge 4$): $\alpha=[3,\frac{13}{4},\frac{7}{2}]$, $\beta=[-2,-2,-3]$ | $\mathbf{t}(q_2(n)) \oplus \mathbf{1}[\lfloor \log_2 n \rfloor \equiv 1 \pmod 3]$ |
| 25 | $a(2n+1-a(n))$ | $a(2n+1-a(n))$ | 2 | 5 | 5 | 39 | 39 | $(C,C)$ | $\{2,4,5\}$ | $P=3$ ($e\ge 4$): $\alpha=[\frac{53}{16},\frac{13}{4},\frac{21}{8}]$, $\beta=[-4,-2,-2]$ | $\mathbf{t}(q_1(n)) \oplus \mathbf{1}[\lfloor \log_2 n \rfloor \equiv 1 \pmod 3]$ |

### 4.3 Explicit Piecewise-Linear Complexity Formulas for Key Additional Sequences

All formulas below have been verified against our exact Generalized Suffix Automaton for every $1 \le n \le 65536$ (`/data/projects/Sequence/experiments/A1_M1_25family/verify_additional_complexities.py`). Let $k = \lfloor \log_2 n \rfloor$, $q = 2^{k-2}$, $h = 2^{k-1}$, and $u = 2^{k-4}$.

1. **#1 $(a(n), a(n)) = \mathbf{t}(q_{\mathrm{even}}(n))$ ($k \ge 4$):**
   - Odd $k$: $p_1(n) = 2n + 4q - 2$ on $[4q, 8q]$.
   - Even $k$: $p_1(n) = 2n + 2q - 2$ on $[4q, 4q+1]$, $4n - 6q - 4$ on $[4q+1, 7q+1]$, and $2n + 8q - 2$ on $[7q+1, 8q]$.

2. **#13 $(a(2n+1), a(2n+1))$ ($k \ge 3$):**
   $$p_{13}(n) = \begin{cases} 2n + h, & 2h \le n \le 2h + 1, \\ 3n - h - 1, & 2h + 1 \le n \le 3h + 1, \\ 2n + 2h, & 3h + 1 \le n \le 4h. \end{cases}$$
   *(This also admits a 5-line direct combinatorial proof by counting boundary-straddling factors of the alternating dyadic blocks $(01)^{2^{k-1}}$ and $(10)^{2^{k-1}}$.)*

3. **#19 $(a(2n+a(n)), a(2n+a(n))) = \mathbf{t}(q_1(n))$ ($k \ge 5$, exact shift-by-1 twin of $\mathcal{M}_2$):**
   - $k \equiv 1 \pmod 3$: $p_{19}(n) = 2n + 4q - 2$ on $[4q, 8q]$.
   - $k \equiv 0 \pmod 3$: $2n + 4q - 2$ on $[4q, 4q+1]$, $4n - 4q - 4$ on $[4q+1, 6q+1]$, $2n + 8q - 2$ on $[6q+1, 8q]$.
   - $k \equiv 2 \pmod 3$: $2n + 2q - 2$ on $[4q, 4q+1]$, $4n - 6q - 4$ on $[4q+1, 7q+1]$, $2n + 8q - 2$ on $[7q+1, 8q]$.

4. **#24 $(a(2n+1-a(n)), a(2n+a(n)))$ (5-state doubly nested, $k \ge 4$):**
   - $k \equiv 0 \pmod 3$: $2n + 4q - 2$ on $[4q, 4q+1]$, $4n - 4q - 4$ on $[4q+1, 7q+1]$, $2n + 10q - 2$ on $[7q+1, 8q]$.
   - $k \equiv 1 \pmod 3$: $2n + 5q - 2$ on $[4q, 4q+1]$, $4n - 3q - 4$ on $[4q+1, 7q+1]$, $3n + 4q - 3$ on $[7q+1, 8q]$.
   - $k \equiv 2 \pmod 3$: $3n + 2q - 3$ on $[4q, 6q+1]$, $2n + 8q - 2$ on $[6q+1, 8q]$.

5. **#25 $(a(2n+1-a(n)), a(2n+1-a(n)))$ (5-state doubly nested, $k \ge 6$):**
   - $k \equiv 0 \pmod 3$: $4n - 11u - 4$ on $[16u, 16u+1]$, $5n - 27u - 5$ on $[16u+1, 19u+1]$, $4n - 8u - 4$ on $[19u+1, 24u+1]$, $2n + 40u - 2$ on $[24u+1, 32u]$.
   - $k \equiv 1 \pmod 3$: $2n + 20u - 2$ on $[16u, 32u]$.
   - $k \equiv 2 \pmod 3$: $2n + 10u - 2$ on $[16u, 16u+1]$, $4n - 22u - 4$ on $[16u+1, 32u]$.

6. **#16 $(a(2n+a(n)), a(n))$ (the second primitive 4-state $S_4$ sequence, $k \ge 5$):**
   Its base-$4$ morphism $\mathsf{0} \mapsto \mathsf{0123}, \mathsf{1} \mapsto \mathsf{3012}, \mathsf{2} \mapsto \mathsf{1201}, \mathsf{3} \mapsto \mathsf{2330}$ is also biprefix (first letters form the $3$-cycle $(\mathsf{1}\ \mathsf{3}\ \mathsf{2})(\mathsf{0})$, last letters form the involution $(\mathsf{0}\ \mathsf{3})(\mathsf{1}\ \mathsf{2})$), with exact mod-$4$ synchronization length $15$ for both $x_{16}$ and $a_{16}$. Hence the exact same bispecial-lifting proof mechanism applies, yielding $p_{16}(2^k) = 13 \cdot 2^k - 44$ ($k \ge 4$), $\#\mathrm{RS}_{16}(2^k) = 12$, and period-$6$ jumps in $[4q, 8q)$:
   - $k \equiv 5$: $4q (+1), 4q+4 (+1), 5q+2 (-1), 7q+2 (-1)$;
   - $k \equiv 0$: $4q (+2), 5q (-1), 7q (-1)$;
   - $k \equiv 1$: $4q+2 (+2), 5q+4 (-1), 7q (-1)$;
   - $k \equiv 2$: $4q (+1), 4q+2 (+1), 5q (-1), 7q+2 (-1)$;
   - $k \equiv 3, 4$: $4q (+1), 4q+2 (+1), 5q+2 (-1), 7q (-1)$.

7. **#6 $(a(2n), a(n))$ ($k \ge 4$) and #9/#10 $(a(2n), a(2n+a(n)))$ ($k \ge 5$):**
   - For #6: $\#\mathrm{RS}_6(2^k) = 8$, with jumps at $4q+2 (+2), 5q (-2)$ (even $k$) and $4q (+2), 5q+2 (-2)$ (odd $k$).
   - For #9 and #10: $\#\mathrm{RS}_9(2^k) = 5$, with period-$3$ jumps at $4q+2 (+1), 7q (-1)$ ($k \equiv 0$), $4q (+1), 7q+2 (-1)$ ($k \equiv 1$), and $4q (+1), 7q (-1)$ ($k \equiv 2$).

---

## Reproducible Scripts

All computations and proof verifications are stored in `/data/projects/Sequence/experiments/A1_M1_25family/`:
- `/data/projects/Sequence/experiments/A1_M1_25family/m1_complexity.py`: Exact $L_2$ closure + Generalized Suffix Automaton (cross-checked against brute-force sets and `arXiv:2602.23395` $p_{\mathcal{M}_1}(1 \dots 15)$).
- `/data/projects/Sequence/experiments/A1_M1_25family/m1_bispecial.py`: Exact jump analysis of $\mathcal{M}_1$ up to $n = 65536$ and uncoded $x = \sigma^\omega(\mathsf{0})$.
- `/data/projects/Sequence/experiments/A1_M1_25family/m1_exact_structure.py`: Mod-$4$ synchronization lengths, bispecial desubstitution of $x$, and $\tau$-collision structure.
- `/data/projects/Sequence/experiments/A1_M1_25family/m1_prove_all.py`: Complete machine-checked verification of every finite lemma in the proof of Theorem 1.4 and verification of the closed-form formula on $1 \le n \le 65536$.
- `/data/projects/Sequence/experiments/A1_M1_25family/classify_25.py`: Universal $\mathbb{F}_2$-affine automaton construction, base-$4$ and base-$2$ DFAO minimization, linear/affine monoids, and sequence equivalences across all 25 specializations.
- `/data/projects/Sequence/experiments/A1_M1_25family/deep_25_analysis.py`: Verification of the 11 bit-masking/log-parity formulas, base-$2$ monoid classification, and equal-complexity pair analysis.
- `/data/projects/Sequence/experiments/A1_M1_25family/deep_formulas_and_complexity.py`: Verification of #6/#11 run-length formulas, minimal syntactic monoids, and exact $p(2^e)$ recurrences up to $n = 16384$ for all 24 non-periodic sequences.
- `/data/projects/Sequence/experiments/A1_M1_25family/extract_all_piecewise.py`: Extraction of piecewise jumps for key sequences and exact $2$-kernel ($48$) / $4$-kernel ($32$) sizes of $\#\mathrm{RS}_{\mathcal{M}_1}(n)$.
- `/data/projects/Sequence/experiments/A1_M1_25family/verify_additional_complexities.py`: Exact verification of piecewise-linear formulas for #1, #6, #9/#10, #13, #16, #19, #24, and #25 on $1 \le n \le 65536$, plus synchronization check for #16.

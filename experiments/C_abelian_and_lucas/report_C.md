# Paper C Verification Report: Abelian Complexity Dichotomies, Generalized Lucas Ruler Words, and Complete Base-4 Factor Complexity

All results below are 100% verified with zero mismatches by:
- [exp1_abelian_dichotomy.py](exp1_abelian_dichotomy.py)
- [exp2_generalized_lucas_rulers.py](exp2_generalized_lucas_rulers.py)
- [exp3_table2_complete_proofs.py](exp3_table2_complete_proofs.py)

---

## 1. Abelian Complexity Dichotomy (Theorem 1 & Theorem 2)

1. **Base-4 Binary-Balanced Family (Table 2 of Campbell–Cloitre)**:
   - All **24/24** non-periodic specializations satisfy $\rho^{\mathrm{ab}}_a(2m+1) = 2$ ($m \ge 0$) and $\rho^{\mathrm{ab}}_a(2m) = 3$ ($m \ge 1$).
   - Row 7 ($n \bmod 2$) has $\rho^{\mathrm{ab}}(2m+1) = 2$, $\rho^{\mathrm{ab}}(2m) = 1$.
2. **Depth-1 Base-3 Balanced Family ($a(3k)+a(3k+1)+a(3k+2)=2$)**:
   - Exhaustive enumeration yields **90** distinct valid sequences, all with bounded $3$-automatic $\rho^{\mathrm{ab}}_a(n) \in \{1, 2, 3\}$; whenever at least two zero-positions occur in $p(k)$, $\rho^{\mathrm{ab}}_a(3m) = 3$ for all $m \ge 1$.
3. **Universal AP-Balanced Family $\mathcal{M}_2^{(m)}$ ($m \ge 2$)**:
   - Exact carry-transducer difference sets $\Delta_m(q) = \{B(k+q) - B(k) \bmod m : k \ge 0\}$ match prefixes and prove $\rho^{\mathrm{ab}}_{\mathcal{M}_2^{(m)}}(n)$ is bounded and $m$-automatic for all $m \ge 2$.
   - For non-defective full-coverage moduli ($m \in \{2,3,4,5,6,7,9,10\}$ verified across $1 \le L \le 40$):
     - $1 \le r < m$: $\rho^{\mathrm{ab}}(r) = m + \frac{m(r-1)(m-1)}{2} - m \lfloor r/2 \rfloor \lfloor (r-1)/2 \rfloor$.
     - $q \ge 1, r = 0$: $\rho^{\mathrm{ab}}(qm) = 1 + m \lfloor m^2/4 \rfloor$ (`3, 7, 17, 31, 55, 85, 181, 251` for $m=2,3,4,5,6,7,9,10$).
     - $q \ge 1, 1 \le r < m$: $m(m^2 - 2m + 5)/4$ ($m$ odd), $m(m^2 - 2m + 4)/4$ ($m$ even, $r$ odd), $m(m^2 - 2m + 6)/4$ ($m$ even, $r$ even).
   - **Defective moduli**: at $m = 8$, every single-nonzero-digit offset $q = c \cdot 8^e$ ($e \ge 0$, $1 \le c \le 7$) gives the size-$6$ coset shift $\Delta_8(c \cdot 8^e) = \tau(c, e) + \{0,1,2,3,5,7\} \pmod 8$ with $\tau(c, e) := (c F_e - F_{e+2}) \bmod 8$, splitting $\rho^{\mathrm{ab}}_{\mathcal{M}_2^{(8)}}(8q)$ into three levels: `113` for $\tau \in \{3, 7\}$, `121` for $\tau \in \{0, 6\}$, and `129` for $\tau \in \{1, 2, 4, 5\}$ (verified across all $84$ pairs $(e, c)$ with $e < 12$, $1 \le c \le 7$, plus exact DFA scans including multi-digit defects such as $|\Delta_8(576)| = 7$). At $m = 11$, $\Delta_{11}(q) = \{0,1,2,4,7,9,10\}$ for small $q$, giving $\rho^{\mathrm{ab}}(11) = 265 < 331$; at $m = 12$, $\Delta_{12}(1) = (\mathbb{Z}/12\mathbb{Z}) \setminus \{5\}$ keeps $\rho^{\mathrm{ab}}(12) = 433$ full while dropping $\rho^{\mathrm{ab}}(14) = 366 < 378$.

---

## 2. Unbounded 2-Regular Abelian Complexity Beyond Balance (Theorem 3)

| Sequence | $\rho^{\mathrm{ab}}(1..12)$ | $\rho^{\mathrm{ab}}(2^e)$ ($e=0..9$) | Exact $2$-Rank | Exact Growth / JSR |
| :--- | :--- | :--- | :---: | :--- |
| $\bar{w}_3 = w_3 \bmod 2$ | `2, 2, 3, 2, 3, 3, 3, 2, 3, 3, 4, 3` | `2, 2, 2, 2, 2, 2, 2, 2, 2, 2` | **4** | $\max_{L \le 2^e} \rho^{\mathrm{ab}}(L) = \lfloor e/2 \rfloor + 2$, $\rho^* = 1$ (JSR verified) |
| $\bar{a}_2 = a_2 \bmod 2$ | `2, 3, 3, 4, 5, 5, 5, 6, 6, 7, 8, 8` | `2, 3, 4, 6, 9, 14, 22, 35, 56, 90` | **5** | $\rho^{\mathrm{ab}}(2^e) = F_{e+2} + 1$, $\rho^* = \varphi$ (JSR verified, $D=5$) |
| $\bar{b}_2 = b_2 \bmod 2$ | `2, 3, 3, 4, 4, 4, 5, 6, 6, 6, 6, 6` | `2, 3, 4, 6, 9, 14, 22, 35, 56, 90` | **5** | $\rho^{\mathrm{ab}}(2^e) = F_{e+2} + 1$, $\rho^* = \varphi$ (JSR verified, $D=5$) |
| `NB9` (non-balanced) | `2, 3, 4, 5, 6, 6, 7, 8, 8, 8, 9, 10` | `2, 3, 5, 8, 13, 21, 35, 55, 93, 149` | `> 31` | Binary-tree kernel profile `1, 3, 7, 15, 31` |

---

## 3. Generalized 4-Parameter Lucas AP-Balanced Family $\mathcal{M}_{P,Q,d}^{(m)}$ (Theorem 4)

Verified with **0 mismatches** across all 11 test cases (Fibonacci, Pell $(2,-1)$, Lucas $(3,2)$, and degenerate steps $g = \gcd(d,m) \in \{2,3\}$):
- Minimal base-$m$ DFAO has exactly $(m/g)^2$ states.
- Ruler period is $\pi_S = \pi_{P,Q}(m') \cdot (m / \gcd(C_{\mathrm{sum}}, m))$ (e.g. $\pi_S = 20$ for Fib $m=5$, $\pi_S = 12$ for Pell $m=5$, $\pi_S = 6$ for Pell $m=7$, $\pi_S = 21$ for Lucas$(3,2)$ $m=7$, $\pi_S = 8$ for Fib $m=6, d=2$).
- Two-slope factor complexity $\Delta p(n) \in \{m'(s_{\mathrm{img}}-1), m' s_{\mathrm{img}}\}$ holds identically.

---

## 4. Remaining Base-4 Table 2 Complexities (Theorems 5 & 6)

Verified on $1 \le n \le 65{,}536$ against the exact Generalized Suffix Automaton:
- **#24 and #25 (5-state doubly nested)**: Exact first-difference perturbation $\Delta a_{24}(n) \oplus \Delta \mathcal{M}_2(n) = \Delta a_{25}(n) \oplus \Delta a_{19}(n) = \mathbf{1}_{\{n = 2^k - 1,\; k \ge 1,\; 3 \nmid k\}}$.
  - #24: $p_{24}(2^{14})=57341$, $p_{24}(2^{15})=98302$, $p_{24}(2^{16})=212990$.
  - #25: $p_{25}(2^{14})=43006$, $p_{25}(2^{15})=108540$, $p_{25}(2^{16})=212990$.
- **#16 ($S_4$, 4 states)**: Mod-4 sync length $15$ (both $x_{16}$ and $a_{16}$); $p_{16}(2^k) = 13 \cdot 2^k - 44$ ($k \ge 4$), $|\mathrm{RS}_{16}(2^k)| = 12$, period-6 jumps verified on $k = 5 \dots 15$.
- **#21 ($S_4$, 5 states with transient `0 -> (0,1,2,3)`)**: Mod-4 sync length $15$ (both $x_{21}$ and $a_{21}$); $p_{21}(2^k) = \frac{53}{4} \cdot 2^k - 46$ ($k \ge 4$ even) and $\frac{53}{4} \cdot 2^k - 44$ ($k \ge 5$ odd), $|\mathrm{RS}_{21}(2^k)| = 12$, period-6 jumps verified on $k = 5 \dots 15$.

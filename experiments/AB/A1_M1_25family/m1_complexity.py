#!/usr/bin/env python3
"""
Exact factor complexity and right-special factor analysis for M_1 (A392736).
Uses exact length-2 factor closure of the 4-uniform morphism sigma and a
Generalized Suffix Automaton (cross-checked against brute-force sets).
"""

from collections import defaultdict

# M_1 morphism and coding from Corollary 11 of arXiv:2602.23395
SIGMA_M1 = {
    0: (0, 1, 1, 2),
    1: (1, 2, 3, 0),
    2: (2, 3, 0, 1),
    3: (3, 0, 2, 3),
}
TAU_M1 = {0: 0, 1: 1, 2: 0, 3: 1}


def exact_factors_of_length_2(sigma, init_letter=0):
    """Return exact (L1, L2) of the fixed point sigma^omega(init_letter)."""
    # Ensure sigma(init_letter)[0] == init_letter
    assert sigma[init_letter][0] == init_letter, "init_letter is not a fixed-point seed"
    L1 = {init_letter}
    changed = True
    while changed:
        changed = False
        for a in list(L1):
            for b in sigma[a]:
                if b not in L1:
                    L1.add(b)
                    changed = True

    L2 = set()
    for a in L1:
        w = sigma[a]
        for i in range(len(w) - 1):
            L2.add((w[i], w[i + 1]))

    changed = True
    while changed:
        changed = False
        for u, v in list(L2):
            pair = (sigma[u][-1], sigma[v][0])
            if pair not in L2:
                L2.add(pair)
                changed = True
    return sorted(L1), sorted(L2)


def apply_morphism_power(sigma, word, k):
    w = list(word)
    for _ in range(k):
        nw = []
        for a in w:
            nw.extend(sigma[a])
        w = nw
    return w


class GeneralizedSAM:
    """Standard online Generalized Suffix Automaton for multiple binary words."""

    def __init__(self):
        self.next = [{}]
        self.link = [-1]
        self.length = [0]

    def extend(self, last, c):
        # Standard generalized SAM handling when transition c already exists
        if c in self.next[last]:
            q = self.next[last][c]
            if self.length[q] == self.length[last] + 1:
                return q
            clone = len(self.next)
            self.next.append(self.next[q].copy())
            self.link.append(self.link[q])
            self.length.append(self.length[last] + 1)
            p = last
            while p != -1 and self.next[p].get(c) == q:
                self.next[p][c] = clone
                p = self.link[p]
            self.link[q] = clone
            return clone

        cur = len(self.next)
        self.next.append({})
        self.link.append(0)
        self.length.append(self.length[last] + 1)
        p = last
        while p != -1 and c not in self.next[p]:
            self.next[p][c] = cur
            p = self.link[p]
        if p == -1:
            self.link[cur] = 0
        else:
            q = self.next[p][c]
            if self.length[p] + 1 == self.length[q]:
                self.link[cur] = q
            else:
                clone = len(self.next)
                self.next.append(self.next[q].copy())
                self.link.append(self.link[q])
                self.length.append(self.length[p] + 1)
                while p != -1 and self.next[p].get(c) == q:
                    self.next[p][c] = clone
                    p = self.link[p]
                self.link[q] = clone
                self.link[cur] = clone
        return cur

    def add_word(self, word):
        last = 0
        for c in word:
            last = self.extend(last, c)

    def factor_counts(self, max_n):
        """Return list p where p[n] = number of distinct substrings of length n (0 <= n <= max_n)."""
        diff = [0] * (max_n + 3)
        for v in range(1, len(self.next)):
            lo = self.length[self.link[v]] + 1
            hi = self.length[v]
            if lo <= max_n:
                diff[lo] += 1
                if hi + 1 <= max_n + 1:
                    diff[hi + 1] -= 1
        p = [0] * (max_n + 1)
        p[0] = 1
        cur = 0
        for n in range(1, max_n + 1):
            cur += diff[n]
            p[n] = cur
        return p


def exact_complexity(sigma, tau, init_letter, k):
    """
    Compute 100% exact p(n) for 0 <= n <= q^k + 1 and #RS(n) for 1 <= n <= q^k.
    """
    q = len(sigma[init_letter])
    L1, L2 = exact_factors_of_length_2(sigma, init_letter)
    # Precompute tau(sigma^k(a)) for each a in L1
    blocks = {}
    for a in L1:
        w = apply_morphism_power(sigma, [a], k)
        blocks[a] = bytes(tau[x] for x in w)

    sam = GeneralizedSAM()
    for u, v in L2:
        sam.add_word(blocks[u] + blocks[v])

    max_n = q ** k + 1
    p = sam.factor_counts(max_n)
    rs = [p[n + 1] - p[n] for n in range(max_n)]  # rs[n] = #RS(n) for n >= 0
    return L1, L2, p, rs


def verify_bruteforce(sigma, tau, init_letter, k):
    q = len(sigma[init_letter])
    L1, L2 = exact_factors_of_length_2(sigma, init_letter)
    blocks = {a: bytes(tau[x] for x in apply_morphism_power(sigma, [a], k)) for a in L1}
    words = [blocks[u] + blocks[v] for u, v in L2]
    max_n = q ** k + 1
    p_bf = [1]
    for n in range(1, max_n + 1):
        s = set()
        for w in words:
            for i in range(len(w) - n + 1):
                s.add(w[i : i + n])
        p_bf.append(len(s))
    return p_bf


def main():
    # First cross-check SAM vs brute force for k=3 (up to n=65)
    L1, L2, p3, rs3 = exact_complexity(SIGMA_M1, TAU_M1, 0, k=3)
    p3_bf = verify_bruteforce(SIGMA_M1, TAU_M1, 0, k=3)
    assert p3 == p3_bf, "SAM mismatch with brute force!"
    print(f"L1(M1) = {L1}")
    print(f"L2(M1) ({len(L2)} pairs) = {L2}")
    print("p_M1(1..15) =", p3[1:16])
    paper_p = [2, 4, 6, 9, 12, 17, 22, 28, 34, 40, 46, 52, 58, 64, 70]
    assert p3[1:16] == paper_p, f"Mismatch with paper: {p3[1:16]} != {paper_p}"
    print("Cross-check with brute-force (n<=65) and paper (n<=15): PASSED!")

    # Now compute up to k=6 (n <= 4097)
    _, _, p6, rs6 = exact_complexity(SIGMA_M1, TAU_M1, 0, k=6)
    print(f"\nComputed exact p_M1(n) up to n = {len(p6)-1}, #RS(n) up to n = {len(rs6)-1}.")
    print("Range of #RS(n) for 1 <= n <= 4096:", sorted(set(rs6[1:4097])))
    print("Range of #RS(n) for 8 <= n <= 4096:", sorted(set(rs6[8:4097])))

    # Print run-length encoding of #RS(n) for 1 <= n <= 4096
    print("\nRun-length encoding of #RS_M1(n) for 1 <= n <= 4096:")
    start = 1
    for n in range(2, 4098):
        if n == 4097 or rs6[n] != rs6[start]:
            val = rs6[start]
            end = n - 1
            print(f"  n in [{start:4d}, {end:4d}] (len {end-start+1:4d}): #RS = {val}")
            start = n

    print("\nValues at powers of 2:")
    for e in range(1, 13):
        n = 2 ** e
        print(f"  n = 2^{e:2d} = {n:4d}: p(n) = {p6[n]:6d}, p(n)/n = {p6[n]/n:.6f}")


if __name__ == "__main__":
    main()

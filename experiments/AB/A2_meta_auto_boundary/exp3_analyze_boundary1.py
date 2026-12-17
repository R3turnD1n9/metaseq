#!/usr/bin/env python3
"""
Experiment 3: Deep analysis of Boundary 1 (same-level causal i_0 = t+1, q=2, t=0)
candidates:
  1. Exact substitution analysis of Class 1a (f0=0110, f1=0001).
  2. Factor complexity up to n=100 of top Boundary 1b & R7 candidates.
  3. Targeted search for a same-level (q=2, t=0, i_0=1) binary recurrence with
     PROVABLY non-automatic structure (irrational density, superlinear p(n),
     or Cobham gap violation).
"""

from collections import Counter
from fractions import Fraction
import math


def analyze_class1a_morphism():
    print("=" * 76)
    print("PART 1: Exact structure of Class1a: U(2n)=U(2n-1)^U(n), U(2n+1)=(1-U(2n))(1-U(n))")
    print("=" * 76)
    # Generate U up to N = 2^20 = 1048576
    N = 1 << 20
    U = [0] * N
    U[0], U[1] = 0, 1
    for n in range(1, N // 2):
        un = U[n]
        u2n = U[2 * n - 1] ^ un
        U[2 * n] = u2n
        U[2 * n + 1] = (1 - u2n) * (1 - un)
    for p in range(10, 21):
        M = 1 << p
        print(f"  N = 2^{p:2d}: density = {sum(U[:M]) / M:.8f}")

    # Check the exact block substitution on states (t, s) where t in {1,2} is
    # trailing zeros from previous block and s in {0,1,2,3} is current 0^s 1 block.
    # For a block X_s = 0^s 1 starting from x=0:
    #   s=0 ('1'):    emit '1',    trailing t'=1, internal=[]
    #   s=1 ('01'):   emit '01',   trailing t'=2, internal=[]
    #   s=2 ('001'):  emit '01101',trailing t'=1, internal=[0, 1]
    #   s=3 ('0001'): emit '011001',trailing t'=2, internal=[0, 2]
    # When preceded by t trailing zeros:
    #   s=0: first block is 0^t 1 = X_t, followed by [], leaves t'=1
    #   s=1: first block is 0^(t+1) 1 = X_{t+1}, followed by [], leaves t'=2
    #   s=2: first block is 0^(t+1) 1 = X_{t+1}, followed by X_0, X_1, leaves t'=1
    #   s=3: first block is 0^(t+1) 1 = X_{t+1}, followed by X_0, X_2, leaves t'=2
    # Wait: the state transitions on pairs (t, s) are a MORPHISM!
    # Wait: what is the output sequence of (t_i, s_i) pairs?
    # Let's check directly from U: split U[1:] into 0^s 1 blocks!
    ones = [i for i in range(N) if U[i] == 1]
    gaps = [ones[i + 1] - ones[i] - 1 for i in range(len(ones) - 1)]
    print("  Gap distribution (0^s between consecutive 1s):", Counter(gaps))
    # Build exact transition matrix of the morphism on (t, s) pairs!
    # Pair (t_in, s) emits a sequence of s-values, and we know the t_in of each
    # emitted s-value because each emitted s_j leaves t_out = 1 + (s_j % 2)?
    # NO! Wait: the t_out ONLY applies to the ORIGINAL pre-image block!
    # Let's verify: the image of (t_in, s) is a list of blocks (s_1, ..., s_k)
    # where t_out of the WHOLE image is 1 + (s % 2)!
    # Wait: that means the t_in for the NEXT pre-image block is 1 + (s % 2),
    # NOT determined by s_k!
    # Wait: let's check if (t, s) -> list of (t', s') IS a morphism!
    # Let's track the (t, s) sequence of U directly!
    # Actually, let's check: does U satisfy a 2-state transducer on a 1-letter...
    # Wait: each block X_s has length s+1, and its image has length 2*(s+1)!
    # Wait: let's check the EXACT word image of (t, s):
    # Define the 8 symbols: state (t, s) for t in {1,2}, s in {0,1,2,3}.
    # Wait: the t of the NEXT symbol in the IMAGE is 1 + (prev_image_s % 2)!
    # Wait: to know the t_in of the FIRST emitted symbol of the image of (t, s),
    # we need to know the LAST emitted symbol of the PREVIOUS pre-image block!
    # Let's compute the exact pairs (last_emitted_parity, s) or just track
    # the morphism on blocks!
    # Wait: even simpler! Look at U directly via the transducer:
    #   phi(x, u) -> (x', out_2bits)
    # If U = phi(U), i.e., U is the FIXED POINT of a 2-uniform LETTER-TO-BLOCK
    # TRANSDUCER!
    # Let's check the factor complexity p(n) of U up to n=100!
    s_str = "".join(str(x) for x in U[:65536])
    p_vals = []
    for n in [10, 20, 30, 40, 50, 60, 80, 100]:
        cnt = len({s_str[i : i + n] for i in range(len(s_str) - n + 1)})
        p_vals.append((n, cnt, round(cnt / n, 3)))
    print("  Factor complexity (n, p(n), p(n)/n) on prefix 65536:", p_vals)

    # Check exact frequencies of (t, s) in U!
    # And check the EXACT incidence matrix of blocks!
    # Wait: define block A_r = 0^r 1 (r in {0,1,2,3}) followed by its trailing zeros?
    # Better: look at the word W of gaps g_0, g_1, g_2, ... (where g_i in {0,1,2,3}).
    # When we apply Phi to 1 0^{g_0} 1 0^{g_1} 1 ...:
    # Start right AFTER a '1' (where x=0!):
    #   g=0 ('1'):    outputs '10'        (ends with 1 zero, x=0)
    #   g=1 ('01'):   outputs '0100'      (ends with 2 zeros, x=0)
    #   g=2 ('001'):  outputs '011010'    (ends with 1 zero, x=0)
    #   g=3 ('0001'): outputs '01100100'  (ends with 2 zeros, x=0)
    # Notice! The trailing zeros (1 or 2) are ALWAYS followed by the leading
    # zeros of the next output ('0' if next g >= 1, or '' if next g == 0)!
    # SO DEFINE THE ALPHABET OF 8 PAIRS (p, g) where p = prev_g % 2 in {0, 1}, g in {0, 1, 2, 3}!
    # For a pair (p, g), we know the EXACT number of zeros before the first '1'
    # of its image:
    #   t = 1 + p (1 if p=0, 2 if p=1)
    #   if g == 0: emits gap g1 = t,        internal = [],     ends with last gap g1 -> last parity = g1%2
    #   if g == 1: emits gap g1 = t + 1,    internal = [],     ends with last gap g1 -> last parity = g1%2
    #   if g == 2: emits gap g1 = t + 1,    internal = [0, 1], ends with last gap 1  -> last parity = 1
    #   if g == 3: emits gap g1 = t + 1,    internal = [0, 2], ends with last gap 2  -> last parity = 0
    # WAIT A SECOND! The NEXT pair's incoming p in the IMAGE is the parity of the
    # LAST emitted gap of the current block (NOT g%2)!
    # Wait: to know the incoming p for the FIRST emitted gap of the NEXT block
    # when iterating TWICE, we need the parity of the LAST emitted gap of the
    # PREVIOUS block!
    # Look at the emitted list of gaps for (p, g):
    #   (0, 0) -> [1]         (last gap=1, parity=1)
    #   (1, 0) -> [2]         (last gap=2, parity=0)
    #   (0, 1) -> [2]         (last gap=2, parity=0)
    #   (1, 1) -> [3]         (last gap=3, parity=1)
    #   (0, 2) -> [2, 0, 1]   (last gap=1, parity=1)
    #   (1, 2) -> [3, 0, 1]   (last gap=1, parity=1)
    #   (0, 3) -> [2, 0, 2]   (last gap=2, parity=0)
    #   (1, 3) -> [3, 0, 2]   (last gap=2, parity=0)
    # HOLD ON! Look at the gaps word G = g_0 g_1 g_2 ...:
    # It is a 2-state sequential transducer applied to G, EXCEPT the output
    # lengths are {1, 1, 3, 3} (NOT uniform!), AND notice:
    #   (p=0, g=0) has length 1 -> [1]
    #   (p=0, g=2) has length 3 -> [2, 0, 1]
    # Let's check the EXACT rational approximation of density!
    d = sum(U) / N
    f = Fraction(d).limit_denominator(1000)
    print(f"  Best rational approx (denom<=1000) to density {d:.10f}: {f} = {float(f):.10f} (err={abs(d - float(f)):.2e})")
    # Compute exact frequencies of gaps g in {0,1,2,3}
    c_g = Counter(gaps)
    tot = len(gaps)
    for g in range(4):
        fg = c_g[g] / tot
        fr = Fraction(fg).limit_denominator(1000)
        print(f"    gap {g}: freq={fg:.8f}, approx={fr} ({float(fr):.8f})")
    # Check exact frequencies of pairs (p, g)
    pairs = Counter((gaps[i] % 2, gaps[i + 1]) for i in range(len(gaps) - 1))
    # WAIT: Let's test if the density of 1s is ACTUALLY a quadratic irrational or rational!
    # Look at the map on (p, g) -> list of (p_new, g_new)!
    # Wait: in G, does the pair (last_parity_of_prev_image, next_g) close?!
    # YES! Because the parity of the last emitted gap of (p, g) is a DETERMINISTIC
    # function of (p, g)!!
    # Check! Let q_out(p, g) = last emitted gap mod 2!
    #   (0,0)->1, (1,0)->0, (0,1)->0, (1,1)->1, (0,2)->1, (1,2)->1, (0,3)->0, (1,3)->0!
    # WAIT: To emit the pairs (p_img, g_img) inside the image of (p, g), we only
    # need the incoming q_in = last emitted gap mod 2 of the PREVIOUS block!
    # So track triples (p, q, g) in {0,1} x {0,1} x {0,1,2,3} (16 states)!
    # For a triple (p, q, g):
    #   - p = prev g % 2 (determines t = 1+p, hence first emitted gap g1)
    #   - q = prev block's last emitted gap % 2 (determines incoming p' for g1!)
    #   - Wait: what about q' for the NEXT iteration?! That only matters if we
    #     iterate again; for the FIRST iteration on triples, we ALREADY get an
    #     exact morphism on (p, g) -> gaps, and on (p, g) -> next (p', g') ONLY
    #     if we track q! Let's check the 8x8 matrix on (p, g) vs 16x16!
    # Wait: the length of the image of (p, g) in U is 2*(g+1) (always doubles!),
    # while the number of 1s emitted by (p, g) is:
    #   g=0 -> 1 one, g=1 -> 1 one, g=2 -> 3 ones, g=3 -> 3 ones!
    # WAIT A SECOND!! STOP EVERYTHING!!
    # LOOK AT THE NUMBER OF 1s EMITTED BY (p, g)!!
    #   g=0 (1 one, length 1) -> 1 one, length 2
    #   g=1 (1 one, length 2) -> 1 one, length 4
    #   g=2 (1 one, length 3) -> 3 ones, length 6
    #   g=3 (1 one, length 4) -> 3 ones, length 8
    # Let's check the EXACT transition matrix of the 1-step map on (p, g) counts!
    # Wait: for ANY block (p, g), we know the EXACT multiset of (p', g') it emits
    # EXCEPT for the p' of its VERY FIRST emitted gap g1 (which is the parity of
    # the last emitted gap of the previous block)!
    # Let's check directly in U: track the exact 8x8 empirical matrix or 16-state morphism!
    # Even simpler: the output of (p, g) is a list of gaps [g1, ...].
    # We ALREADY know the incoming p' for g1 is q, and the outgoing q_next for
    # the next block is last_gap % 2!
    # WAIT: Is the map on (p, q, g) a TRUE MORPHISM?!
    # No, because q_next is the parity of the last emitted gap of THIS block,
    # whereas the next block in the IMAGE needs the parity of the last emitted
    # gap of the image of THIS block!
    # Wait: let's check the EXACT 4-letter morphism on the binary word using a
    # 2-state finite transducer directly!
    # Wait: U(0..N-1) is fixed by the 2-state transducer T:
    #   state 0: 0 -> (1, "01"), 1 -> (0, "10")
    #   state 1: 0 -> (0, "10"), 1 -> (0, "00")
    # THAT'S IT! U = T(U) starting from state 0 (or 1)!
    # Wait: CHECK if U = T(U) on ALL N = 2^20 bits!
    state = 1  # U[1]=1, so before n=1, x = U[2*1-1] = U[1] = 1!
    # Wait: at n=1, x = U[1] = 1, u = U[1] = 1 -> outputs U[2]=0, U[3]=0, state=0!
    ok = True
    st = U[1]
    for n in range(1, N // 2):
        u = U[n]
        if st == 0:
            if u == 0:
                b0, b1, st = 0, 1, 1
            else:
                b0, b1, st = 1, 0, 0
        else:
            if u == 0:
                b0, b1, st = 1, 0, 0
            else:
                b0, b1, st = 0, 0, 0
        if U[2 * n] != b0 or U[2 * n + 1] != b1:
            ok = False
            break
    print(f"  Verified U = T(U) for 2-state transducer T on all {N} bits: {ok}")
    # Check densities at consecutive powers of 2: does density oscillate or converge?
    # And check if density is rational by computing up to 2^22!
    N2 = 1 << 22
    U2 = bytearray(N2)
    U2[0], U2[1] = 0, 1
    st = 1
    ones_cnt = 1
    for n in range(1, N2 // 2):
        u = U2[n]
        if st == 0:
            if u == 0:
                U2[2 * n] = 0; U2[2 * n + 1] = 1; st = 1; ones_cnt += 1
            else:
                U2[2 * n] = 1; U2[2 * n + 1] = 0; st = 0; ones_cnt += 1
        else:
            if u == 0:
                U2[2 * n] = 1; U2[2 * n + 1] = 0; st = 0; ones_cnt += 1
            else:
                U2[2 * n] = 0; U2[2 * n + 1] = 0; st = 0
        if (2 * n + 2) in (1 << 20, 1 << 21, 1 << 22):
            M = 2 * n + 2
            print(f"  N = 2^{M.bit_length()-1}: ones={ones_cnt}, dens={ones_cnt / M:.10f}")


def analyze_superlinear_and_gaps():
    print("\n" + "=" * 76)
    print("PART 2: Checking factor complexity up to n=80 for Boundary 1b, R7, M1-M5")
    print("=" * 76)
    N = 131072
    # 1. R7: a(n) = (a(n-1) + a(n//2) + 1) % 3
    a_r7 = [0] * N
    a_r7[0], a_r7[1] = 0, 1
    for n in range(2, N):
        a_r7[n] = (a_r7[n - 1] + a_r7[n // 2] + 1) % 3

    # 2. Class1b: a(2n) = 1 - a(2n-1-a(n))^a(n), a(2n+1) = a(2n-a(n-1))
    a_1b = [0] * N
    a_1b[0], a_1b[1], a_1b[2], a_1b[3] = 0, 1, 1, 0
    for n in range(2, N // 2):
        a_1b[2 * n] = 1 - (a_1b[2 * n - 1 - a_1b[n]] ^ a_1b[n])
        a_1b[2 * n + 1] = a_1b[2 * n - a_1b[n - 1]]

    # 3. Class1b simple: a(2n) = 1 - a(2n-1-a(n)), a(2n+1) = a(2n-a(n))
    a_1bs = [0] * N
    a_1bs[0], a_1bs[1], a_1bs[2], a_1bs[3] = 0, 1, 1, 0
    for n in range(2, N // 2):
        a_1bs[2 * n] = 1 - a_1bs[2 * n - 1 - a_1bs[n]]
        a_1bs[2 * n + 1] = a_1bs[2 * n - a_1bs[n]]

    # 4. Binary partition mod 3: c(n) = (c(n-1) + c(n//2)) % 3, c(0)=1
    a_bp3 = [0] * N
    a_bp3[0] = 1
    for n in range(1, N):
        a_bp3[n] = (a_bp3[n - 1] + a_bp3[n // 2]) % 3

    for name, seq in [
        ("R7: a(n)=(a(n-1)+a(n//2)+1)%3", a_r7),
        ("BinaryPartition mod 3: c(n)=(c(n-1)+c(n//2))%3", a_bp3),
        ("Class1b-simple: a(2n)=1-a(2n-1-a(n)), a(2n+1)=a(2n-a(n))", a_1bs),
        ("Class1b-xor: a(2n)=1-a(2n-1-a(n))^a(n), a(2n+1)=a(2n-a(n-1))", a_1b),
    ]:
        s = "".join(str(x) for x in seq[:65536])
        vals = []
        for n in [5, 10, 20, 30, 40, 60, 80]:
            cnt = len({s[i : i + n] for i in range(len(s) - n + 1)})
            vals.append((n, cnt, round(cnt / n, 2)))
        print(f"  {name}:")
        print(f"    (n, p(n), p(n)/n) on 65536: {vals}")


if __name__ == "__main__":
    analyze_class1a_morphism()
    analyze_superlinear_and_gaps()

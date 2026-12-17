#!/usr/bin/env python3
"""
Experiment 6b:
1) Verify the exact 3-block subgroup criterion on all 108 same-level S_3 systems!
2) Check factor complexity p(n) of Bin-same-level-2 (sig0=(2,1,0), sig1=(1,0,2), p0=0)
   for n = 1..80 on L = 300,000 to measure its exact growth law (linear vs quadratic vs exponential!).
3) Check sig0=(1,2,0), sig1=(2,1,0) up to depth e=9 and verify if it is genuinely 3-automatic!
"""

from itertools import permutations
from exp6_same_level_S3 import S3, gen_seq, fast_periodic, kernel_growth
from exp5_deep_checks import verify_dfao_direct


def compose(f, g):
    # (f o g)(x) = f[g[x]]
    return tuple(f[g[x]] for x in range(3))


def subgroup(gens):
    id_p = (0, 1, 2)
    G = {id_p} | set(gens)
    q = list(G)
    while q:
        a = q.pop(0)
        for b in list(G):
            c = compose(a, b)
            if c not in G:
                G.add(c)
                q.append(c)
    return G


def is_abelian(G):
    for a in G:
        for b in G:
            if compose(a, b) != compose(b, a):
                return False
    return True


print("=== 1) Checking 3-block subgroup <B0, B1, B2> vs 3-automaticity on all 108 systems ===")
summary = {}
for sig0 in S3:
    for sig1 in S3:
        B0 = compose(sig1, compose(sig1, sig0))
        B1 = compose(sig1, compose(sig0, sig1))
        B2 = compose(sig0, compose(sig1, sig1))
        G_full = subgroup([sig0, sig1])
        G_blk = subgroup([B0, B1, B2])
        b_eq = (B0 == B1 == B2)
        for init_p in range(3):
            a, _ = gen_seq(sig0, sig1, init_p, N=25000)
            per = fast_periodic(a)
            if per is not None:
                cls = "periodic"
            else:
                kg = kernel_growth(a, k=3, max_e=7, tlen=30)
                if kg[-1] == kg[-2]:
                    cls = "3-auto"
                else:
                    cls = "exploding"
            key = (len(G_full), len(G_blk), b_eq, is_abelian(G_blk))
            summary.setdefault(key, []).append((cls, sig0, sig1, init_p))

for key, items in sorted(summary.items()):
    from collections import Counter
    cnt = Counter(x[0] for x in items)
    print(f"  |G_full|={key[0]}, |G_blk|={key[1]}, B0=B1=B2:{str(key[2]):5s}, G_blk_abelian:{str(key[3]):5s} -> {dict(cnt)}")

print("\n=== 2) Verify sig0=(1,2,0), sig1=(2,1,0), p0=0 (|G_full|=6, |G_blk|=3 abelian!) ===")
a_ab, _ = gen_seq((1, 2, 0), (2, 1, 0), 0, N=60000)
print(f"  3-kernel growth e=0..8: {kernel_growth(a_ab, k=3, max_e=8, tlen=35)}")
res = verify_dfao_direct(a_ab, k=3, max_states=150)
print(f"  verify_dfao_direct: {'min-DFAO=' + str(res[0]) if res else 'not closed within 150 states'}")

print("\n=== 3) Factor complexity of Bin-same-level-2 up to n=80 on L=300,000 ===")
a_exp, _ = gen_seq((2, 1, 0), (1, 0, 2), 0, N=100000)
s = "".join(map(str, a_exp))
for n in [1, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 20, 24, 30, 36, 40, 48, 54, 60, 72, 80]:
    pn = len({s[i : i + n] for i in range(len(s) - n + 1)})
    print(f"  n={n:2d}: p(n)={pn:6d} | p(n)/n={pn/n:6.2f} | p(n)/n^2={pn/(n*n):.4f}")

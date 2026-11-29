# Sanity check of the smooth/rough decomposition for the truncated problem (Erdos 302 blueprint, Part B)
import sys
from math import gcd
from functools import lru_cache
from itertools import combinations

def triples(N, K=None):
    T = []
    v = 2
    while v * (v + 1) <= N:
        if K is not None and v >= K:
            break
        for u in range(1, v):
            if gcd(u, v) != 1:
                continue
            d = 1
            while d * v * (u + v) <= N:
                T.append((d*u*v, d*u*(u+v), d*v*(u+v)))
                d += 1
        v += 1
    return T

def brute_triples(N):
    T = []
    for a in range(1, N+1):
        for b in range(a+1, N+1):
            for c in range(b+1, N+1):
                if b*c == a*(b+c):
                    T.append((a,b,c))
    return T

# 1. parametrization
for N in (30, 60, 120):
    assert sorted(triples(N)) == sorted(brute_triples(N)), N
print("parametrization OK")

def min_hitting(tris):
    """minimum number of vertices to delete so that no triple remains (exact, branch on first triple)"""
    tris = [frozenset(t) for t in tris]
    best = [len(tris)]
    def rec(ts, used):
        if used >= best[0]:
            return
        if not ts:
            best[0] = used
            return
        # lower bound: greedy disjoint packing
        seen=set(); lb=0
        for t in ts:
            if not (t & seen):
                seen |= t; lb += 1
        if used + lb >= best[0]:
            return
        t = min(ts, key=len)
        for x in t:
            rec([s for s in ts if x not in s], used+1)
    rec(tris, 0)
    return best[0]

def mf(V, tris):
    V = set(V)
    ts = [t for t in tris if set(t) <= V]
    return len(V) - min_hitting(ts)

def primes_below(k):
    return [p for p in range(2, k) if all(p % q for q in range(2, int(p**0.5)+1))]

def is_smooth(n, P):
    for p in P:
        while n % p == 0:
            n //= p
    return n == 1

K = 4
P = primes_below(2*K)
ok = True
for N in range(1, 121):
    T = triples(N, K)
    g = mf(range(1, N+1), T)
    tot = 0
    for r in range(1, N+1):
        if all(r % p for p in P):
            m = N // r
            S = [s for s in range(1, m+1) if is_smooth(s, P)]
            tot += mf(S, triples(m, K))
    if g != tot:
        ok = False
        print("MISMATCH", N, g, tot)
print("decomposition g_K(N) = sum_r h_K(N//r):", "OK" if ok else "FAIL", "(K=4, N<=120)")
# values
for N in (30, 60, 120):
    print(N, "f(N) =", mf(range(1,N+1), triples(N)), " g_4(N) =", mf(range(1,N+1), triples(N,4)))

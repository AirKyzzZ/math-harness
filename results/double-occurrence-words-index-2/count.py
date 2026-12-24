import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb

F, T = False, True
B1, B2, B3, A = 0, 1, 2, 3


def templates():
    for u, t in product((F, T), repeat=2):
        b = [(B1, F), (B2, F), (B3, F)]
        c = [(B3, T), (B2, T), (B1, T)] if u else b
        a, a2 = [(A, F)], [(A, t)]
        yield b[:1] + a + b[1:2] + a2 + b[2:] + c
        if u:
            yield b[:1] + a + b[1:] + c[:1] + a2 + c[1:]
            yield b[:2] + a + b[2:] + c[:2] + a2 + c[2:]
        else:
            yield b[:1] + a + b[1:] + c[:2] + a2 + c[2:]
            yield b[:2] + a + b[2:] + c[:1] + a2 + c[1:]
        yield b + c[:1] + a + c[1:2] + a2 + c[2:]


def merge(i, j, K, m):
    out, p, seen = [], 0, False
    while p < len(K):
        x, r = K[p]
        if x != i and x != j:
            out.append((x, r))
            p += 1
            continue
        if p + 1 == len(K):
            return None
        y, s = K[p + 1]
        if (x, y) == (i, j) and not r and not s:
            out.append((i, F))
        elif seen and (x, y) == (j, i) and (r or m[j] == 1) and (s or m[i] == 1):
            out.append((i, T))
        else:
            return None
        p, seen = p + 2, True
    return out


def norm(K, m):
    m = list(m)
    K = [(x, r and m[x] == 2) for x, r in K if m[x]]
    again = True
    while again:
        again = False
        for i, j in product(range(len(m)), repeat=2):
            if i != j and m[i] and m[j]:
                K2 = merge(i, j, K, m)
                if K2 is not None:
                    K, again = K2, True
                    m[i], m[j] = 2, 0
                    break
    order = []
    for x, _ in K:
        if x not in order:
            order.append(x)
    return tuple((order.index(x), r) for x, r in K), tuple(m[x] for x in order)


def expand(K, s):
    w = []
    for x, r in K:
        block = [(x, y) for y in range(s[x])]
        w += block[::-1] if r else block
    return w


def canon(w):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in w)


def reductions(w):
    size = len(w) // 2
    for p in range(len(w)):
        for q in range(p + 1, len(w)):
            if w[p] != w[q]:
                continue
            for d in (1, -1):
                L = 1
                while True:
                    lo, hi = (q, q + L) if d == 1 else (q - L + 1, q + 1)
                    if p + L > lo or hi > len(w):
                        break
                    if any(w[p + x] != w[q + d * x] for x in range(L)):
                        break
                    yield canon(w[:p] + w[p + L:lo] + w[hi:])
                    L += 1


@lru_cache(None)
def index_at_most(w, t):
    if not w:
        return True
    return t > 0 and any(index_at_most(v, t - 1) for v in reductions(w))


def words(n):
    def go(w, used, opened):
        if len(w) == 2 * n:
            yield tuple(w)
            return
        for x in list(opened):
            yield from go(w + [x], used, opened - {x})
        if used < n:
            yield from go(w + [used], used + 1, opened | {used})
    yield from go([], 0, frozenset())


def sizes(m, n):
    if not m:
        if n == 0:
            yield ()
        return
    for a in ([1] if m[0] == 1 else range(2, n + 1)):
        if a <= n:
            for s in sizes(m[1:], n - a):
                yield (a,) + s


def formula(n):
    return (7 * n**3 - 18 * n**2 - 7 * n + 30) // 3


def main():
    brute = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    S = {norm(K, m) for K in templates() for m in product(range(3), repeat=4) if any(m)}
    L1 = {x for x in S if len(x[1]) == 1}
    L2 = sorted(S - L1)
    table = Counter((len(m), m.count(2)) for _, m in L2)
    print("skeletons with one block:", len(L1), " with 2 to 4 blocks:", len(L2))
    print("(blocks k, long blocks j): number of skeletons")
    for kj in sorted(table):
        print("  ", kj, table[kj])

    def closed(n):
        return sum(c * (comb(n - k - 1, j - 1) if j else n == k)
                   for (k, j), c in table.items() if n >= k and (j == 0 or n > k))

    for n in range(3, 13):
        print(n, closed(n), formula(n))
        assert closed(n) == formula(n)

    N = [5, 6, 7, 8]
    coeffs = [Fraction(0)] * 4
    for a in N:
        p, q = [Fraction(1)], 1
        for b in N:
            if b != a:
                p = [(p[i - 1] if i else 0) - b * (p[i] if i < len(p) else 0) for i in range(len(p) + 1)]
                q *= a - b
        coeffs = [x + closed(a) * y / q for x, y in zip(coeffs, p)]
    print("cubic through n = 5, 6, 7, 8 (constant term first):", *coeffs)
    assert coeffs == [10, Fraction(-7, 3), -6, Fraction(7, 3)]

    for n in range(3, brute + 1):
        direct = {w for w in words(n) if index_at_most(w, 2) and not index_at_most(w, 1)}
        built = [canon(expand(K, s)) for K, m in L2 for s in sizes(m, n)]
        assert len(built) == len(set(built)) and set(built) == direct
        print("exhaustive check from the definition, n =", n, ":", len(direct))


main()

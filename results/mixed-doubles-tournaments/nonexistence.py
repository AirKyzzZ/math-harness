import sys
from itertools import combinations
sys.setrecursionlimit(10000)
def solve(n, k):
    part, opp = [[0]*n for _ in range(n)], [[0]*n for _ in range(n)]
    for i in range(k): part[i][i] = opp[i][i] = 1
    mm, ww = [[0]*n for _ in range(n)], [[0]*n for _ in range(n)]
    dm, dw = [0]*n, [0]*n; nodes = 0
    def can(M, D, a, b): return M[a][b] == 0 or (M[a][b] == 1 and a >= k and b >= k and not D[a] and not D[b])
    def add(M, D, a, b, s):
        if s > 0:
            if M[a][b]: D[a] = D[b] = 1
            M[a][b] += 1; M[b][a] += 1
        else:
            M[a][b] -= 1; M[b][a] -= 1
            if M[a][b]: D[a] = D[b] = 0
    def opts(a, b):
        return [(c, d) for c in range(n) if c != a and not opp[c][b] and can(mm, dm, a, c)
                for d in range(n) if d != b and not part[c][d] and not opp[a][d] and can(ww, dw, b, d)]
    def go():
        nonlocal nodes
        nodes += 1; best = None
        for a in range(n):
            for b in range(n):
                if not part[a][b]:
                    o = opts(a, b)
                    if best is None or len(o) < len(best[2]): best = (a, b, o)
                    if not o: return False
        if best is None: return True
        a, b, o = best
        for c, d in o:
            part[a][b] = part[c][d] = opp[a][d] = opp[c][b] = 1; add(mm, dm, a, c, 1); add(ww, dw, b, d, 1)
            r = go()
            part[a][b] = part[c][d] = opp[a][d] = opp[c][b] = 0; add(mm, dm, a, c, -1); add(ww, dw, b, d, -1)
            if r: return True
        return False
    return go(), nodes
for p in [(2,0),(2,2),(3,1),(3,3),(4,0),(4,2),(4,4),(5,1),(5,5),(5,3),(6,4),(6,2)]: print(p, solve(*p), flush=True)

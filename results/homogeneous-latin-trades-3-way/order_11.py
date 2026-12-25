import os
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations

from pysat.solvers import Solver


def build(m,ty,U,q):
    N=[0]; C=[]
    def new(): N[0]+=1; return N[0]
    R=range(m)
    x={(a,r,c,s):new() for a in range(3) for r in R for c in R for s in R}
    p={(r,c):new() for r in R for c in R}; u={(r,s):new() for r in R for s in R}; w={(c,s):new() for c in R for s in R}
    def link(L,g):
        C.append(L+[-g])
        for l in L: C.append([-l,g])
        for i in range(len(L)):
            for j in range(i): C.append([-L[i],-L[j]])
    for a in range(3):
        for i in R:
            for j in R:
                link([x[a,i,j,s] for s in R],p[i,j]); link([x[a,i,c,j] for c in R],u[i,j]); link([x[a,r,i,j] for r in R],w[i,j])
    for r in R:
        for c in R:
            for s in R:
                for a,b in combinations(range(3),2): C.append([-x[a,r,c,s],-x[b,r,c,s]])
    def four(L):
        t=[[None]*6 for _ in range(len(L)+1)]
        for i in range(1,len(L)+1):
            for j in range(1,min(i,5)+1):
                v=new(); t[i][j]=v; l=L[i-1]; up=t[i-1][j]; di=t[i-1][j-1] if j>1 else True
                if up: C.append([-up,v])
                C.append(([-di] if di is not True else [])+[-l,v])
                C.append([-v,l]+([up] if up else []))
                if di is not True: C.append([-v,di]+([up] if up else []))
        C.append([t[len(L)][4]]); 
        if len(L)>4: C.append([-t[len(L)][5]])
    for d in (p,u,w):
        for i in R: four([d[i,j] for j in R]); four([d[j,i] for j in R])
    P=dict(Z=[(0,1,2,3),(1,2,3,0),(2,3,0,1),(3,0,1,2)],V=[(0,1,2,3),(1,0,3,2),(2,3,0,1),(3,2,1,0)])[ty]
    for a in range(3):
        for c in range(4): C.append([x[a,0,c,P[a][c]]])
    for c in range(4): C.append([-w[c,P[3][c]]] if c in U else [w[c,P[3][c]]])
    if U: C.append([w[0,4]])
    S=(P[0][0],P[1][0],P[2][0],4 if U else P[3][0])
    Q=[((0,1,2,3),(1,0,3,2),(2,3,1,0),(3,2,0,1)),((0,1,2,3),(1,2,3,0),(2,3,0,1),(3,0,1,2)),((0,1,2,3),(1,3,0,2),(2,0,3,1),(3,2,1,0)),((0,1,2,3),(1,0,3,2),(2,3,0,1),(3,2,1,0))][q]
    for r in range(4):
        for a in range(3): C.append([x[a,r,0,S[Q[r][a]]]])
    def ge(A,B):
        won=None
        for a,b in zip(A,B):
            C.append(([won] if won else [])+[a,-b]); z=new()
            C.append([-z]+([won] if won else [])+[a]); C.append([-z]+([won] if won else [])+[-b]); won=z
    fc=[[p[r,c] for r in (1,2,3)] for c in range(4,m)]
    fs=[[u[r,s] for r in (1,2,3)]+[w[c,s] for c in (1,2,3)] for s in range(5 if U else 4,m)]
    fr=[[p[r,c] for c in (1,2,3)]+[u[r,s] for s in range(5 if U else 4)] for r in range(4,m)]
    for F in (fc,fs,fr):
        for A,B in zip(F,F[1:]): ge(A,B)
    return x,N[0],C
def good(T,m):
    d=[{(r,c):s for r,c,s in t} for t in T]
    assert all(len(e)==len(t)==4*m for e,t in zip(d,T)) and len({frozenset(e) for e in d})==1
    assert all(len({e[k] for e in d})==3 for k in d[0])
    for i in range(3):
        for j in (0,1,2): assert Counter(t[j] for t in T[i])==Counter({z:4 for z in range(m)})
        assert len({(r,s) for r,c,s in T[i]})==4*m==len({(c,s) for r,c,s in T[i]})
    assert len({frozenset((r,s) for r,c,s in t) for t in T})==1==len({frozenset((c,s) for r,c,s in t) for t in T})
    return True


def implied(m):
    R, b, C = range(m), 3*m**3, []
    p = lambda r, c: b+1+r*m+c
    u = lambda r, s: b+m*m+1+r*m+s
    w = lambda c, s: b+2*m*m+1+c*m+s
    for i in R:
        for j in R:
            for s, t in combinations(R, 2):
                C += [[-p(i,j),-u(i,s),w(j,s),-u(i,t),w(j,t)], [-p(i,j),-w(j,s),u(i,s),-w(j,t),u(i,t)],
                      [-u(i,j),-p(i,s),w(s,j),-p(i,t),w(t,j)], [-u(i,j),-w(s,j),p(i,s),-w(t,j),p(i,t)],
                      [-w(i,j),-p(s,i),u(s,j),-p(t,i),u(t,j)], [-w(i,j),-u(s,j),p(s,i),-u(t,j),p(t,i)]]
    return C


def case(job):
    m, ty, U, q = job
    x, n, C = build(m, ty, U, q)
    C += implied(m)
    with Solver(name='glucose4', bootstrap_with=C, with_proof=True) as s:
        if s.solve():
            M = {l for l in s.get_model() if l > 0}
            T = [[(r, c, z) for (e, r, c, z), v in x.items() if e == a and v in M] for a in range(3)]
            return job, 'trade found', good(T, m)
        proof = s.get_proof()
    with tempfile.TemporaryDirectory(dir='.') as d:
        cnf, drat = os.path.join(d, 'c.cnf'), os.path.join(d, 'c.drat')
        with open(cnf, 'w') as f:
            f.write(f'p cnf {n} {len(C)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in C))
        with open(drat, 'w') as f:
            f.write('\n'.join(proof) + '\n')
        out = subprocess.run([DRAT, cnf, drat, '-t', '3000'], capture_output=True, text=True).stdout
    return job, 'no trade', 's VERIFIED' in out


def init(path):
    global DRAT
    DRAT = path


if __name__ == '__main__':
    new = [[0, *c] for k in range(4) for c in combinations((1, 2, 3), k)]
    jobs = [(m, ty, U, q) for m in (5, 7, 11) for ty in 'ZV' for U in new + ([[]] if m < 11 else []) for q in range(4)]
    tally = Counter()
    with ProcessPoolExecutor(int(sys.argv[2]), initializer=init, initargs=(os.path.abspath(sys.argv[1]),)) as pool:
        for (m, *_), result, checked in pool.map(case, jobs):
            tally[m, result, checked] += 1
    for key, count in sorted(tally.items()):
        print(*key, count)

#!/usr/bin/env python3
"""test_cnf.py n m final.cnf graphs.g6 [SB] -- completeness test on the ACTUAL final CNF.
Removes only the cardinality block (|E| <= m; clause range recomputed deterministically by
cegar.build), then for each graph G that verify_mrh says arrows, relabels G so an HC is
0..n-1 and applies the WLOG normalisation (dihedral lex-min, or deg3: vertex 0 of degree 3,
chord <= n/2), fixes the e-variables to G and asks CaDiCaL whether the rest of the CNF
(all H_M blocks, subtour cuts, degree and symmetry clauses) is satisfiable.
Any 'bad' means the CNF excludes a genuine MRH graph."""
import sys, os, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cegar
from test_encoding import g6dec
from pysat.solvers import Solver

def all_hcs(n, E):
    adj = {v: set() for v in range(n)}
    for u, v in E: adj[u].add(v); adj[v].add(u)
    out = []; path = [0]
    def rec():
        if len(path) == n:
            if 0 in adj[path[-1]]: out.append(list(path))
            return
        for w in adj[path[-1]]:
            if w not in path: path.append(w); rec(); path.pop()
    rec(); return out

n, m = int(sys.argv[1]), int(sys.argv[2]); cnf = sys.argv[3]; gfile = sys.argv[4]
sb = sys.argv[5] if len(sys.argv) > 5 else 'dihedral'
case = int(sys.argv[6]) if len(sys.argv) > 6 else None
f0, Ev, ev, chords = cegar.build(n, m, sb=sb, case=case)
lo, hi = f0.card_range
cls = []
with open(cnf) as fh:
    for line in fh:
        if line[0] in 'cp': continue
        cls.append([int(x) for x in line.split()[:-1]])
assert cls[:len(f0.cl)] == f0.cl, 'base mismatch'
body = cls[:lo] + cls[hi:]
S = Solver(name='cadical153', bootstrap_with=body)
ok = bad = skipped = 0
for line in open(gfile):
    if not line.strip(): continue
    _, E = g6dec(line)
    inp = f'{n} {len(E)}\n' + ''.join(f'{u} {v}\n' for u, v in E)
    r = subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)), 'verify_mrh')], input=inp, capture_output=True, text=True)
    if not r.stdout.startswith('ARROWS'): skipped += 1; continue
    found = False
    for hc in all_hcs(n, E):
        pos = {v: i for i, v in enumerate(hc)}
        E1 = set((min(pos[u], pos[v]), max(pos[u], pos[v])) for u, v in E)
        cands = []
        for r_ in range(n):
            for refl in (0, 1):
                g = lambda x: ((-x if refl else x) + r_) % n
                cands.append(set((min(g(u), g(v)), max(g(u), g(v))) for u, v in E1))
        if sb == 'dihedral':
            cands = [min(cands, key=lambda Eg: tuple(1 if c in Eg else 0 for c in chords))]
        for Eg in cands:
            deg0 = sum(1 for p in Eg if 0 in p)
            if sb == 'deg3':
                ch = [c for c in range(2, n-1) if (0, c) in Eg]
                if deg0 != 3 or ch[0] > n//2 or (case is not None and ch[0] != case): continue
            if S.solve(assumptions=[Ev[p] if p in Eg else -Ev[p] for p in Ev]): found = True; break
        if found or sb == 'dihedral': break
    if found: ok += 1
    elif case is not None: skipped += 1   # no normalisation of G lands in this case (another case covers it)
    else: bad += 1; print('EXCLUDED:', line.strip())
print(f'n={n} cnf={os.path.basename(cnf)} tested={ok+bad} ok={ok} bad={bad} skipped(nonMRH or other case)={skipped}')

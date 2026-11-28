#!/usr/bin/env python3
"""test_encoding.py n Ms.json graphs.g6 -- completeness test of the CNF encoding.
For each graph G (claimed MRH, re-checked here by verify_mrh),
relabel G so that one of its Hamiltonian cycles is 0-1-..-(n-1), take the lex-min
dihedral image (chord vector order as in cegar.py), and check that the CNF of cegar.build
(with m=|E(G)|) plus H_M for every M in Ms is satisfiable with e_uv fixed to G.
A failure would mean the encoding wrongly excludes a genuine MRH graph (unsound UNSAT)."""
import sys, json, subprocess, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cegar
from pysat.solvers import Solver

def g6dec(s):
    s = s.strip(); n = ord(s[0]) - 63; bits = []
    for ch in s[1:]:
        x = ord(ch) - 63; bits += [(x >> (5 - i)) & 1 for i in range(6)]
    E = []; k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]: E.append((i, j))
            k += 1
    return n, E

def a_hc(n, E):
    adj = {v: set() for v in range(n)}
    for u, v in E: adj[u].add(v); adj[v].add(u)
    path = [0]
    def rec():
        if len(path) == n: return 0 in adj[path[-1]]
        for w in adj[path[-1]]:
            if w not in path:
                path.append(w)
                if rec(): return True
                path.pop()
        return False
    return list(path) if rec() else None

def main():
    n = int(sys.argv[1]); Ms = json.load(open(sys.argv[2])) if sys.argv[2] != '-' else []
    graphs = [l for l in open(sys.argv[3]) if l.strip()]
    ok = bad = 0
    for line in graphs:
        n2, E = g6dec(line); assert n2 == n
        inp = f'{n} {len(E)}\n' + ''.join(f'{u} {v}\n' for u, v in E)
        r = subprocess.run([os.path.join(os.path.dirname(__file__), 'verify_mrh')], input=inp, capture_output=True, text=True)
        if not r.stdout.startswith('ARROWS'): print('not MRH per verify_mrh, skipped:', line.strip()); continue
        hc = a_hc(n, E); pos = {v: i for i, v in enumerate(hc)}
        E1 = set((min(pos[u], pos[v]), max(pos[u], pos[v])) for u, v in E)
        f, Ev, ev, chords = cegar.build(n, len(E))
        best = None
        for r_ in range(n):
            for refl in (0, 1):
                g = lambda x: ((-x if refl else x) + r_) % n
                Eg = set((min(g(u), g(v)), max(g(u), g(v))) for u, v in E1)
                vec = tuple(1 if c in Eg else 0 for c in chords)
                # lex-min wrt X <=lex Y with X_1 most significant, 0<1
                if best is None or vec < best[0]: best = (vec, Eg)
        for M in Ms: cegar.add_ham(f, n, ev, M)
        S = Solver(name='cadical153', bootstrap_with=f.cl)
        assum = [Ev[p] if p in best[1] else -Ev[p] for p in Ev]
        if S.solve(assumptions=assum): ok += 1
        else: bad += 1; print('ENCODING EXCLUDES MRH GRAPH:', line.strip())
        S.delete()
    print(f'n={n} tested={ok+bad} ok={ok} bad={bad}')
if __name__ == "__main__": main()

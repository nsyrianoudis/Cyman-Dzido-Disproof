#!/usr/bin/env python3
"""cegar2.py -- variant of cegar.py with a cheaper H_M encoding.
Same base constraints (C) cycle 0..n-1 in F, (D) dihedral lex-leader, (K) <= m edges, (G) deg>=3
(imported from cegar.py).  For each M in Ms, F - M Hamiltonian is encoded as:
  h^M_uv (uv not in M) -> e_uv ;  every vertex has exactly two h^M-edges (2-factor)
  + subtour cuts added lazily: for a vertex set S (proper, nonempty) found as a component
    of h^M in some model:  OR_{u in S, v notin S, uv notin M} h^M_uv.
Every Hamiltonian cycle of F - M satisfies all of these, so any MRH F with <= m edges
(relabelled as in cegar.py) extends to a model of the final CNF: UNSAT => no MRH F.
"""
import sys, os, ctypes, random, time, json
from pysat.solvers import Solver
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cegar import CNF, build, atmost, extend, write_cnf, lib

def exactly2(f, xs):
    atmost(f, xs, 2)
    for i in range(len(xs)):
        f.add([x for j, x in enumerate(xs) if j != i])   # at least 2
    f.add(xs)

def add_2factor(f, n, ev, M):
    Mset = set((min(u, v), max(u, v)) for (u, v) in M)
    H = {}
    for u in range(n):
        for v in range(u+1, n):
            if (u, v) in Mset: continue
            x = f.new(); H[(u, v)] = x
            f.add([-x, ev(u, v)])
    for v in range(n):
        exactly2(f, [H[p] for p in H if v in p])
    return H

def comps_of(n, edges):
    adj = {v: [] for v in range(n)}
    for u, v in edges: adj[u].append(v); adj[v].append(u)
    seen = set(); comps = []
    for s in range(n):
        if s in seen: continue
        st = [s]; comp = []; seen.add(s)
        while st:
            x = st.pop(); comp.append(x)
            for y in adj[x]:
                if y not in seen: seen.add(y); st.append(y)
        comps.append(comp)
    return comps

def ext_solve(f, ext):
    import subprocess, tempfile
    B = os.environ.get('SAT_BIN', '')
    if B and not B.endswith('/'): B += '/'
    with tempfile.NamedTemporaryFile('w', suffix='.cnf', delete=False) as fh:
        fh.write(f'p cnf {f.nv} {len(f.cl)}\n')
        for c in f.cl: fh.write(' '.join(map(str, c)) + ' 0\n')
        path = fh.name
    r = subprocess.run([B + ext, '-q', path] if ext == 'kissat' else [B + ext, '-q', path], capture_output=True, text=True)
    os.unlink(path)
    if r.returncode == 20: return None
    assert r.returncode == 10, r.stdout[-500:]
    model = set()
    for line in r.stdout.splitlines():
        if line.startswith('v '):
            model.update(int(x) for x in line[2:].split() if int(x) > 0)
    return model

def run(n, m, seed=1, nvariants=3, dih_images=True, log=None, solver='cadical153'):
    rng = random.Random(seed)
    f, E, ev, chords = build(n, m)
    ext = os.environ.get('EXT')  # e.g. kissat / cadical: solve each call with a fresh external solver
    S = None if ext else Solver(name=solver, bootstrap_with=f.cl)
    Ms = []; Hs = []; ncuts = 0; seen = set()
    t0 = time.time(); it = 0
    while True:
        it += 1
        if ext:
            model = ext_solve(f, ext)
            if model is None: res = ('UNSAT', None); break
        else:
            if not S.solve():
                res = ('UNSAT', None); break
            model = set(l for l in S.get_model() if l > 0)
        start = len(f.cl)
        for M, H in zip(Ms, Hs):
            he = [p for p, x in H.items() if x in model]
            comps = comps_of(n, he)
            if len(comps) > 1:
                for Sset in comps:
                    Ss = set(Sset)
                    f.add([x for (u, v), x in H.items() if (u in Ss) != (v in Ss)]); ncuts += 1
        adj = (ctypes.c_uint32 * n)(); edges = []
        for (u, v), x in E.items():
            if x in model:
                adj[u] |= 1 << v; adj[v] |= 1 << u; edges.append((u, v))
        out = (ctypes.c_int * 64)()
        r = lib.find_hitting(n, adj, out)
        if r == 1:
            res = ('SAT', edges); break
        if r < 0: raise RuntimeError('oracle overflow')
        M = []; i = 0
        while out[i] != -1: M.append((out[i], out[i+1])); i += 2
        newMs = []
        for j in range(nvariants):
            Mx = extend(n, M, rng); newMs.append(Mx)
            if dih_images:
                for r_ in range(n):
                    for refl in (0, 1):
                        if r_ == 0 and refl == 0: continue
                        g = lambda x: ((-x if refl else x) + r_) % n
                        newMs.append([(g(a), g(b)) for a, b in Mx])
        for Mx in newMs:
            key = frozenset(frozenset(p) for p in Mx)
            if key in seen: continue
            seen.add(key)
            Hs.append(add_2factor(f, n, ev, Mx)); Ms.append(Mx)
        if S:
            for c in f.cl[start:]: S.add_clause(c)
        if log:
            print(f'n={n} m={m} it={it} |Ms|={len(Ms)} cuts={ncuts} vars={f.nv} clauses={len(f.cl)} t={time.time()-t0:.1f}s', file=log, flush=True)
    if S: S.delete()
    return res, f, Ms, it, time.time() - t0, ncuts

if __name__ == '__main__':
    n, m = int(sys.argv[1]), int(sys.argv[2]); outdir = sys.argv[3]
    nvar = int(os.environ.get('NVAR', '3')); dih = os.environ.get('DIH', '1') == '1'
    os.makedirs(outdir, exist_ok=True)
    res, f, Ms, it, dt, ncuts = run(n, m, nvariants=nvar, dih_images=dih, log=sys.stderr)
    tag = f'n{n}_m{m}_v2'
    with open(os.path.join(outdir, tag + '_Ms.json'), 'w') as fh: json.dump(Ms, fh)
    write_cnf(f, os.path.join(outdir, tag + '.cnf'), [f'cegar2.py n={n} m={m} result={res[0]} iterations={it} |Ms|={len(Ms)} cuts={ncuts}'])
    if res[0] == 'SAT':
        with open(os.path.join(outdir, tag + '_witness.txt'), 'w') as fh:
            fh.write(f'{n} {len(res[1])}\n')
            for u, v in res[1]: fh.write(f'{u} {v}\n')
    print(json.dumps({'n': n, 'm': m, 'enc': 'v2', 'result': res[0], 'iterations': it, 'nMs': len(Ms), 'cuts': ncuts, 'vars': f.nv, 'clauses': len(f.cl), 'time_s': round(dt, 2)}))

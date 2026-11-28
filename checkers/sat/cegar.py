#!/usr/bin/env python3
"""cegar.py -- SAT/CEGAR search for MRH graphs (F -> (P3,C_n)) on n vertices with <= m edges.

Formula Phi(n, m, Ms) over edge variables e_uv of K_n:
  (C) the cycle 0-1-...-(n-1)-0 is in F                       [WLOG: MRH => Hamiltonian]
  (D) dihedral lex-leader on the chord vector                 [WLOG given (C)]
  (K) number of chords <= m - n  (sequential counter)         [|E(F)| <= m]
  (G) every vertex has >= 1 chord (deg >= 3)                  [necessary: MRH => delta >= 3]
  (H_M) for each M in Ms (a matching of K_n, i.e. a set of disjoint vertex pairs):
        F - M contains a Hamiltonian cycle (position encoding, fresh aux vars per M)
        [necessary: M & E(F) is a matching of F]
Every MRH F with <= m edges has an isomorphic copy satisfying Phi for ANY family Ms,
so UNSAT(Phi) => no MRH graph on n vertices with <= m edges.  Ms is grown by CEGAR:
a SAT model F is checked by the oracle (hitmatch.so); if a matching of F meets all HCs
of F it is extended to a maximal matching of K_n and added (with its dihedral images).
The oracle only *proposes* constraints; soundness of the final UNSAT rests solely on the
final CNF (all constraints visible to the proof checker) + the WLOG arguments above.
"""
import sys, os, ctypes, random, time, json, itertools
from pysat.solvers import Solver

HERE = os.path.dirname(os.path.abspath(__file__))
lib = ctypes.CDLL(os.path.join(HERE, 'hitmatch.so'))
lib.find_hitting.restype = ctypes.c_int
lib.last_nhc.restype = ctypes.c_long

class CNF:
    def __init__(s): s.nv = 0; s.cl = []
    def new(s): s.nv += 1; return s.nv
    def add(s, c): s.cl.append(list(c))

def build(n, m, ndihedral=None, sb=None, case=None):
    sb = sb or os.environ.get('SB', 'dihedral')
    if case is None and os.environ.get('CASE'): case = int(os.environ['CASE'])
    ndihedral = (sb == 'dihedral')
    f = CNF()
    E = {}
    for u in range(n):
        for v in range(u+1, n):
            E[(u, v)] = f.new()
    ev = lambda u, v: E[(min(u, v), max(u, v))]
    cyc = set((min(i, (i+1) % n), max(i, (i+1) % n)) for i in range(n))
    chords = [p for p in sorted(E) if p not in cyc]
    for p in cyc: f.add([E[p]])
    # (G) degree >= 3
    for v in range(n):
        f.add([E[p] for p in chords if v in p])
    # (K) sequential counter: sum chords <= k
    k = m - n
    xs = [E[p] for p in chords]
    _c0 = len(f.cl)
    if k < 0: f.add([])
    else: atmost(f, xs, k)
    f.card_range = (_c0, len(f.cl))
    # (D') SB=deg3: WLOG vertex 0 has degree exactly 3 (some vertex has degree 3 since
    #      delta>=3 and |E|<=2n-3 < 2n; rotate the HC so it is vertex 0) and, by the
    #      reflection x -> -x (fixes 0 and C0), its unique chord goes to c <= n/2.
    if sb == 'deg3':
        assert m <= 2*n - 1
        c0 = [E[(0, c)] for c in range(2, n-1)]
        for i in range(len(c0)):
            for j in range(i+1, len(c0)): f.add([-c0[i], -c0[j]])
        f.add([E[(0, c)] for c in range(2, n//2 + 1)])
        if case is not None: f.add([E[(0, case)]])
    # (D) dihedral lex-leader
    if ndihedral:
        X = [E[p] for p in chords]
        for r in range(n):
            for refl in (0, 1):
                if r == 0 and refl == 0: continue
                g = (lambda x, r=r, refl=refl: ((-x if refl else x) + r) % n)
                Y = [ev(g(u), g(v)) for (u, v) in chords]
                lexleq(f, X, Y)
    return f, E, ev, chords

def atmost(f, xs, k):
    nx = len(xs)
    if k >= nx: return
    if k == 0:
        for x in xs: f.add([-x])
        return
    s = [[f.new() for j in range(k)] for i in range(nx)]
    # Sinz sequential counter
    f.add([-xs[0], s[0][0]])
    for j in range(1, k): f.add([-s[0][j]])
    for i in range(1, nx):
        f.add([-xs[i], s[i][0]]); f.add([-s[i-1][0], s[i][0]])
        for j in range(1, k):
            f.add([-xs[i], -s[i-1][j-1], s[i][j]]); f.add([-s[i-1][j], s[i][j]])
        f.add([-xs[i], -s[i-1][k-1]])

def lexleq(f, X, Y):
    # X <=lex Y (X_1 most significant); a_i: prefix 1..i equal
    a_prev = None
    for i, (x, y) in enumerate(zip(X, Y)):
        if x == y:
            continue
        pre = [] if a_prev is None else [-a_prev]
        f.add(pre + [-x, y])
        a = f.new()
        f.add(pre + [x, y, a]); f.add(pre + [-x, -y, a])
        a_prev = a

def add_ham(f, n, ev, M):
    """F - M Hamiltonian. M: set of frozenset pairs (vertex pairs of K_n)."""
    Mset = set((min(u, v), max(u, v)) for (u, v) in M)
    P = {}
    for v in range(1, n):
        for k in range(1, n):
            P[(v, k)] = f.new()
    for v in range(1, n):
        f.add([P[(v, k)] for k in range(1, n)])
        for k1, k2 in itertools.combinations(range(1, n), 2):
            f.add([-P[(v, k1)], -P[(v, k2)]])
    for k in range(1, n):
        f.add([P[(v, k)] for v in range(1, n)])
        for v1, v2 in itertools.combinations(range(1, n), 2):
            f.add([-P[(v1, k)], -P[(v2, k)]])
    def bad(u, v):
        return [] if (min(u, v), max(u, v)) in Mset else [ev(u, v)]
    # transitions: position 0 is vertex 0
    for v in range(1, n):
        f.add([-P[(v, 1)]] + bad(0, v))
        f.add([-P[(v, n-1)]] + bad(0, v))
    for k in range(1, n-1):
        for u in range(1, n):
            for v in range(1, n):
                if u == v: continue
                f.add([-P[(u, k)], -P[(v, k+1)]] + bad(u, v))
    # direction symmetry of the cycle: not added (keep encoding simple)

def extend(n, M, rng):
    used = set(x for p in M for x in p)
    free = [v for v in range(n) if v not in used]
    rng.shuffle(free)
    M = list(M)
    while len(free) >= 2:
        M.append((free.pop(), free.pop()))
    return M

def run(n, m, seed=1, nvariants=3, dih_images=True, maxit=100000, log=None, solver='cadical153'):
    rng = random.Random(seed)
    f, E, ev, chords = build(n, m)
    S = Solver(name=solver, bootstrap_with=f.cl)
    nbase = len(f.cl)
    Ms = []
    t0 = time.time()
    it = 0
    while it < maxit:
        it += 1
        if not S.solve():
            res = ('UNSAT', None)
            break
        model = set(l for l in S.get_model() if l > 0)
        adj = (ctypes.c_uint32 * n)()
        edges = []
        for (u, v), x in E.items():
            if x in model:
                adj[u] |= 1 << v; adj[v] |= 1 << u; edges.append((u, v))
        out = (ctypes.c_int * 64)()
        r = lib.find_hitting(n, adj, out)
        if r == 1:
            res = ('SAT', edges); break
        if r < 0: raise RuntimeError('oracle overflow')
        M = []
        i = 0
        while out[i] != -1:
            M.append((out[i], out[i+1])); i += 2
        newMs = []
        for j in range(nvariants):
            Mx = extend(n, M, rng)
            newMs.append(Mx)
            if dih_images:
                for r_ in range(n):
                    for refl in (0, 1):
                        if r_ == 0 and refl == 0: continue
                        g = lambda x: ((-x if refl else x) + r_) % n
                        newMs.append([(g(a), g(b)) for a, b in Mx])
        seen = set()
        for Mx in newMs:
            key = frozenset(frozenset(p) for p in Mx)
            if key in seen: continue
            seen.add(key)
            start = len(f.cl)
            add_ham(f, n, ev, Mx)
            for c in f.cl[start:]: S.add_clause(c)
            Ms.append(Mx)
        if log:
            print(f'n={n} m={m} it={it} |Ms|={len(Ms)} vars={f.nv} clauses={len(f.cl)} t={time.time()-t0:.1f}s', file=log, flush=True)
    S.delete()
    return res, f, Ms, it, time.time() - t0

def write_cnf(f, path, header_comments=()):
    with open(path, 'w') as fh:
        for c in header_comments: fh.write('c ' + c + '\n')
        fh.write(f'p cnf {f.nv} {len(f.cl)}\n')
        for c in f.cl: fh.write(' '.join(map(str, c)) + ' 0\n')

if __name__ == '__main__':
    n, m = int(sys.argv[1]), int(sys.argv[2])
    outdir = sys.argv[3]
    os.makedirs(outdir, exist_ok=True)
    res, f, Ms, it, dt = run(n, m, nvariants=int(os.environ.get("NVAR", "3")), log=sys.stderr)
    tag = f'n{n}_m{m}'
    with open(os.path.join(outdir, tag + '_Ms.json'), 'w') as fh: json.dump(Ms, fh)
    write_cnf(f, os.path.join(outdir, tag + '.cnf'), [f'cegar.py n={n} m={m} result={res[0]} iterations={it} |Ms|={len(Ms)}'])
    if res[0] == 'SAT':
        with open(os.path.join(outdir, tag + '_witness.txt'), 'w') as fh:
            fh.write(f'{n} {len(res[1])}\n')
            for u, v in res[1]: fh.write(f'{u} {v}\n')
    print(json.dumps({'n': n, 'm': m, 'result': res[0], 'iterations': it, 'nMs': len(Ms), 'vars': f.nv, 'clauses': len(f.cl), 'time_s': round(dt, 2)}))

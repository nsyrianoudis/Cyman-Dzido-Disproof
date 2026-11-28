#!/usr/bin/env python3
"""Generate kernel-checkable gadget files (CymanDzidoDisproof/KGadget*.lean).
Paths are listed in exactly the order of `matchingsOf` in ListCheck.lean."""
import os
import sys

def relabel(edges, perm):
    out = sorted({tuple(sorted((perm.get(a, a), perm.get(b, b)))) for a, b in edges})
    return out

def disj(e, f):
    return e[0] != f[0] and e[0] != f[1] and e[1] != f[0] and e[1] != f[1]

def matchings(l):
    if not l:
        return [[]]
    e, es = l[0], l[1:]
    return matchings(es) + [[e] + m for m in matchings([f for f in es if disj(e, f)])]

def ham_path(n, edges, s, t, M):
    Ms = {frozenset(m) for m in M}
    adj = [set() for _ in range(n)]
    for a, b in edges:
        if frozenset((a, b)) not in Ms:
            adj[a].add(b); adj[b].add(a)
    def dfs(v, vis, path):
        if len(path) == n:
            return path if v == t else None
        if v == t:
            return None
        for w in sorted(adj[v]):
            if w not in vis:
                r = dfs(w, vis | {w}, path + [w])
                if r:
                    return r
        return None
    return dfs(s, {s}, [s])

def emit(name, n, edges, s, t, doc):
    assert all(a < b for a, b in edges)
    Ms = matchings(edges)
    paths = []
    for M in Ms:
        p = ham_path(n, edges, s, t, M)
        if p is None:
            raise SystemExit(f"{name}: no path for {M}")
        paths.append(p)
    el = "[" + ", ".join(f"({a}, {b})" for a, b in edges) + "]"
    ps = ",\n  ".join("[" + ", ".join(map(str, p)) + "]" for p in paths)
    return f"""/-
  {doc}
  Kernel-checked (`decide +kernel`), no `native_decide`.
  {len(Ms)} matchings, {len(edges)} edges, terminals ({s}, {t}).
-/
import CymanDzidoDisproof.ListCheck

namespace CymanDzido

def edges{name} : List (Fin {n} × Fin {n}) :=
  {el}

def paths{name} : List (List (Fin {n})) := [
  {ps}]

theorem gadget{name}_check :
    checkZip edges{name} {s} {t} (matchingsOf edges{name}) paths{name} = true := by
  decide +kernel

theorem gadget{name}_isRobust : IsRobust (ofList edges{name}) 0 (Fin.last {n - 1}) :=
  isRobust_ofList edges{name} 0 (Fin.last {n - 1}) paths{name}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    gadget{name}_check

theorem gadget{name}_ncard : (ofList edges{name}).edgeSet.ncard ≤ {len(edges)} :=
  (ncard_ofList_le edges{name}).trans (by decide +kernel)

end CymanDzido
""", len(Ms)

A = [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(6,4),(6,5)]
B = [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(6,0),(6,1),(7,4),(7,5)]
G12 = [(0,8),(0,9),(0,6),(0,7),(1,8),(1,11),(1,6),(1,7),(2,8),(2,10),(2,11),(2,7),(3,9),(3,10),(3,11),(4,9),(4,10),(4,11),(5,9),(5,10)]
gad = {
  "A": (7, relabel(A, {}), "Gadget A (K_{3,3} plus t~y2,y3); terminals (0,6)."),
  "B": (8, relabel(B, {0: 6, 6: 0}), "Gadget B, relabelled 0<->6 so terminals are (0,7)."),
  "G12": (12, relabel(G12, {0: 5, 5: 0, 6: 11, 11: 6}), "Gadget G12 (graph6 K??EFB_f@wN?), relabelled 0<->5, 6<->11 so terminals are (0,11)."),
}
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "CymanDzidoDisproof") + os.sep
for name, (n, E, doc) in gad.items():
    txt, k = emit(name, n, E, 0, n - 1, doc)
    open(out + f"KGadget{name}.lean", "w").write(txt)
    print(name, n, len(E), k)

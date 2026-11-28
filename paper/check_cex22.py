# Independent check of the n=22 counterexample to the unrestricted Conjecture S:
# structure (n, m, degrees, two copies of the 11-vertex block with all hubs joined) and MRH
# by enumerating every maximal matching and finding a Hamiltonian cycle of F-M.
import networkx as nx, sys
from collections import Counter
F=nx.from_graph6_bytes(b'UgCG?C@???_@g?g?h?WgFD?{AbwDFwAV{?V~?D~w')
B=nx.from_graph6_bytes(b'JgCLDDJDwn_')
n,m=F.number_of_nodes(),F.number_of_edges()
S=[v for v in F if F.degree(v)==3]; N=[v for v in F if F.degree(v)!=3]
print('cex22 n',n,'m',m,'degrees',sorted(Counter(dict(F.degree()).values()).items()),'s',len(S))
assert (n,m,len(S))==(22,73,12) and all(F.has_edge(a,b) for a in N for b in N if a<b)
# join of two blocks: F minus the 25 hub-hub edges between the two halves = 2 disjoint copies of B
H=F.copy(); comps=list(nx.connected_components(F.subgraph(S)))
assert len(comps)==4 and all(len(c)==3 for c in comps)
# split hubs: remove N-N edges, then group P3-clusters sharing hubs
G=F.copy(); G.remove_edges_from([(a,b) for a in N for b in N])
parts=list(nx.connected_components(G)); assert len(parts)==2
halves=[F.subgraph(p).copy() for p in parts]
print('halves iso to block11:',[nx.is_isomorphic(h,B) for h in halves],
      'cross edges',m-sum(h.number_of_edges() for h in halves))
assert all(nx.is_isomorphic(h,B) for h in halves)
# Optional: python3 check_cex22.py CERTS  where CERTS has lines "M: a-b c-d ... C: v0 v1 ... v21"
# (e.g. from reviews/referee-lemmaZ/cert < cex22.g6, first 382,624 lines). Enumerates every maximal
# matching independently and checks each certificate cycle is a Hamiltonian cycle of F - M.
if len(sys.argv)<2: sys.exit()
adj={v:set(F[v]) for v in F}; mm=set()
def rec(v,matched,M,free):
    if v==n:
        if any(b in free for a in free for b in adj[a]): return
        mm.add(frozenset(M)); return
    if v in matched: rec(v+1,matched,M,free); return
    for w in adj[v]:
        if w>v and w not in matched:
            matched|={v,w}; M.append((v,w)); rec(v+1,matched,M,free); M.pop(); matched-={v,w}
    if not any(u in free for u in adj[v]):
        free.add(v); rec(v+1,matched,M,free); free.discard(v)
rec(0,set(),[],set())
certs={}; bad=0
for line in open(sys.argv[1]):
    a,b=line.split('C:'); Ms=frozenset(tuple(sorted(map(int,e.split('-')))) for e in a[2:].split())
    C=list(map(int,b.split())); ok=len(C)==n and len(set(C))==n
    for k in range(n):
        x,y=C[k],C[(k+1)%n]
        if not F.has_edge(x,y) or tuple(sorted((x,y))) in Ms: ok=False
    bad+=not ok; certs[Ms]=ok
print('maximal matchings',len(mm),'certificates',len(certs),'invalid',bad,
      'missing',len(mm-set(certs)),'extra',len(set(certs)-mm))

# Sanity check of the edge lists typed into main.tex (not part of the evidence base).
import networkx as nx, itertools, sys
def matchings(edges):
    res=[[]]
    def rec(i,used,cur):
        for j in range(i,len(edges)):
            u,v=edges[j]
            if u in used or v in used: continue
            nm=cur+[edges[j]]; res.append(nm); rec(j+1,used|{u,v},nm)
    rec(0,frozenset(),[]); return res
def hampath(G,s,t):
    n=G.number_of_nodes(); nodes=list(G.nodes()); idx={v:i for i,v in enumerate(nodes)}
    adj=[0]*n
    for u,v in G.edges(): adj[idx[u]]|=1<<idx[v]; adj[idx[v]]|=1<<idx[u]
    S=idx[s];T=idx[t]; dp={ (1<<S, S) }
    reach=[0]*(1<<n); reach[1<<S]=1<<S
    for mask in range(1<<n):
        r=reach[mask]
        if not r: continue
        for v in range(n):
            if r>>v&1:
                nb=adj[v]&~mask
                while nb:
                    b=nb&-nb; w=b.bit_length()-1; reach[mask|b]|=b; nb^=b
    return bool(reach[(1<<n)-1]>>T&1)
def robust(edges,s,t):
    G=nx.Graph(edges); assert not G.has_edge(s,t)
    ms=matchings(edges); bad=0
    for M in ms:
        H=G.copy(); H.remove_edges_from(M)
        if not hampath(H,s,t): bad+=1
    return len(ms),bad
A=[(a,y) for a in ('a1','a2','a3') for y in ('y1','y2','y3')]+[('t','y2'),('t','y3')]
B=[(x,y) for x in ('x0','x1','x2') for y in ('y5','y6','y7')]+[('s','x0'),('s','x1'),('t','y6'),('t','y7')]
G12=[(0,6),(1,6),(0,7),(1,7),(2,7),(0,8),(1,8),(2,8),(0,9),(3,9),(4,9),(5,9),(2,10),(3,10),(4,10),(5,10),(1,11),(2,11),(3,11),(4,11)]
print('A',len(A),robust(A,'a1','t'))
print('B',len(B),robust(B,'s','t'))
print('G12',len(G12),robust(G12,5,6))
print('G12 g6 match', nx.is_isomorphic(nx.Graph(G12), nx.from_graph6_bytes(b'K??EFB_f@wN?')))
def glue(gadgets):
    # gadgets: list of (edges,s,t); cycle identification
    r=len(gadgets); E=[]
    for i,(ed,s,t) in enumerate(gadgets):
        def lab(v): 
            if v==s: return ('x',i)
            if v==t: return ('x',(i+1)%r)
            return (i,v)
        E+=[(lab(u),lab(v)) for u,v in ed]
    G=nx.Graph(E); assert G.number_of_edges()==len(E); return G
F17=glue([(G12,5,6),(A,'a1','t')]); W17=nx.from_graph6_bytes(b'PI??@owhc[Bo????G?]?Eo?o')
print('n17',F17.number_of_nodes(),F17.number_of_edges(),nx.is_isomorphic(F17,W17))
F18=glue([(A,'a1','t')]*3); W18=nx.from_graph6_bytes(b'Q?A]uo??A@kEWK????@?Bg?Y_@_')
print('n18',F18.number_of_nodes(),F18.number_of_edges(),nx.is_isomorphic(F18,W18))
F19=glue([(A,'a1','t'),(A,'a1','t'),(B,'s','t')]); W19=nx.from_graph6_bytes(b'R?A]uo??A@kEWKG?C??????]?@s?B_')
print('n19',F19.number_of_nodes(),F19.number_of_edges(),nx.is_isomorphic(F19,W19))
F22=glue([(G12,5,6),(G12,5,6)]); W22=nx.from_graph6_bytes(b'UI??@owhc[Bo_?_??????????B_?FA?Cp??w??]?')
print('n22',F22.number_of_nodes(),F22.number_of_edges(),nx.is_isomorphic(F22,W22))
for n,W in ((17,W17),(18,W18)):
    print(n, sorted(d for _,d in W.degree()))

def paperF(n):
    t=(n-2)//2; E=[('x',('u',1)),('x',('v',1)),('x',('u',3)),(('u',t),'y'),(('v',t),'y'),(('v',t-2),'y')]
    for i in range(1,t):
        E+=[(('u',i),('u',i+1)),(('v',i),('v',i+1)),(('v',i),('u',i+1)),(('u',i),('v',i+1))]
    return nx.Graph(E)
def ladder(ed,s,t,k):
    ed=list(ed); cur=(s,t)
    for i in range(k):
        ns,nt=('L',i,0),('L',i,1); ed+=[(cur[0],ns),(cur[0],nt),(cur[1],ns),(cur[1],nt)]; cur=(ns,nt)
    return ed,cur[0],cur[1]
for k in range(0,4):
    n=12+2*k; Ak=ladder(A,'a1','t',k)
    G=glue([Ak,(A,'a1','t')])
    print(n, G.number_of_edges(), 'Cyc(A^+k,A) ~ paper F_n:', nx.is_isomorphic(G,paperF(n)), 'maxdeg', max(d for _,d in G.degree()))
# same-orientation version (a1->a1, t->t)
def glue_same(g1,g2):
    (e1,s1,t1),(e2,s2,t2)=g1,g2
    lab1=lambda v: ('X',0) if v==s1 else (('X',1) if v==t1 else (0,v))
    lab2=lambda v: ('X',0) if v==s2 else (('X',1) if v==t2 else (1,v))
    return nx.Graph([(lab1(u),lab1(v)) for u,v in e1]+[(lab2(u),lab2(v)) for u,v in e2])
print('same-orientation n12 ~ paper F12:', nx.is_isomorphic(glue_same((A,'a1','t'),(A,'a1','t')),paperF(12)))

# 2n-2 witnesses quoted in Section 7
C14=glue([ladder(A,'a1','t',1),(A,'a1','t')]); C15=glue([ladder(A,'a1','t',1),(B,'s','t')]); C13=glue([(B,'s','t'),(A,'a1','t')])
for name,G,g6 in [('n14',C14,b'MFz_[EA????J?]?]?'),('n14b',C14,b'MIa@_WKK?C_LOd_Y_'),('n15',C15,b'N]KoWWROA????F_FOB_'),('n13',C13,b'L]KqY@???BoM_[')]:
    W=nx.from_graph6_bytes(g6)
    print(name, G.number_of_nodes(), G.number_of_edges(), W.number_of_nodes(), W.number_of_edges(), 'iso:', nx.is_isomorphic(G,W))

# n=22 counterexample to the unrestricted Conjectures S, S' (structure only; pass a certificate file to check_cex22.py for MRH)
import subprocess, os
print(subprocess.run([sys.executable, os.path.join(os.path.dirname(os.path.abspath(__file__)),'check_cex22.py')],capture_output=True,text=True).stdout.strip())

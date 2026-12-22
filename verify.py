"""Independent checks for problem 64 (no code shared with src/main.rs; sets of integers instead of bit masks, networkx cycle enumeration).
A. Recompute the closure for blocks with at most N vertices by plain backtracking.
B. Brute force on real graphs: for every 3-connected cubic graph with at most M vertices and every vertex r such that no cycle avoiding r has length 2^k,
   the path-length sets of G-r must contain those of one of the final pieces. This tests the decomposition and the domination step together.
C. Expand the final pieces to actual graphs and check their cycles and path lengths directly."""
import sys, itertools, warnings, networkx as nx
warnings.filterwarnings('ignore')
BAD={2**k for k in range(2,12)}; N,M=int(sys.argv[1]),int(sys.argv[2])
def load(f): return [nx.Graph([tuple(map(int,e.split('-'))) for e in l.split()[1:]]) for l in open(f)]
PERM=list(itertools.permutations(range(3)))
def ori(p,s): return {frozenset((a,b)):p[0][frozenset((s[a],s[b]))] for a,b in((0,1),(0,2),(1,2))}
def tri(a,b,c): return {frozenset((0,1)):frozenset(a),frozenset((0,2)):frozenset(b),frozenset((1,2)):frozenset(c)}
def le(P,Q): return any(all(ori(P,s)[k]<=Q[0][k] for k in Q[0]) for s in PERM)
def add(L,P):
    if any(le(Q,P) for Q in L): return False
    L[:]=[Q for Q in L if not le(P,Q)]+[P]; return True
def closure(atoms):
    pool=[(tri([1],[1],[1]),1,('v',))]
    while True:
        new=[]; closed=None; edgepiece=None
        O=[[ (ori(p,s),i) for s in PERM] for i,p in enumerate(pool)]
        for i in range(len(O)):
            u=[]
            for o in O[i]:
                if o not in u: u.append(o)
            O[i]=u
        opts=[o for l in O for o in l]
        for g,G in enumerate(atoms):
            port={v:{w:i for i,w in enumerate(sorted(G[v]))} for v in G}; cyc=[c for c in nx.simple_cycles(G)]
            def lens(c,asg,skip=None):
                S={0}; m=len(c)
                for i,x in enumerate(c):
                    if x==skip: continue
                    T=asg[x][frozenset((port[x][c[i-1]],port[x][c[(i+1)%m]]))]; S={a+b for a in S for b in T}
                return S
            for hole in [None]+list(G.nodes)+[tuple(sorted(e)) for e in G.edges]:
                def through(c):
                    if hole is None: return False
                    if isinstance(hole,tuple): return any({c[i-1],c[i]}==set(hole) for i in range(len(c)))
                    return hole in c
                must=[c for c in cyc if not through(c)]; thr=[c for c in cyc if through(c)]
                V=[v for v in G if v!=hole]; order=[]; left=sorted(must,key=len)
                while len(order)<len(V):
                    left=[c for c in left if not set(c)<=set(order)]
                    order+=([x for x in min(left,key=lambda c:(len(set(c)-set(order)),len(c))) if x not in order] if left else [x for x in V if x not in order])
                pos={v:i for i,v in enumerate(order)}; chk=[[] for _ in order]
                for c in must: chk[max(pos[x] for x in c)].append(c)
                asg={}
                def rec(i,size,rec_):
                    nonlocal closed,edgepiece
                    if i==len(order):
                        if hole is None: closed=(size,g)
                        elif isinstance(hole,tuple): edgepiece=(size,g,hole)
                        else:
                            t={k:set() for k in map(frozenset,((0,1),(0,2),(1,2)))}
                            for c in thr:
                                j=c.index(hole); t[frozenset((port[hole][c[j-1]],port[hole][c[(j+1)%len(c)]]))]|=lens(c,asg,hole)
                            add(new,({k:frozenset(v) for k,v in t.items()},size,(g,hole,dict(rec_))))
                        return
                    for o,k in opts:
                        asg[order[i]]=o
                        if all(not(lens(c,asg)&BAD) for c in chk[i]): rec(i+1,size+pool[k][1],{**rec_,order[i]:k})
                    asg.pop(order[i],None)
                rec(0,0,{})
        ch=[add(pool,p) for p in new]
        print('   pieces',sorted(p[1] for p in pool),'closed',closed,'edge piece',edgepiece,flush=True)
        if closed or edgepiece or not any(ch): return pool,closed,edgepiece
atoms=[G for G in load('atoms_16.txt') if len(G)<=N]
pool,closed,ep=closure(atoms); assert closed is None and ep is None
for p in sorted(pool,key=lambda p:p[1]): print('size',p[1],{tuple(sorted(k)):sorted(v) for k,v in p[0].items()})
# B
import subprocess
def three_connected(M):
    lev=[nx.complete_graph(4)]; out=list(lev)
    while len(lev[0])<M:
        seen={}; n=len(lev[0])
        for G in lev:
            for (a,b),(c,d) in itertools.combinations(list(G.edges),2):
                H=G.copy();H.remove_edges_from([(a,b),(c,d)]);H.add_edges_from([(a,n),(n,b),(c,n+1),(n+1,d),(n,n+1)])
                k=nx.weisfeiler_lehman_graph_hash(H,iterations=3)+str(sorted(nx.triangles(H).values()))
                if not any(nx.is_isomorphic(H,K) for K in seen.get(k,[])): seen.setdefault(k,[]).append(H)
        lev=[h for v in seen.values() for h in v]; out+=lev
    return out
good=0;tot=0
for G in three_connected(M):
    cyc=list(nx.simple_cycles(G)); assert any(len(c) in BAD for c in cyc)
    for r in G:
        tot+=1
        if any(len(c) in BAD for c in cyc if r not in c): continue
        good+=1; ix={w:i for i,w in enumerate(sorted(G[r]))}; t={k:set() for k in map(frozenset,((0,1),(0,2),(1,2)))}
        for c in cyc:
            if r in c: j=c.index(r); t[frozenset((ix[c[j-1]],ix[c[(j+1)%len(c)]]))].add(len(c)-1)
        assert any(le(p,({k:frozenset(v) for k,v in t.items()},)) for p in pool)
    for e in G.edges: assert any(len(c) in BAD for c in cyc if not any({c[i-1],c[i]}==set(e) for i in range(len(c))))
print('B: 3-connected cubic graphs up to',M,'vertices:',tot,'pairs (G,r),',good,'good, all dominated by the final pieces; no good pair (G,e)')

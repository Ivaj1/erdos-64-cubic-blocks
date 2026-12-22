"""Cyclically 4-edge-connected cubic graphs by joining two subdivided NON-ADJACENT edges (Wormald 1979: this generates all of them from K4 and
the cube). Counts are compared with the known sequence 1,1(K33),2,5,18,84,607,6100."""
import networkx as nx, itertools, sys, warnings, multiprocessing as mp
warnings.filterwarnings('ignore')
N=int(sys.argv[1])
def key(E):
    n=max(map(max,E))+1; adj=[[] for _ in range(n)]
    for a,b in E: adj[a].append(b);adj[b].append(a)
    c=[0]*n; D=[]
    for v in range(n):
        d=[-1]*n;d[v]=0;q=[v]
        for u in q:
            for w in adj[u]:
                if d[w]<0:d[w]=d[u]+1;q.append(w)
        sig=[0]*8; sam=[0]*8
        for x in d: sig[min(x,7)]+=1
        for a,b in E:
            if d[a]==d[b]: sam[min(d[a],7)]+=1
        c[v]=hash((tuple(sig),tuple(sam)))
    for _ in range(4): c=[hash((c[v],tuple(sorted(c[w] for w in adj[v])))) for v in range(n)]
    return hash(tuple(sorted(c)))
def kids(E):
    n=max(map(max,E))+1; out={}
    for (a,b),(c,d) in itertools.combinations(E,2):
        if {a,b}&{c,d}: continue
        H=[e for e in E if e not in((a,b),(c,d))]+[(a,n),(b,n),(c,n+1),(d,n+1),(n,n+1)]
        out.setdefault(key(H),[]).append(H)
    r=[]
    for k,L in out.items():
        reps=[]
        for H in L:
            G=nx.Graph(H)
            if not any(nx.is_isomorphic(G,K) for K in reps): reps.append(G); r.append((k,H))
    return r
if __name__=='__main__':
    K4=list(nx.complete_graph(4).edges); cube=sorted(tuple(sorted(e)) for e in nx.convert_node_labels_to_integers(nx.hypercube_graph(3)).edges)
    known={4:1,6:1,8:2,10:5,12:18,14:84,16:607,18:6100}
    lev=[K4]; n=4; allg=[(4,K4)]
    with mp.Pool() as p:
        while n<N:
            seen={}
            for r in p.imap_unordered(kids,lev,chunksize=4):
                for k,H in r:
                    G=nx.Graph(H)
                    if not any(nx.is_isomorphic(G,K) for K,_ in seen.get(k,[])): seen.setdefault(k,[]).append((G,H))
            n+=2
            if n==8 and not any(nx.is_isomorphic(nx.Graph(cube),K) for v in seen.values() for K,_ in v): seen[-1]=[(None,cube)]
            lev=[H for v in seen.values() for _,H in v]; allg+=[(n,H) for H in lev]; print(n,len(lev),'known',known.get(n),flush=True); assert len(lev)==known.get(n,len(lev))
    with open('atoms_%d.txt'%N,'w') as f:
        for n,H in allg: f.write('%d %s\n'%(n,' '.join('%d-%d'%tuple(sorted(e)) for e in H)))

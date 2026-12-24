"""Stress the two-thread argument on incomplete seams, then export
a simple cycle in a cubic graph. Graphs are not assumed dyadic-free."""
from pathlib import Path
from random import Random
from itertools import product
from collections import Counter
from check_cycle import check
import json
if not __debug__: raise RuntimeError("Run with assertions enabled")
rng=Random(6432)

def cost(U,F):
    assert len(U)==len(F)+1 and all(U)
    return 2*sum(map(len,U))-sum(map(len,F))

def all_moves(A,F):
    # A is an ordered pair. Keep ordered witnesses for reconstruction.
    R={tuple(A):[tuple(A)]}
    for f in F:
        nxt={}
        for (x,y),hist in R.items():
            for s,t in product(sorted(v for u,v in f if u==x),
                               sorted(v for u,v in f if u==y)):
                if s!=t: nxt.setdefault((s,t),hist+[(s,t)])
        R=nxt
    return R

def separator(A,B,U,F):
    for hole in [None]+[(i,x) for i,u in enumerate(U) for x in sorted(u)]:
        Z=[set(A)-{x for x in A if hole==(0,x)}]
        for i,f in enumerate(F,1):
            Z.append({v for u,v in f if u in Z[-1] and hole!=(i,v)})
        if not Z[-1]&set(B): return hole,Z
    return None

def stress():
    count=Counter()
    for _ in range(800):
        h=rng.randrange(2,12)
        w=rng.randrange(5,12)
        # Four disjoint vertical paths through every level.
        U=[set(range(4))|{x for x in range(4,w) if rng.random()<.65} for _ in range(h)]
        F=[]
        for a,b in zip(U,U[1:]):
            f={(i,i) for i in a&b}
            aa=sorted(a); bb=sorted(b)
            rng.shuffle(aa); rng.shuffle(bb)
            f|={(x,y) for x,y in zip(aa,bb) if rng.random()<.75}
            assert max(Counter(x for x,y in f).values())<=2
            assert max(Counter(y for x,y in f).values())<=2
            F.append(f)
        Q=cost(U,F)
        A=rng.sample(range(4),2)
        B=rng.sample(range(4),2)
        two=any(set(p)==set(B) for p in all_moves(A,F))
        sep=separator(A,B,U,F)
        assert two==(sep is None)
        if two:
            count["two"]+=1
            continue
        c,S=sep
        count["single" if c else "empty"]+=1
        T=[u-s for u,s in zip(U,S)]
        assert all(S) and all(T)
        both=[]
        for X in (S,T):
            both.append([{(x,y) for x,y in f if x in X[i] and y in X[i+1]}
                         for i,f in enumerate(F)])
        SC,TC=both
        cross=[len(f)-len(a)-len(b) for f,a,b in zip(F,SC,TC)]
        assert sum(cross)<=Q+4
        for i in range(h):
            for j in range(i+1,h+1):
                q=cost(U[i:j],F[i:j-1])
                assert q<=Q
                assert cost(S[i:j],SC[i:j-1])+cost(T[i:j],TC[i:j-1])==q+sum(cross[i:j-1])
                count["windows"]+=1
    print("incomplete seams",dict(count))
    assert count["empty"] and count["single"] and count["two"]

def export():
    # R(i,x)=even, L(i,x)=odd. N+1 layers, wrap only to complete cubically.
    N,w=64,6
    R=lambda i,x: 2*(i*w+x)
    L=lambda i,x: R(i,x)+1
    F=[{(x,y) for x in range(w) for y in (x,(x+(-1 if i%2 else 1))%w)}
       for i in range(N+1)]
    edges=[]
    for i,f in enumerate(F):
        edges.extend([R(i,x),L(i,x)] for x in range(w))
        edges.extend([L(i,x),R((i+1)%(N+1),y)] for x,y in sorted(f))
    graph={"n":2*w*(N+1),"edges":edges}
    pair,route=next((end,h) for end,h in all_moves((0,2),F[1:N-1]).items()
                    if set(end)=={0,1})
    a=[]; b=[]
    for i,(x,y) in enumerate(route,1):
        a.extend((R(i,x),L(i,x)))
        b.extend((R(i,y),L(i,y)))
    vertices=a+[R(N,0)]+b[::-1]+[L(0,1),R(1,1),L(0,0)]
    cert={"vertices":vertices}
    assert len(vertices)==4*N
    print(check(graph,cert))
    for p,data in [("graph",graph),("cert",cert)]:
        dst=Path(__file__).resolve().parent/"examples"/f"forks.{p}.json"
        content=json.dumps(data,separators=(",",":"))+"\n"
        if dst.exists(): assert dst.read_text()==content
        else: dst.write_text(content)
if __name__=="__main__":
    stress()
    export()
    print("OK")

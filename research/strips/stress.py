"""Small adverse tests. No enumeration here is used to prove the bound."""
from strip import (valid,labels,row,panels,split_rows,path_runs,as_graph,
                   corridor,find,reach)
from check_cycle import check
from itertools import product,combinations,permutations
from collections import Counter
from random import Random
from pathlib import Path
import json
if not __debug__: raise RuntimeError("Use normal Python")
rng=Random(640825)
counts=Counter()

def all_rows(n):
    def pairings(L):
        if not L: yield []; return
        x=L[0]
        for y in L[1:]:
            for u in pairings([v for v in L[1:] if v!=y]):
                yield [(x,y)]+u
    for k in range(2,n+1,2):
        for b in combinations(range(n),k):
            for m in pairings(b): yield row(m)

def brute(M,r,a):
    # Enumerate switch decisions independently, reject impossible moves.
    out=set()
    for flags in product((0,1),repeat=len(M)):
        x=a
        for m,c in zip(M,flags):
            if x not in m: break
            if c: x=m[x]
            if x==r: break
        else:
            out.add((x,sum(flags)%2))
    return out

def jumps(seq):
    return sum(x!=y for x,y in zip(seq,seq[1:]))

def test_active(M,exact=False):
    w=valid(M)
    P=sorted(set(M[0])&set(M[-1]))
    counts["strips"]+=1
    for r,a in permutations(P,2):
        f,h=reach(M,r,a,True)
        assert all(len(v)<2*w for v in f.values())
        if exact:
            assert set(f)==brute(M,r,a)
            counts["brute"]+=1
        for x in labels(M)-{r}:
            chain=[{j for j in (0,1) if (x,j) in d} for m,d in zip(M,h) if x in m]
            assert all(u<=v for u,v in zip(chain,chain[1:]))
        for m,d in zip(M,h):
            for x,y in m.items():
                if r not in (x,y):
                    assert all(((x,q) in d)==((y,1-q) in d) for q in (0,1))
        for b in set(P)-{r,a}:
            t=panels(M,r,a,b)
            if t is None:
                assert (b,0) in f
                continue
            counts["blocked"]+=1
            hist,g,L,R=t
            assert L<=R
            vtot=0
            for i,j,k in ((0,L,1),(R,len(M),2)):
                if i==j: continue
                A,B=split_rows(M[i:j],g[i:j],r,k)
                for lo,hi in ((A,B),(B,A)):
                    assert all(lo)
                    assert all(r in p or r in q for p,q in zip(lo,hi))
                    assert all((a in p) != (b in p) for p in lo)
                    assert all(p[y]==x and m[x]==y for p,m in zip(lo,M[i:j]) for x,y in p.items())
                    assert path_runs([{x:0 for x in p if x!=r} for p in lo])==len(labels(lo)-{r})
                v=u=z=0
                for p,q,D,E in zip(A,A[1:],M[i:j],M[i+1:j]):
                    zz=int((r in p)!=(r in q))
                    uu=len(set(D)^set(E))
                    vv=len(((set(p)^set(q))&set(D)&set(E))-{r})
                    assert 2*zz<=uu+2*vv
                    u+=uu; v+=vv; z+=zz
                assert path_runs(A)+path_runs(B)<=w+v+z
                assert 2*z<=u+2*v
                vtot+=v
                counts["cuts"]+=1
                counts["root_changes"]+=z
            assert vtot<=2*(w-1)
            if L==R: continue
            counts["single_cases"]+=1
            colour={}
            req=[]
            out=[]
            for i in range(L,R):
                m=M[i]
                assert g[i][a]==g[i][b]==1
                p={x:m[x] for x in g[i] if g[i][x]==1}
                for x in p:
                    c=1 if (x,0) in hist[i] else -1
                    assert colour.setdefault(x,c)==c
                d=sum(colour[x] for x in p)
                assert d in (-1,0,1) and bool(d)==(m[r] in p)
                if d: p[r]=m[r]
                req.append(-d)
                for x,y in p.items():
                    assert p[y]==x and colour.get(x,-d)==-colour.get(y,-d)
                out.append(p)
            assert jumps(req)<=2*(w-1)
            assert path_runs(out)<=w+jumps(req)
            counts["single_changes"]+=jumps(req)

def random_row(active):
    L=list(active)
    rng.shuffle(L)
    return row(zip(L[::2],L[1::2]))

def examples():
    # This three-level strip forces odd parity from label 1 to 2 off label 0.
    M=[row(m) for m in [[(0,1),(2,3)],[(0,3),(1,2)],[(0,2),(1,3)]]]
    assert brute(M[1:2],0,1)=={(1,0),(2,1)}
    # Stronger: for arbitrarily long interiors, no square and no even route.
    # r=0 always paired in {3,4,5} except at endpoints. 1 and 2 lie in
    # opposite colour classes on the four other labels {1,2,7,8}.
    from_long=odd_long(101)
    assert all(p[x]!=q[x] for p,q in zip(from_long,from_long[1:]) for x in p)
    f,h=reach(from_long[1:-1],0,1,True)
    assert (2,1) in f and (2,0) not in f
    # Scaled example uses a different family.
    M=[row((x,4+(x+i%2)%4) for x in range(4)) for i in range(504)]
    assert all(u[x]!=v[x] for u,v in zip(M,M[1:]+M[:1]) for x in u)
    c=corridor(M,0,9)
    assert c==find(M)
    g,num=as_graph(M,True)
    cert={"vertices":[num[v] for v in c]}
    assert len(c)==1024
    print(check(g,cert))
    bad=cert["vertices"].copy()
    bad[-1]=bad[0]
    for fail in [bad,cert["vertices"][:-1],cert["vertices"][:8]]:
        try: check(g,{"vertices":fail})
        except AssertionError: pass
        else: raise AssertionError("negative control accepted")
    root=Path(__file__).resolve().parent/"examples"
    for p,data in [("graph",g),("cert",cert)]:
        target=root/f"corridor.{p}.json"
        content=json.dumps(data,separators=(",",":"))+"\n"
        if target.exists(): assert content==target.read_text()
        else: target.write_text(content)

def odd_long(h):
    # Two disjoint groups inside. The two outer matchings break the colouring.
    X=row([(1,2),(7,8),(0,3),(4,5)])
    Y=row([(1,8),(7,2),(0,4),(3,5)])
    A=row([(0,1),(2,3),(4,7),(5,8)])
    B=row([(0,2),(1,3),(4,8),(5,7)])
    return [A]+[[X,Y][j%2] for j in range(h)]+[B]

def main():
    for n,h in [(4,4),(5,3)]:
        before=counts.copy()
        for M in product(list(all_rows(n)),repeat=h):
            if path_runs(M)!=len(labels(M)): continue
            test_active(M,True)
        print(f"labels <= {n}, levels {h}",dict(counts-before))
    before=counts.copy()
    for _ in range(240):
        h=rng.randrange(4,18)
        L=[set(range(4)) for _ in range(h)]
        for x in range(4,16,2):
            a=rng.randrange(h)
            for i in range(a,rng.randrange(a+1,h+1)): L[i]|={x,x+1}
        test_active([random_row(a) for a in L])
    print("random variable lifetimes",dict(counts-before))
    assert counts["root_changes"] and counts["single_changes"]
    examples()
    print("OK")
if __name__=="__main__": main()

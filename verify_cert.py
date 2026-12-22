"""Checks the certificates for the block theorem (Python standard library only, a few minutes).
1. Every library graph K is unfillable: each assignment of the four path-length types to its vertices creates a cycle of length 4, 8, 16, 32 or 64.
2. Every certificate line is a simple cubic graph H with library graphs embedded in H, and no vertex lies in all of the embedded copies.
   So for each vertex r some copy lies in H-r, and H has no assignment without a bad cycle avoiding r (hence none for an edge e at r, and none for H).
3. The two atoms with fewer than 8 vertices, K4 and K3,3, are done directly: the type of the complement of r always contains one of the four types,
   and with a free edge there is no assignment.
4. That the list of atoms is complete is not checked here: the generator (src/gen.rs) makes the list again, and the counts are those of OEIS A175847.
Usage: python verify_cert.py library.txt cert.txt[.gz] [processes]"""
import sys,gzip,itertools,time,collections,functools,multiprocessing
BAD=sum(1<<2**k for k in range(2,7)); MASK=(1<<128)-1
def iv(a,b): return sum(1<<k for k in range(a,b+1))
# type = (S12,S02,S01): entry k belongs to the two ports other than k
BASE=[(2,2,2),(iv(2,3),)*3,(iv(4,7),iv(3,7),iv(3,7)),(iv(6,15),iv(4,15),iv(4,15))]
O3=sorted({tuple(t[p[i]] for i in range(3)) for t in BASE for p in itertools.permutations(range(3))})
O2=sorted({s for t in BASE for s in t}); O2=[s for s in O2 if not any(r!=s and r&~s==0 for r in O2)]  # sets for a vertex with two edges; only minimal ones matter
@functools.lru_cache(maxsize=1<<20)
def plus(a,b):
    r=0
    while b: l=b&-b; r|=a*l; b^=l
    return r&MASK
def adjacency(edges):
    nb=collections.defaultdict(list)
    for a,b in edges: assert a!=b and b not in nb[a]; nb[a].append(b); nb[b].append(a)
    return dict(nb)
def paths(nb,on,t,x,f):
    "for x: sums of the vertex numbers on cycles through x inside `on`, x itself not counted, by the port of x that is not used"
    c=[0,0,0]; ends=[y for y in nb[x] if y in on and (x,y)!=f and (y,x)!=f]
    if len(ends)<2: return c
    vis={x}
    def go(u,p,s,first):
        N=nb[u]; ip=N.index(p)
        for i,w in enumerate(N):
            if i==ip or w in vis and w!=x or (u,w)==f or (w,u)==f: continue
            if w==x: c[3-nb[x].index(first)-nb[x].index(u)]|=plus(s,t[u][3-ip-i])
            elif w in on: vis.add(w); go(w,u,plus(s,t[u][3-ip-i]),first); vis.discard(w)
    for first in ends[:-1]: vis.add(first); go(first,x,1,first); vis.discard(first)  # every cycle through x uses two ends, so all but one start are enough
    return c
def fillings(nb,verts,f=None):
    "all assignments to verts without a bad cycle (f: edge that may not be used)"
    t={}; on=set()
    def go(i):
        if i==len(verts): yield dict(t); return
        x=verts[i]; c=paths(nb,on,t,x,f); on.add(x)
        for o in (O3 if len(nb[x])==3 else [(0,0,s) for s in O2]):
            if not(plus(c[0],o[0])&BAD or plus(c[1],o[1])&BAD or plus(c[2],o[2])&BAD): t[x]=o; yield from go(i+1)
        on.discard(x)
    yield from go(0)
def check_library_line(l):
    n,*e=l.split(); e=[tuple(map(int,x.split('-'))) for x in e]; nb=adjacency(e)
    assert sorted(nb)==list(range(int(n))) and all(len(v) in(2,3) for v in nb.values())
    assert next(fillings(nb,range(int(n))),None) is None,('fillable',l)
    return int(n),e
def main():
  t0=time.time()
  with multiprocessing.Pool(int(sys.argv[3]) if len(sys.argv)>3 else None) as pool: lib=pool.map(check_library_line,open(sys.argv[1]),chunksize=1)
  print('1. library:',len(lib),'graphs, all unfillable, %.0f s'%(time.time()-t0),flush=True)
  count=collections.Counter(); emb=0
  for l in (gzip.open if sys.argv[2].endswith('.gz') else open)(sys.argv[2],'rt'):
      g,*wit=l.split(); A=set(); up=g.split(',')
      for a,s in enumerate(up):
          for ch in s: b=ord(ch)-97; assert b>a and (a,b) not in A; A.add((a,b))
      n=2*len(A)//3; deg=[0]*n
      for a,b in A: deg[a]+=1; deg[b]+=1
      assert deg==[3]*n; common=set(range(n))
      for w in wit:
          i=len(w.rstrip('abcdefghijklmnopqrstuvwxyz')); m=[ord(c)-97 for c in w[i:]]; k,e=lib[int(w[:i])]
          assert len(m)==k==len(set(m)); common&=set(m); emb+=1
          for a,b in e: x,y=m[a],m[b]; assert ((x,y) if x<y else (y,x)) in A
      assert not common; count[n]+=1
  print('2. certificates:',dict(sorted(count.items())),'embedded copies',emb,'%.0f s'%(time.time()-t0),flush=True)
  for name,E in(('K4',list(itertools.combinations(range(4),2))),('K3,3',[(a,b) for a in range(3) for b in range(3,6)])):
      nb=adjacency(E); tot=0
      for r in nb:
          for t in fillings(nb,[x for x in nb if x!=r]):
              tot+=1; c=paths(nb,set(nb)-{r},t,r,None)  # type of the complement of r
              assert any(all(b[p[k]]&~c[k]==0 for k in range(3)) for b in BASE for p in itertools.permutations(range(3)))
      assert all(next(fillings(nb,list(nb),e),None) is None for e in E); print('3.',name,':',tot,'assignments away from a vertex, all contain one of the four types; none with a free edge')
  print('ALL CHECKS PASSED %.0f s'%(time.time()-t0))
if __name__=='__main__': main()

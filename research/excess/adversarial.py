"""Additional finite adversarial tests. No imports from the earlier search."""
from itertools import combinations
from collections import Counter
import sys
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
cnt=Counter()

def components(graph, remaining):
    while remaining:
        todo=[remaining.pop()]
        part=set(todo)
        while todo:
            for x in graph[todo.pop()] & remaining:
                part.add(x)
                remaining.remove(x)
                todo.append(x)
        yield part

def stress(n):
    # Every assignment absent/red/blue to increasing edges is visited unless
    # an in- or out-degree of one colour already exceeds one.
    edges=list(combinations(range(n),2))
    out=[[-1]*n for _ in range(2)]
    inc=[[-1]*n for _ in range(2)]
    ad=[set() for _ in range(n)]
    def visit(i):
        if i < len(edges):
            x,y=edges[i]
            visit(i+1)
            for c in [0,1]:
                if out[c][x]!=-1 or inc[c][y]!=-1: continue
                out[c][x]=y
                inc[c][y]=x
                ad[x].add(y)
                ad[y].add(x)
                visit(i+1)
                out[c][x]=inc[c][y]=-1
                ad[x].remove(y)
                ad[y].remove(x)
            return
        cnt['colourings']+=1
        if any(len(ad[x]&ad[y])>=2 for x,y in edges):
            cnt['with_square']+=1
            return
        cnt['square_free']+=1
        tracks=[]
        labels=[[-1]*n for c in range(2)]
        for c in [0,1]:
            for x in range(n):
                if inc[c][x]!=-1: continue
                y=x
                while y!=-1:
                    labels[c][y]=len(tracks)
                    y=out[c][y]
                tracks.append(c)
        assert len(tracks)==2*n-sum(map(len,ad))//2
        for start in range(n):
            for end in range(start+1,n+1):
                cnt['consecutive_blocks']+=1
                observed=set()
                for part in components(ad,set(range(start,end))):
                    ids=[{labels[c][x] for x in part} for c in [0,1]]
                    both=ids[0]|ids[1]
                    assert not (both&observed)
                    observed.update(both)
                    m,w=len(part),len(both)
                    e=sum(len(ad[x]&part) for x in part)//2
                    assert 2*m-w==e
                    assert m*(w-2)>=e
                    assert m<4 or w>=4
                    cnt['components']+=1
                assert len(observed)<=len(tracks)
    visit(0)

def attacks():
    # K4 minus 03. Increasing paths 0123 and 02,13 are valid.
    # Without the no-square assumption, the local numerical inequality fails.
    red={(0,1),(1,2),(2,3)}
    blue={(0,2),(1,3)}
    assert not red&blue and len(red|blue)==5
    m,w=4,3
    assert m*(w-2)<2*m-w
    # Base eight with digits 0,7,14 breaks the forbidden-band separation.
    x,y=14,7*8
    delta=y-x
    assert delta==42 and not any(3*2**k+4<=4*delta and delta+1<=2**k for k in range(2,10))
    # Reducing the buffer by one at its lower end can fail even for a dyadic S.
    # Endpoint values and pair counts only, not a graph counterexample.
    B,b,S,P=2,2,8,64
    r,doubles,singles=31,14,1
    lo,hi=2*r-doubles,2*r+singles
    delta=56
    assert 2*S+2==8*B+b and S&(S-1)==0
    assert 2*doubles+singles+b==r and 3*hi+2*b>=4*lo
    assert 3*P+4*S<=4*delta and delta+S<=P
    assert abs(delta-lo)<=4*B and hi<P
    print("Rejected: local bound with C4, base eight separation, one unit less buffer")

def cubic(t):
    m=12*t
    adj={(r,i):set() for r in range(4) for i in range(m)}
    def edge(a,b):
        assert a!=b and b not in adj[a]
        adj[a].add(b)
        adj[b].add(a)
    rungs={}
    for i in range(m):
        for r in range(4): edge((r,i),(r,(i+1)%m))
        for a,b in ([(0,1),(2,3)] if i%2==0 else [(1,2),(0,3)]):
            edge((a,i),(b,i))
            rungs.setdefault((a,b),[]).append(i)
    assert {len(a) for a in adj.values()}=={3}
    assert m&(m-1)
    for places in rungs.values():
        for i,j in combinations(places,2):
            d=j-i
            for v in [2+2*d,2+m,2+2*(m-d)]:
                assert v%4==2 and v&(v-1)
                cnt['two_rung_lengths']+=1
    loop=[(0,0),(1,0),(1,1),(2,1),(2,0),(3,0),(3,1),(0,1)]
    assert len(set(loop))==8 and all(loop[j-1] in adj[v] for j,v in enumerate(loop))
    cnt['cubic_instances']+=1

if __name__=="__main__":
    attacks()
    for n in range(1,7):
        stress(n)
        print("through n =",n,"cumulative colourings =",cnt["colourings"],flush=True)
    for t in range(1,21): cubic(t)
    for k,v in sorted(cnt.items()): print(k,v)
    print("ADDITIONAL FINITE CHECKS PASSED")

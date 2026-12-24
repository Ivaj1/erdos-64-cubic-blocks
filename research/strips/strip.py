"""Exact paths and parity in a strip. Integer labels; horizontal edges are
a matching at each nonempty layer. This module does not import the checker."""
from itertools import combinations
from collections import Counter

def row(edges):
    d={}
    for x,y in edges:
        assert type(x)==type(y)==int and x!=y and x not in d and y not in d
        d[x]=y
        d[y]=x
    assert d
    return d

def labels(M):
    return set().union(*(m.keys() for m in M))

def valid(M):
    assert M
    last={}
    for i,m in enumerate(M):
        assert m
        for x,y in m.items():
            assert x!=y and m[y]==x
            assert x not in last or last[x]==i-1
            last[x]=i
    return len(last)

def reach(rows,r,a,record=False):
    """After each visited layer a state holds a route with its actual switches."""
    latest={(a,0):()}
    hist=[]
    for i,m in enumerate(rows):
        new={}
        for (u,p),route in latest.items():
            if u in m: new[u,p]=route
        # Read exclusively from the states before crossing. Prefer waiting.
        for (u,p),route in latest.items():
            if u in m and m[u]!=r:
                new.setdefault((m[u],1-p),route+((i,m[u]),))
        latest=new
        if record: hist.append(latest)
    return latest,hist

def pocket(rows,lo,hi,a,r):
    """Zero-based half-open interval of levels."""
    first={}
    for i in range(lo,hi):
        y=rows[i][a]
        if y!=r:
            if y in first: return ((first[y],y),(i,a))
            first[y]=i
    return None

def realize(M,r,turns):
    a=M[0][r]
    vs=[(0,r),(0,a)]
    for i in range(1,len(M)):
        vs.append((i,a))
        if i in turns:
            a=turns[i]
            vs.append((i,a))
    vs.extend((i,r) for i in reversed(range(1,len(M))))
    return vs

def corridor(M,r,k):
    """Apply the proof's fixed budget to a supplied window."""
    w=valid(M)
    H=len(M)
    assert H+w==1<<k and H>=2*w*w+3
    a,b=M[0][r],M[-1][r]
    assert {a,b,r} <= set(M[0])&set(M[-1])
    end=1+2*w*w
    d,_=reach(M[end:-1],r,a)
    if (b,0) not in d: return None
    steps=d[b,0]
    assert len(steps)%2==0 and len(steps)<2*w
    turns={i+end:y for i,y in steps}
    for j in range(w-len(steps)//2):
        i=2*w*j+1
        det=pocket(M,i,i+2*w,a,r)
        if det is None:
            for t in range(i,i+2*w-1):
                if M[t][a]==M[t+1][a]==r:
                    return [(t,a),(t,r),(t+1,r),(t+1,a)]
            raise AssertionError("pigeonhole failed")
        turns.update(det)
    return realize(M,r,turns)

def find(M):
    """Search for a square and for an even middle route. May also certify a
    smaller strip. Failure here is not a certificate of nonexistence."""
    w=valid(M)
    for i in range(1,len(M)):
        for x,y in M[i].items():
            if M[i-1].get(x)==y: return [(i-1,x),(i-1,y),(i,y),(i,x)]
    for k in range((len(M)+w).bit_length()-1,1,-1):
        H=(1<<k)-w
        if H<2*w*w+3: continue
        for lo in range(len(M)-H+1):
            B=M[lo:lo+H]
            if len(labels(B))!=w: continue
            common=set(B[0]) & set(B[-1])
            for r in sorted(common):
                if B[0][r] in common and B[-1][r] in common:
                    cyc=corridor(B,r,k)
                    if cyc: return [(i+lo,x) for i,x in cyc]
    return None

def as_graph(M,wrap=False):
    pairs=[(i,x) for i,m in enumerate(M) for x in sorted(m)]
    num={v:i for i,v in enumerate(pairs)}
    es=[]
    for i,x in pairs:
        y=M[i][x]
        if x<y: es.append([num[i,x],num[i,y]])
        if (i+1,x) in num: es.append([num[i,x],num[i+1,x]])
        if wrap and i==len(M)-1: es.append([num[i,x],num[0,x]])
    return {"n":len(num),"edges":es},num

def path_runs(M):
    return sum(len(set(m)-set(M[i-1])) if i else len(m) for i,m in enumerate(M))

def panels(M,r,a,b):
    """Two cuts of the signed propagation and the common-colour middle.
    M consists of the interior levels where a route can choose to switch."""
    final,H=reach(M,r,a,True)
    if (b,0) in final: return None
    state=[{x:int((x,0) in q)+int((x,1) in q) for x in m if x!=r}
           for m,q in zip(M,H)]
    L=next((i for i,h in enumerate(state) if h[b]==1),len(M))
    F=next((i for i,h in enumerate(state) if h[a]==2),len(M))
    R=max(F,L)
    return H,state,L,R

def split_rows(M,state,r,boundary):
    zero,one=[],[]
    for m,g in zip(M,state):
        flag={x:y>=boundary for x,y in g.items()}
        flag[r]=flag[m[r]]
        zero.append({x:m[x] for x in m if not flag[x]})
        one.append({x:m[x] for x in m if flag[x]})
    return zero,one

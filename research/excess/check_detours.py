"""Standalone finite checker of cubicity, detour hypotheses, and a simple cycle."""
from pathlib import Path
import json,sys
if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def check(g,c):
    n=g["n"]
    assert type(n)==int and n>=4
    adj=[set() for _ in range(n)]
    for x,y in g["edges"]:
        assert type(x)==type(y)==int and 0<=x<n and 0<=y<n and x!=y and y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)
    assert {len(v) for v in adj}=={3}
    assert all(adj[x].isdisjoint(adj[y]) for x,y in g["edges"])
    def path(seq):
        assert all(type(x)==int and 0<=x<n for x in seq)
        assert len(seq)==len(set(seq))
        assert all(y in adj[x] for x,y in zip(seq,seq[1:]))
    def cycle(seq):
        path(seq)
        assert len(seq)>=3 and seq[0] in adj[seq[-1]]
    d=c["step"]
    assert type(d)==int and d>=1 and d&(d-1)==0
    base=c["base"]
    cycle(base)
    assert len(base)%d==0
    s=len(base)//d
    available={frozenset((x,base[i-1])) for i,x in enumerate(base)}
    used=set(base)
    for p in c["ears"]:
        path(p)
        assert len(p)==d+2
        e=frozenset((p[0],p[-1]))
        assert e in available
        available.remove(e)
        assert used.isdisjoint(p[1:-1])
        used.update(p[1:-1])
    q=len(c["ears"])
    assert s<=q+1
    z=c["cycle"]
    cycle(z)
    assert len(z)==d*(1<<(s-1).bit_length())
    return f"triangle-free cubic n={n}, D={d}, s={s}, q={q}, direct verification C{len(z)}"
if __name__=="__main__":
    root=Path(__file__).resolve().parent/"examples"
    names=sys.argv[1:] or [root/"layers.graph.json",root/"layers.cert.json"]
    print(check(*(json.loads(Path(f).read_text()) for f in names)))

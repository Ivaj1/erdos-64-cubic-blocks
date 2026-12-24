"""Direct graph certificate checker, independent of routing and layer code."""
import sys,json
from pathlib import Path
if not __debug__: raise RuntimeError("Use Python without optimization")
def check(g,c):
    n=g["n"]
    assert type(n)==int and n>=4
    adj=[set() for i in range(n)]
    for x,y in g["edges"]:
        assert type(x)==type(y)==int and 0<=x<n and 0<=y<n and x!=y
        assert y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)
    assert all(len(t)==3 for t in adj)
    vs=c["vertices"]
    assert all(type(x)==int and 0<=x<n for x in vs)
    z=len(vs)
    assert z>=4 and z&(z-1)==0 and len(set(vs))==z
    assert all(y in adj[vs[i-1]] for i,y in enumerate(vs))
    return f"Cubic simple n={n}, {3*n//2} edges, verified simple C{z} including closure."
if __name__=="__main__":
    paths=sys.argv[1:] or [Path(__file__).resolve().parent/"examples"/("corridor."+p+".json")
                           for p in ("graph","cert")]
    print(check(*(json.loads(Path(f).read_text()) for f in paths)))

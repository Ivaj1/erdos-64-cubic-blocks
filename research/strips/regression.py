"""G122, data adapted from the CC BY 4.0 source supplied with RA fangtang,
Hexagon 2612.04340v1, anc/sharp4.py. See SOURCES.md. Independent cycle checks."""
from pathlib import Path
import json
from check_cycle import check
if not __debug__: raise RuntimeError("Use normal Python")
root=Path(__file__).resolve().parent/"examples"
g=json.loads((root/"122.graph.json").read_text())
assert g["n"]==122
# The paths in the source are not used. Meet in the middle for each target.
adj=[set() for _ in range(122)]
for x,y in g["edges"]:
    adj[x].add(y); adj[y].add(x)

def exact(k):
    # For a fixed minimum vertex, group half paths by opposite vertex.
    for x in range(122):
        cache={}
        def visit(v,seq,mask):
            if len(seq)==k//2+1:
                sets=cache.setdefault(v,[])
                inner=mask ^ (1<<v) ^ (1<<x)
                for old,path in sets:
                    if not (old&inner):
                        return seq+path[-2:0:-1]
                sets.append((inner,seq))
                return None
            for w in sorted(adj[v]):
                if w<=x or mask & (1<<w): continue
                found=visit(w,seq+[w],mask|(1<<w))
                if found: return found
        path=visit(x,[x],1<<x)
        if path: return path
    return None

def main():
    for length in (4,8,16):
        assert exact(length) is None
        print("All simple half paths compared. No C"+str(length))
    vs=exact(32)
    assert vs and len(vs)==32
    print(check(g,{"vertices":vs}),vs)
    p=root/"122.cert.json"
    content=json.dumps({"vertices":vs},separators=(",",":"))+"\n"
    if p.exists(): assert p.read_text()==content
    else: p.write_text(content)
    print("OK")
if __name__=="__main__": main()

"""Construct a cubic example of the detour lemma. A separate script checks it."""
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parent
def build(D,s):
    def v(i,j): return (i%(2*s))*D + j%D
    edges=[]
    for j in range(D):
        for i in range(2*s):
            edges.append([v(i,j), v(i,j+1)])
        for i in range(1-j%2,2*s,2):
            edges.append([v(i,j),v(i+1,j)])
    r=D//2-1
    base=[]
    ears=[]
    for h in range(s):
        i=2*h
        base += [v(i,j) for j in range(r+1)]
        base += [v(i+1,j) for j in range(r,-1,-1)]
        ears.append([v(i,j) for j in range(r,D)] +
                    [v(i+1,j) for j in range(D-1,r-1,-1)])
    t=(1<<(s-1).bit_length())-s
    extra={p[0]:p[1:-1] for p in ears[:t]}
    cycle=[z for x in base for z in [x]+extra.get(x,[])]
    return {"n":2*s*D,"edges":edges},{"step":D,"base":base,"ears":ears,"cycle":cycle}
if __name__=="__main__":
    data=ROOT/"examples"
    data.mkdir(exist_ok=True)
    g,c=build(32,9)
    for name,part in [("layers.graph",g),("layers.cert",c)]:
        (data/(name+".json")).write_text(json.dumps(part,separators=(",",":"))+"\n")

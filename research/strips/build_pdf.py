"""Rebuild the note in a temporary directory. Requires pdflatex and ReportLab."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

root=Path(__file__).resolve().parent
teal,ink,muted,light=map(HexColor,("#006C69","#162E42","#627989","#E4F3F0"))

def draw(path):
    c=Canvas(str(path),pagesize=(450,117),invariant=True)
    right=427
    y=[21,45,69,93]
    x=[32+i*395/12 for i in range(13)]
    c.setFont('Times-Italic',12)
    for t,k in enumerate(['r','a','z','b']):
        c.setFillColor(ink)
        c.drawString(9,y[t]-4,k)
        c.setStrokeColor(HexColor('#B8CCD2'))
        c.setLineWidth(.75)
        c.line(x[0],y[t],right,y[t])
    c.setFont('Helvetica',8)
    c.drawCentredString(x[0],5,'0')
    c.drawCentredString(x[-1],5,'N - 1')
    # Highlight the outward path with one +2 excursion and two more switches.
    # Label z is reused only at different heights. Unused rungs are omitted.
    c.setStrokeColor(teal)
    c.setLineWidth(2.2)
    pts=[(0,0),(0,1),(2,1),(2,2),(5,2),(5,1),(7,1),(7,2),(10,2),(10,3),(12,3),(12,0),(0,0)]
    for j,((i,a),(k,b)) in enumerate(zip(pts,pts[1:])):
        c.setStrokeColor(HexColor("#AF501C") if j in (2,3,4) else teal)
        if i==k==12: c.bezier(x[i],y[a],x[i]+20,y[a]-10,x[k]+20,y[b]+10,x[k],y[b])
        else: c.line(x[i],y[a],x[k],y[b])
    c.setFillColor(ink)
    for i in range(13):
        for b in range(4): c.circle(x[i],y[b],2.35,fill=1,stroke=0)
    c.setFillColor(HexColor("#AF501C"))
    c.setFont('Helvetica-Bold',9)
    c.drawCentredString((x[2]+x[5])/2,106,'Detour (+2)')
    c.setFillColor(teal)
    c.drawCentredString((x[7]+x[10])/2,106,'Middle route')
    c.showPage()
    c.save()


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output",type=Path,default=root/"note.pdf")
    args=ap.parse_args()
    env=dict(os.environ, SOURCE_DATE_EPOCH="1798070400", FORCE_SOURCE_DATE="1")
    with TemporaryDirectory() as td:
        temp=Path(td)
        draw(temp/"figure.pdf")
        shutil.copyfile(root/"note.tex", temp/"note.tex")
        for _ in range(2):
            p=subprocess.run(["pdflatex","-no-shell-escape","-interaction=nonstopmode",
                              "-halt-on-error","note.tex"],cwd=temp,env=env,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log=p.stdout.decode(errors="replace")
            if p.returncode:
                print(log)
                raise SystemExit(p.returncode)
        for line in log.splitlines():
            if any(t in line for t in ("Overfull","Warning","Output written")):
                print(line)
        shutil.copyfile(temp/"note.pdf",args.output)

if __name__=="__main__": main()

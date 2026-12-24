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
    c=Canvas(str(path),pagesize=(445,121),invariant=True)
    for x,label in [(47,"First block"),(319,"Last block")]:
        c.setFillColor(light)
        c.roundRect(x,11,90,88,5,fill=1,stroke=0)
        c.setFont("Helvetica-Bold",9.6)
        c.setFillColor(teal)
        c.drawCentredString(x+45,106,label)
    c.setFont("Helvetica",9.6)
    c.setFillColor(muted)
    c.drawCentredString(228,106,"Intermediate blocks")
    for x in (185,231,275):
        c.setStrokeColor(HexColor("#BDD0D5"))
        c.setDash([3,3])
        c.line(x,12,x,96)
    c.setDash()
    c.setFont("Times-Italic",13)
    for y,name,a,b in [(80,"R",75,349),(30,"T",108,374)]:
        c.setFillColor(ink)
        c.drawString(2,y-5,name)
        c.setLineWidth(1)
        c.setStrokeColor(muted)
        c.line(20,y,438,y)
        c.setStrokeColor(ink)
        c.setLineWidth(2.4)
        c.line(a,y,b,y)
        for t in (29,a,151,204,253,301,b,428):
            c.circle(t,y,3.8,stroke=0,fill=1)
    for a,b in [(75,108),(349,374)]:
        c.setStrokeColor(teal)
        c.setFillColor(teal)
        c.line(a,80,b,30)
        c.circle((a+b)/2,55,3.8,stroke=0,fill=1)
        c.setFillColor(ink)
        c.circle(a,80,3.8,stroke=0,fill=1)
        c.circle(b,30,3.8,stroke=0,fill=1)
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

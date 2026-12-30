import sys
sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike02_shtuka_laver_tensor/explore')
from laver import laver
L=laver(3)
rows=[[L[p+1][q+1]-1 for q in range(8)] for p in range(8)]
def rnest(items):
    out="0"
    for it in reversed(items): out=f"({it} + {out})"
    return out
LTexp=rnest([rnest([f"x {p} * y {q} * w {rows[p][q]}" for q in range(8)]) for p in range(8)])
T0exp=rnest([rnest([f"x {p} * v {j} * w {rows[p][j]}" for j in range(4)]) for p in range(7)])
tbl="\n".join(f"  | {p}, {q} => {rows[p][q]}" for p in range(8) for q in range(8))
def lin(v,idx): return "(" + " + ".join(f"{v} {i}" for i in idx) + ")"
def diff(a,b): return f"(w {a} - w {b})"
D=[
 (lin('x',range(8)),lin('y',range(8)),"w 7"),
 ("x 7","y 3",diff(3,7)),
 ("x 7","y 2",diff(2,6)),
 ("x 7","y 1",diff(1,5)),
 ("x 7","y 0",diff(0,4)),
 (lin('x',[0,1]),lin('y',[1,5]),diff(3,7)),
 (lin('x',[3,7]),lin('y',[1,5]),diff(5,7)),
 (lin('x',[0,4]),lin('y',[0,2,4,6]),diff(5,7)),
 (lin('x',[1,3,5,7]),lin('y',[0,2,4,6]),diff(6,7)),
 ("x 2",lin('y',[0,2,4,6]),diff(3,7)),
 ("x 0",lin('y',[0,4]),diff(1,5)),
 ("x 1",lin('y',[0,4]),diff(2,6)),
 (lin('x',[3,7]),lin('y',[0,4]),diff(4,6)),
]
terms=[]
for a,b,c in D:
    terms.append(f"(fun x : Vec K 8 => {a}) (fun y : Vec K 8 => {b}) (fun w : Vec K 8 => {c})")
cp="CP.zero"
for t in reversed(terms):
    cp=f"(CP.term {t}\n      (by intro u v t; grind) (by intro u v t; grind) (by intro u v t; grind)\n      {cp})"
lean=open('laver_template.lean').read()
lean=lean.replace("@@TBL@@",tbl).replace("@@LTEXP@@",LTexp).replace("@@T0EXP@@",T0exp).replace("@@CP@@",cp)
open('LaverPart.lean','w').write(lean)

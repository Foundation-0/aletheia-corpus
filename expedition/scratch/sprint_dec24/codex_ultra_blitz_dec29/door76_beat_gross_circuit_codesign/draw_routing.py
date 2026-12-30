"""Draw the actual 360 labelled vertices and 540 couplers of each full-distance layer."""
from pathlib import Path
from math import pi,cos,sin
from xml.sax.saxutils import escape
import json

ROOT=Path(__file__).resolve().parent/'results'
NAME='180-12-12-b'
INK='#112c45'
RIM='#476782'
RUNG='#008f87'
def draw(layer, index):
    R=layer['rotation']
    n=90
    left=0 if index==1 else 1
    outer={i for i in range(4*n) if i//n in (left,2)}
    unplaced=outer.copy()
    pos={}
    for z in range(6):
        a=min(unplaced)
        rim=[a]
        while True:
            q=next(i for i in R[rim[-1]] if i in outer and (len(rim)<2 or i!=rim[-2]))
            if q==a:break
            rim.append(q)
        if len(rim)!=30:raise ValueError('rim')
        unplaced.difference_update(rim)
        for j,q in enumerate(rim):
            other,=[p for p in R[q] if p not in outer]
            angle=pi*(2*j/30-1/2)
            for i,r in [(q,344),(other,244)]:
                pos[i]=(round(408+(z%3)*768+r*cos(angle)),round(600+(z//3)*774+r*sin(angle)))
    if len(pos)!=360:raise ValueError('missing vertex')
    out=['<svg xmlns="http://www.w3.org/2000/svg" width="2352" height="1816" viewBox="0 0 2352 1816" font-family="DejaVu Sans,sans-serif">',
         f'<title>Layer {index} of the 180-data-qubit metacyclic memory B</title>',
         '<rect width="2352" height="1816" fill="#f7f9fc"/>']
    def label(x,y,s,size=26,w=400,color=INK,anchor='start'):
        out.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" fill="{color}" font-weight="{w}" font-size="{size}">{escape(s)}</text>')
    label(56,70,'Metacyclic memory B',49,700)
    label(2292,66,'ROUTING LAYER  '+str(index)+' / 2',26,700,RUNG,'end')
    label(58,124,'180 data  ·  180 ancillas  ·  540 couplers  ·  6 disjoint prisms  ·  192 faces',28)
    terms=('A₁ and A₂ on the rims     B₀ on the rungs' if index==1 else 'B₁ and B₂ on the rims     A₀ on the rungs')
    label(2292,125,terms,27,500,INK,'end')
    for i,txt in enumerate(['Left data','Right data','X checks','Z checks']):
        x=58+i*403
        label(x,190,txt,26,700)
        label(x+183,190,['0 to 89','90 to 179','180 to 269','270 to 359'][i],25)
    label(2292,189,'Numbers are global wire indices',23,400,RIM,'end')
    for i in range(6):
        x=408+i%3*768;y=600+i//3*774
        label(x,y-8,f'{index}.{i+1}',42,700,INK,'middle')
        label(x,y+35,'60 wires',25,400,RIM,'middle')
    for i,L in enumerate(R):
        for j in L:
            if i>j:continue
            x,y=pos[i];u,v=pos[j]
            color=RIM if (i in outer)==(j in outer) else RUNG
            out.append(f'<line id="e{i}-{j}" x1="{x}" y1="{y}" x2="{u}" y2="{v}" stroke="{color}" stroke-width="4"/>')
    for i,(x,y) in sorted(pos.items()):
        fill=['#e4f6f1','#dcedfa','#004f57','#263c68'][i//90]
        out.append(f'<circle id="w{i}" cx="{x}" cy="{y}" r="21" fill="{fill}" stroke="{INK}" stroke-width="1.5"/>')
        label(x,y+6,str(i),17,700,INK if i<180 else '#ffffff','middle')
    out.append('</svg>')
    (ROOT/'planar'/f'{NAME}-layer{index}.svg').write_text('\n'.join(out)+'\n')

if __name__=='__main__':
    for i,layer in enumerate(json.loads((ROOT/'planar'/(NAME+'.json')).read_bytes())['layers'],1):
        draw(layer,i)

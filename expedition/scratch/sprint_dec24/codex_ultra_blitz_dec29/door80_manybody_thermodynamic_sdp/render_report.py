"""Render the article from exact replay records. All rounding is directed."""
from fractions import Fraction as F
from pathlib import Path
import json

R=json.loads(Path('receipts.json').read_text())
Q=json.loads(Path('quotient.json').read_text())
spin=[
 ('sq0','Square','-0.669437','QMC 1997','−0.678874405'),
 ('sq1/4','Square, g = 0.25','-0.573076','iPEPS','—'),
 ('sq9/20','Square, g = 0.45','-0.508976','iPEPS','−0.521091*'),
 ('sq1/2','Square, g = 0.50','-0.4968','DMRG cylinder','−0.510813*'),
 ('sq11/20','Square, g = 0.55','-0.4863','DMRG cylinder','−0.504854*'),
 ('sq3/5','Square, g = 0.60','-0.47604','neural, 10×10','−0.505984*'),
 ('sq1','Square, g = 1','-0.69636','neural, 10×10','−0.717637*'),
 ('kg0','Kagome','-0.4386','DMRG','−0.454976'),
 ('tri0','Triangular','-0.5503','DMRG','−0.68634')]
hub=[('0','-1.621139','-1.607770','—','—'),('2','-1.1763','-1.2721','−1.221','−1.316'),
     ('4','-0.8603','-1.026','−0.913','−1.103'),('8','-0.5247','-0.766','−0.565','−0.867'),
     ('12','-0.3693','-0.6438','—','—')]
scale=10**12
def floor(x,k=scale):return F((x*k)//1,k)
def ceil(x,k=scale):return -floor(-x,k)
def decimal(x):
    y=abs(x)*scale
    if y.denominator!=1:raise ValueError(x)
    s=str(int(y)).rjust(13,'0')
    return ('−' if x<0 else '')+(s[:-12]+'.'+s[-12:]).rstrip('0').rstrip('.')
def row(*args):return '| '+' | '.join(map(str,args))+' |'
def frac(x):return str(x).replace('-','−')
def check(ok):
    if not ok:raise ValueError('rounding')
sections={}
audit=[]
S=[]
H=[]
GC=[]
K=[]
def add(label,key,a,b,ref):
    check(a<=F(R['energy'+key][0])<=F(R['energy'+key][1])<=b)
    r=F(ref)
    audit.append([key,a,b,b-a,r,r-a,a/r,*R['energy'+key][:2]])
    return [decimal(a),decimal(b),decimal(b-a),label,ref.replace('-','−'),decimal(r-a),frac(a/r)]
for key,name,ref,method,old in spin:
    l,u=map(F,R['energy'+key])
    S.append(row(name,*add(old,key,l,ceil(u),ref),method))
for U,*refs in hub:
    for i,n in enumerate(('1','7/8')):
        key=U+'@'+n
        d=F(n)
        l,u,m,g,v,prod,sea=map(F,R['energy'+key])
        if d==1:
            nu=F(int(U),2)
            a=floor(l-nu)
        else:
            nu=floor(m,scale//8)
            a=floor(g)
            check(nu<=m)
        LB=a+nu*d
        UB=ceil(u)
        check(l-LB>=0 and l-LB<F(1,10**10))
        H.append(row(U,n,*add(refs[i+2],key,LB,UB,refs[i]),'sea' if u==sea else 'tile'))
        GC.append(row(U,n,v,decimal(nu),decimal(a),decimal(UB-nu*d),decimal(LB)))
        raw=R['kernel'+key]
        x,y,t,cap=map(F,raw[:4])
        K.append(row(U,n,decimal(x),decimal(y),decimal(t),decimal(ceil(cap)),decimal(ceil(cap)-t)))
sections['SPIN']='\n'.join(S)
sections['HUB']='\n'.join(H)
sections['GC']='\n'.join(GC)
sections['RAW']='\n'.join(K)
Path('brackets.tsv').write_text('case\tLB\tUB\twidth\treference\treference_minus_LB\tLB_over_reference\tunrounded_lower\ttrial_bound\n'+
                                ''.join('\t'.join(map(str,a))+'\n' for a in audit))
A=[]
for i,tag in enumerate(['2×3 uniform','2×3 weighted','3×3 uniform','3×3 weighted','4×4 uniform','4×4 weighted','21 sites, weighted','4×6 periodic']):
    l,u,count=R['square'+str(i) if i<7 else 'periodic']
    A.append(row(tag,count,decimal(F(l)),decimal(F(u)),decimal(F(u)-F(l))))
sections['MARSHALL']='\n'.join(A)
A=[]
for line in Path('flux_receipt.txt').read_text().splitlines():
    k,lo,z,room=line.split()
    tag,d=k.split('@')
    check(F(z)-F(lo)==F(room) and F(lo)==F(R['kernel'+k][2]))
    A.append(row(tag,d,decimal(F(lo)),decimal(ceil(F(z),10**8)),decimal(ceil(F(z),10**8)-F(lo))))
check(len(A)==10)
sections['FLUX']='\n'.join(A)
A=[]
for k,(l,u) in R['motifs'][0].items():
    name={'triangle':'triangle','bowtie':'bowtie','ring':'hexagon','nine':'hexagon + three tips','seven':'centered hexagon','weighted':'weighted centered hexagon','lozenge':'diamond'}[k[:-1]]
    A.append(row('Kagome' if k[-1]=='2' else 'Triangular',name,decimal(floor(F(l))),decimal(ceil(F(u)))))
sections['SMALL']='\n'.join(A)
A=[]
blocks=[R['motifs'][1]]
for k in Q:
    l,b,t,p,rec=R[k]
    blocks.append(rec)
    z=F(l)
    upper=ceil(F(t),10**8)
    bare=ceil(F(b),10**8)
    ceiling=ceil(F(p),10**8)
    check(z<=upper and z<=ceiling and z>bare)
    A.append(row(k,decimal(bare),decimal(z),decimal(z-bare),decimal(upper-z),'('+','.join(map(str,Q[k][:3]))+')',decimal(ceiling),decimal(ceiling-z)))
sections['OBST']='\n'.join(A)
blocks.extend(v[-1] for k,v in R.items() if k.startswith('kernel'))
sections['BLOCKS']=str(sum(t[0] for t in blocks))
sections['RANK']=str(sum(t[1] for t in blocks))
sections['LARGEST']=str(max(t[2] for t in blocks))
for k,file in [('LIT','spin_sources.md'),('FERMION','hubbard_sources.md'),('LEAN','lean_receipt.txt'),('R4','R4.txt')]:
    sections[k]=Path(file).read_text().strip()
article=Path('article.md.in').read_text()
for k,v in sections.items():article=article.replace('@@'+k+'@@',v)
if '@@' in article:raise ValueError('missing section')
Path('DOOR80_MANYBODY_THERMODYNAMIC_SDP_REPORT.md').write_text(article)

# Chart coordinates are rounded only at the last integer pixel.
canvas=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1120 1080" role="img" aria-labelledby="title desc">',
        '<title id="title">Thermodynamic energy brackets</title>',
        '<desc id="desc">Intervals for nine spin cases and ten Hubbard cases. Diamonds mark literature reference energies. The two panels use different energy scales.</desc>',
        '<rect width="1120" height="1080" fill="#fcfcf9"/>',
        '<g font-family="DejaVu Sans, sans-serif">']
def text(x,y,s,size=16,color='#1e3542',weight=400,align='start'):
    canvas.append(f'<text x="{x}" y="{y}" fill="{color}" text-anchor="{align}" font-size="{size}" font-weight="{weight}">{s}</text>')
def line(x,y,u,v,c='#d3dddd',width=1):
    canvas.append(f'<path d="M{x} {y} L{u} {v}" stroke="{c}" stroke-width="{width}"/>')
def mark(x,y):
    canvas.append(f'<path d="M{x} {y-7} l7 7 -7 7 -7 -7 Z" fill="#b4491f" stroke="#ffffff" stroke-width="1"/>')
teal='#096d73'
text(40,51,'Ground-state energy per site',30,weight=700)
line(664,44,709,44,teal,5)
text(722,50,'Certified interval',16)
mark(899,44)
text(918,50,'Reference',16)
line(40,76,1080,76,'#93a7ac')
def panel(y,heading,sub,rows,labels,ticks):
    text(40,y,heading,20,weight=700)
    text(40,y+26,sub,15,'#486472')
    text(1080,y+26,'Width',15,'#486472',600,'end')
    def pos(q):return 241+round(699*(q-ticks[0])/(ticks[-1]-ticks[0]))
    for t in ticks:
        x=pos(t)
        line(x,y+48,x,y+48+38*len(rows))
        text(x,y+37,decimal(t),14,'#486472',400,'middle')
    for i,((k,a,b,span,r,*_),label) in enumerate(zip(rows,labels)):
        z=y+67+38*i
        text(40,z+6,label,16)
        u,v=pos(a),pos(b)
        line(u,z,v,z,teal,5)
        for x in (u,v):line(x,z-8,x,z+8,teal,3)
        mark(pos(r),z)
        text(1080,z+6,decimal(ceil(span,10**5)) if span>F(1,10**5) else '≤ 4 × 10⁻⁹',16,'#254552',400,'end')
panel(115,'Spin systems','Exchange units',audit[:9],['Square']+['g = '+x for x in ('0.25','0.45','0.50','0.55','0.60','1.00')]+['Kagome','Triangular'],
      [F(x,20) for x in range(-16,-7)])
line(40,530,1080,530,'#93a7ac')
panel(568,'Square Hubbard model','Hopping units',audit[9:],['U = '+u+',   n = '+d for u,*_ in hub for d in ('1','7/8')],
      [F(x,10) for x in range(-17,-1,3)])
text(40,1047,'Widths rounded upward. Free-band intervals are narrower than one pixel. Reference values have varying finite-size errors.',15,'#486472')
canvas.append('</g></svg>')
Path('brackets.svg').write_text('\n'.join(canvas)+'\n')

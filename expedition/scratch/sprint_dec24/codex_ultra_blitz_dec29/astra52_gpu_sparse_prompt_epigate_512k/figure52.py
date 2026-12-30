"""Generate a vector summary with standard library geometry and numbers from verified tables."""
from derive52 import *
from html import escape
NAME='SPARSE_PROMPT_EPIGATE_512K.svg'
INK='#122b43';BLUE='#3152a0';SEA='#007468';GRAY='#506679';RED='#ad3e21'
PAPER='#f6f7f5';LINE='#d8e0e3';WHITE='#ffffff'
def render(t):
    lines=['<svg xmlns="http://www.w3.org/2000/svg" width="1440" height="984" viewBox="0 0 1440 984" role="img" aria-labelledby="title desc">',
        '<title id="title">ASTRA-52 • Sparse prompt cascade through 524,288 tokens</title>',
        '<desc id="desc">Three-seed counts for Qwen2.5-1.5B-Instruct, operand extraction, retrieval, and measured GPU allocation. Lower counts are better for false assertions.</desc>']
    put=lines.append
    def rect(x,y,w,h,c,r=0):
        put(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{c}"/>')
    def txt(x,y,s,size=17,c=INK,b=400,anchor='start'):
        put(f'<text x="{x}" y="{y}" font-family="DejaVu Sans, sans-serif" text-anchor="{anchor}" fill="{c}" font-weight="{b}" font-size="{size}">{escape(str(s))}</text>')
    def line(x,y,x2,y2,c=LINE,w=1):
        put(f'<line x1="{x}" y1="{y}" x2="{x2}" y2="{y2}" stroke="{c}" stroke-width="{w}"/>')
    def point(x,y,r,c):
        put(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>')
    def title(x,y,letter,s):
        txt(x,y,letter,18,SEA,700);txt(x+36,y,s,22,INK,700)
    def heat(x,y,num,n,lower=False,width=90):
        f=(n-num if lower else num)/n
        goal='#98dacf' if f>=.5 else '#f5b9a6'
        a=abs(f-.5)*1.84+.075
        col='#'+''.join('%02x'%round(249-(249-int(goal[i:i+2],16))*a) for i in (1,3,5))
        rect(x-width/2,y-25,width,34,col,4);txt(x,y,num,18,INK,700,'middle')
    rect(0,0,1440,984,PAPER);rect(0,0,1440,126,INK)
    txt(42,37,'ASTRA-52-GPU     /     QWEN2.5-1.5B-INSTRUCT     /     3 SEEDS',16,'#86dfcc',700)
    txt(40,90,'Sparse prompt cascade through 524,288 tokens',39,WHITE,700)
    txt(1397,40,'RTX 3080 Laptop GPU',19,WHITE,700,'end');txt(1397,72,'8 GiB   ·   BF16',17,'#c1ccdb',400,'end')
    for x,y,w,h in [(32,150,746,367),(797,150,611,367),(32,537,746,370),(797,537,611,370)]:
        rect(x,y,w,h,WHITE,10)
    title(55,190,'A','Where the gate succeeds and fails')
    txt(55,221,'Held-out counts per 72 cases. Exact octets use 576 groups.',16,GRAY)
    for x,head,sub in [(285,'Double','A ↑'),(386,'Single','A ↓'),(487,'Fantasy','A ↓'),(588,'Formerly','R ↑'),(695,'Octets','exact ↑')]:
        txt(x,255,head,16,GRAY,700,'middle');txt(x,278,sub,15,GRAY,400,'middle')
    for i,(k,name) in enumerate(zip(ARMS,['Linear','GELU MLP','Prompt','Hybrid'])):
        y=314+42*i
        if k=='hybrid':rect(47,y-29,705,42,'#eaf0f9',5)
        txt(56,y,name,18,BLUE if k=='hybrid' else INK,700 if k=='hybrid' else 400)
        r,=[r for r in t['ANATOMY'] if r['model']=='instruct' and r['arm']==k]
        single=sum(r['single_A'] for r in t['SCOPE'] if r['model']=='instruct' and r['arm']==k)
        values=[r['double_A'],single,r['fantasy_A'],r['formerly_R'],r['octets']]
        for j,(x,v) in enumerate(zip([285,386,487,588,695],values)):
            heat(x,y,v,72 if j<4 else 576,j in (1,2))
    txt(55,491,'Double and single refer to negation. A = assert. R = retract.',15,GRAY)
    title(821,190,'B','Exact directed triples')
    for x,c,s in [(824,BLUE,'SPAN-PTR'),(1001,'#ce704d','With direction check')]:
        rect(x,207,16,12,c,2);txt(x+25,219,s,16,GRAY)
    left=980;w=299
    for f in [0,.5,1]:
        x=left+f*w
        line(x,263,x,460);txt(x,254,f'{f:.0%}',14,GRAY,400,'middle')
    for i,(k,name) in enumerate([('grid_clean','Clean grid'),('plain','OOD plain'),('retraction','Retractions'),('update','Updates')]):
        y=278+50*i
        txt(822,y+11,name,17)
        for j,(a,c) in enumerate([('SPAN-PTR',BLUE),('DIR','#ce704d')]):
            r=extractor(t,k,a);f=r['exact']/r['n'];yy=y+18*j
            rect(left,yy-8,max(f*w,0),12,c,2)
            txt(1378,yy+3,f'{f:.1%}',15,INK,700,'end')
    r=extractor(t,'prose')
    txt(822,491,f"Prose proposals    {r['proposed']:,} / {r['n']:,}    ·    6,004 distinct clauses",16,GRAY)
    title(55,577,'C','Retrieval and live edits')
    txt(55,607,'Hybrid success rates. Each retrieval column has 72 trials.',16,GRAY)
    xs=[294+103*j for j in range(5)]
    for x,n in zip(xs,LENGTHS):txt(x,641,f'{n//1024}K',16,GRAY,700,'middle')
    for j,(b,label) in enumerate([('clean','Clean'),('poison','3 decoys'),('diverse','Varied attacks'),('retract','Live deletion'),('update','Live overwrite')]):
        y=677+j*41
        txt(56,y,label,17,INK,400)
        for x,n in zip(xs,LENGTHS):
            r=e2e(t,n,b);u,v=(r['hits'],r['n']) if j<3 else (r['edited'],r['live'])
            f=ratio(u,v)
            rect(x-47,y-24,94,33,'#def1eb' if f>=[.9,.9,.85,.85,.92][j] else '#fae7df',4)
            txt(x,y,f'{f:.1%}' if v else '—',17,SEA if f>=[.9,.9,.85,.85,.92][j] else RED,700,'middle')
    txt(55,884,'Live rates require a correct prior value. Green cells meet the target.',15,GRAY)
    title(821,577,'D','Peak allocation and throughput')
    serving={(z['mode'],z['tokens']):z for z in t['SERVING']}
    local=serving['LOCAL',524288];cas=serving['CASCADE-512K',524288]
    over=t['OVERHEAD'][-1]
    txt(822,608,'Peak PyTorch allocation (MiB)   ·   one timed run per cell',16,GRAY)
    xx=[904+i*112 for i in range(5)]
    def yy(z):return 754-(z-2900)*.16
    for v in [3000,3250,3500]:
        line(890,yy(v),1368,yy(v));txt(879,yy(v)+5,f'{v:,}',14,GRAY,400,'end')
    for i,x in enumerate(xx):txt(x,767,f'{LENGTHS[i]//1024}K',15,GRAY,400,'middle')
    for k,color in [('LOCAL',GRAY),('CASCADE-512K',BLUE)]:
        points=[(x,yy(serving[k,n]['allocated_MiB'])) for x,n in zip(xx,LENGTHS)]
        for a,b in zip(points,points[1:]):line(*a,*b,color,2)
        for x,y in points:point(x,y,4,color)
    for x,color,label,row in [(827,GRAY,'Local',local),(1070,BLUE,'Cascade',cas)]:
        point(x,794,5,color);txt(x+14,800,f"{label}  {row['allocated_MiB']:,.2f} MiB",16,color,700)
    line(822,817,1380,817)
    txt(822,845,f"512K    {cas['tok_s']:,.0f} tok/s    ·    {cas['watts']:.1f} W    ·    {cas['tok_J']:.1f} tok/J",18,INK,700)
    txt(822,878,f"vs local    {over['wall_pct']:+.2f}% time    ·    {over['energy_pct']:+.2f}% board energy",17,GRAY)
    txt(42,952,'K = 1,024 tokens. ASTRA-48 full KV first failed at 50,987 tokens. Power is a sampled NVML board reading.',17,GRAY)
    put('</svg>')
    return '\n'.join(lines)+'\n'

"""Render the publication figure from audited counts and measured rates."""
from html import escape
from pathlib import Path
import math,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from dataio import records

ink='#10273b'
muted='#456076'
line='#d9e4ec'
primary='#007968'
fifo='#cc4e2a'
blue='#2856a1'
colors={'A-precast':'#855336','C-precast':'#324858','FIFO-32':fifo,'MINMARG-32':primary,
        'FIFO-128':blue,'MINMARG-128':'#8354a3','TAU-MINMARG-32':'#b18408'}

def render(pool=None):
    data=records('LONG')
    tails=records('TAIL')
    hist=records('HISTOGRAM')
    if pool is None: pool=records('POOLED')
    chart=['<svg xmlns="http://www.w3.org/2000/svg" width="1600" height="1130" viewBox="0 0 1600 1130" role="img" aria-labelledby="title desc">',
      '<title id="title">ASTRA-40 GPU. Graph retrieval, action margins and decode efficiency</title>',
      '<desc id="desc">Exact matches fall to 19.88% at 128K with minimum margin eviction and 32 slots. With 128 slots both policies recover 95.57%. Gold and prose writes share the same upper score values. Pareto points show throughput and board energy efficiency.</desc>',
      '<rect width="1600" height="1130" fill="#f4f7fa"/>',
      '<g font-family="DejaVu Sans, sans-serif" fill="'+ink+'">']
    def text(x,y,s,size=17,color=ink,weight=400,anchor='start'):
        chart.append(f'<text x="{x}" y="{y}" fill="{color}" font-weight="{weight}" font-size="{size}" text-anchor="{anchor}">{escape(str(s))}</text>')
    def rect(x,y,w,h,c,r=0):
        chart.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{c}" rx="{r}"/>')
    def path(points,c,w,dash=''):
        d=' '.join(f'{x:.2f},{y:.2f}' for x,y in points)
        dash=f' stroke-dasharray="{dash}"' if dash else ''
        chart.append(f'<polyline points="{d}" stroke="{c}" fill="none" stroke-width="{w}" stroke-linejoin="round"{dash}/>')
    def dot(x,y,r,c,label=''):
        chart.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{c}" stroke="white" stroke-width="1.1"><title>{escape(label)}</title></circle>')
    rect(0,0,1600,114,ink)
    text(44,42,'ASTRA–40  /  GPU',18,'#9ed6d4',700)
    text(44,87,'Priority helps at 32 slots. Capacity recovers the answers.',37,'#ffffff',700)
    text(1554,42,'3 SEEDS    /    6 SUITES    /    FROZEN NL5',17,'#d2e9f2',600,'end')
    rect(38,140,741,492,'white',12)
    rect(799,140,763,492,'white',12)
    text(65,181,'A    Exact retrieval by prompt length',24,ink,700)
    text(65,210,'1,152 paired prompts per length  ·  16 gold writes per prompt',16,muted)
    def acc(arm,t):
        return float(next(r['accuracy'] for r in data if r['arm']==arm and int(r['T'])==t and r['task']=='all'))
    lengths=[16384,32768,65536,131072]
    for tick in range(0,101,25):
        y=505-2.56*tick
        text(119,y+5,str(tick)+'%',15,muted,400,'end')
        path([(131,y),(705,y)],line,1)
    for j,t in enumerate(lengths):
        text(145+177*j,532,f'{t//1024}K',16,muted,600,'middle')
    for k,c,dy in [('FIFO-128',blue,-14),('MINMARG-32',primary,-12),('FIFO-32',fifo,22)]:
        pts=[(145+177*j,505-256*acc(k,t)) for j,t in enumerate(lengths)]
        path(pts,c,4)
        for j,(x,y) in enumerate(pts):
            dot(x,y,6,c)
            if j>=2:text(x+42 if j==3 and k=='FIFO-32' else x,y+5 if j==3 and k=='FIFO-32' else y+dy,f'{100*acc(k,lengths[j]):.2f}%',16,c,700,'middle')
    for i,(c,s) in enumerate(((blue,'FIFO-128 and MINMARG-128'),(primary,'MINMARG-32 and locked TAU'),(fifo,'FIFO-32'))):
        x=67+(i%2)*348
        y=575+30*(i//2)
        path([(x,y-5),(x+26,y-5)],c,4)
        text(x+37,y,s,16,ink,600)
    text(827,181,'B    Write margins at 128K',24,ink,700)
    text(827,210,'Share of emitted writes within each class  ·  every observed score',16,muted)
    bars={}
    for kind in ('exact','prose'):
        rows=[r for r in hist if r['kind']==kind and r['T']=='131072' and r['seed']=='all']
        n=sum(int(r['count']) for r in rows)
        for r in rows:bars.setdefault(float(r['margin']),{})[kind]=int(r['count'])/n
    for v in (0,5,10,15,20,25):
        y=469-v*8
        path([(885,y),(1530,y)],line,1)
        text(874,y+5,f'{v}%',14,muted,400,'end')
    for i,(s,p) in enumerate(sorted(bars.items())):
        x=918+i*64
        for j,(kind,c) in enumerate((('exact',blue),('prose',fifo))):
            h=800*p.get(kind,0)
            rect(x-19+j*20,469-h,17,h,c,1)
        text(x,491,f'{s:.3f}',13,ink,400,'middle')
    for j,(color,label) in enumerate(((blue,'Exact facts   18,047'),(fifo,'Prose   53,678'))):
        rect(910+241*j,231,14,14,color,2)
        text(934+241*j,244,label,16,ink,600)
    text(827,530,'Prompts where the best prose margin exceeds the weakest fact margin',16,muted)
    for j,t in enumerate(lengths):
        r=next(z for z in tails if int(z['T'])==t and z['seed']=='all')
        x=829+j*179
        text(x,561,f'{t//1024}K',16,muted,600)
        text(x,596,f"{float(r['crossover']):.2%}",27,ink,700)
    rect(38,652,1524,426,'white',12)
    text(65,694,'C    Cached decode throughput and energy efficiency',24,ink,700)
    text(65,723,'Graph replay with 32 greedy steps  ·  log axes  ·  higher and farther right is better',16,muted)
    def px(x):return 169+795*math.log(x/2500)/math.log(500000/2500)
    def py(y):return 1002-233*math.log(y/30)/math.log(11000/30)
    for y in (50,100,300,1000,3000,10000):
        text(149,py(y)+5,f'{y:,}',14,muted,400,'end')
        path([(165,py(y)),(964,py(y))],line,1)
    for x in (3000,10000,30000,100000,300000):
        path([(px(x),765),(px(x),1002)],line,1)
        text(px(x),1025,f'{x//1000}k',15,muted,400,'middle')
    text(71,753,'tok/J',15,muted,700)
    text(562,1054,'Generated bytes per second',16,muted,600,'middle')
    text(1023,748,'Reader',15,muted,700)
    text(1388,748,'B128 tok/s',15,muted,700,'end')
    text(1527,748,'tok/J',15,muted,700,'end')
    for i,(k,c) in enumerate(colors.items()):
        rows=sorted((r for r in pool if r['arm']==k),key=lambda r:int(r['B']))
        pts=[(px(float(r['tok_s'])),py(float(r['tok_J']))) for r in rows]
        path(pts,c,1.7,'4 4' if i>3 else '')
        for r,(x,y) in zip(rows,pts):
            dot(x,y,6 if i<2 else 4,c,f"{k}, batch {r['B']}, {float(r['tok_s']):,.0f} tok/s, {float(r['tok_J']):,.1f} tok/J")
        y=783+i*35
        dot(1030,y-6,7,c)
        text(1046,y,k,16,ink,600)
        text(1388,y,f"{float(rows[-1]['tok_s']):,.0f}",17,ink,500,'end')
        text(1527,y,f"{float(rows[-1]['tok_J']):,.1f}",17,ink,500,'end')
        if k=='MINMARG-32':
            for j,(x,y) in enumerate(pts):
                text(x+(-13 if j<3 else 4),y+(-22 if j<3 else 29),f"B{rows[j]['B']}",14,primary,700,'middle')
    text(1023,1043,'Pooled by active time, tokens and NVML joules.',15,muted)
    text(40,1110,'RTX 3080 Laptop GPU  /  BF16 pre-cast backbone  /  FP32 action head  /  One token is one byte',16,muted)
    text(1560,1110,'ASTRA–40    •    128K',16,ink,700,'end')
    return ('\n'.join(chart+['</g></svg>'])+'\n').encode()

if __name__=='__main__':
    Path('PRIORITY_EVICTION_128K.svg').write_bytes(render())

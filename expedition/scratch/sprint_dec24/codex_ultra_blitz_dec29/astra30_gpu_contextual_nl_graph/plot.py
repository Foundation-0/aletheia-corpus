"""Accessible, self-contained SVG. True log axes and no external assets."""
from decimal import Decimal as D
from evidence import BATCHES,DEPLOY,ARMS


def svg(rows):
    width,height=1320,572
    out=[f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} {height}" width="{width}" height="{height}" role="img" aria-labelledby="title desc">',
         '<title id="title">ASTRA-30 batched serving on the RTX 3080 Laptop GPU</title>',
         '<desc id="desc">Logarithmic charts of throughput, allocated memory and tokens per board joule over five batch sizes. Exact values appear in each point title.</desc>',
         '<rect width="100%" height="100%" fill="#f6f8fa"/>',
         '<g font-family="Inter, DejaVu Sans, sans-serif" fill="#142b42">']
    def text(x,y,s,size=14,weight=400,color='#142b42',align='start'):
        out.append(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" fill="{color}" text-anchor="{align}">{s}</text>')
    def line(x,y,x2,y2,color='#d8e1e9',w=1):
        out.append(f'<path d="M{x} {y}L{x2} {y2}" stroke="{color}" stroke-width="{w}"/>')
    text(34,38,'ASTRA-30   /   RTX 3080 LAPTOP GPU',14,700,'#126b63')
    text(34,79,'Greedy decoding after an 8,192-byte prompt',28,700)
    text(35,107,'CUDA graph replay   •   32 steps per sequence   •   Three paired seeds',15,400,'#41596d')
    colors=['#ba4825','#4d59a5','#007565']
    for n,k in enumerate(ARMS):
        x=[810,990,1120][n]
        if n==1:
            for offset in range(0,31,10):
                line(x+offset,72,x+offset+6,72,colors[n],3)
        else:
            line(x,72,x+32,72,colors[n],3)
        text(x+42,77,['A  Flash','C',DEPLOY][n],15,700,colors[n])
    cols=[('tok_s','Throughput','tokens/s   ↑', [2000,5000,10000,20000,50000,100000,200000,500000]),
          ('peak_mib','Allocated memory','peak MiB   ↓',[10,20,50,100,200,500,1000,2000,5000]),
          ('energy_tok_per_j','Energy efficiency','tokens/J   ↑',[20,50,100,200,500,1000,2000,5000,10000])]
    data={(r['arm'],r['batch']):r for r in rows}
    for j,(k,title,unit,ticks) in enumerate(cols):
        left=j*430+25
        x0=left+76
        y0=224
        bottom=443
        def x(b):
            return x0+303*D(b).ln()/D(2).ln()/7
        vals=[r[k] for r in rows]
        ymin=D(min(ticks+[min(vals)])).ln()-D("0.1")
        ymax=D(max(ticks+[max(vals)])).ln()+D("0.1")
        def y(v):
            return bottom-(bottom-y0)*(D(v).ln()-ymin)/(ymax-ymin)
        out.append(f'<rect x="{left}" y="137" width="410" height="374" rx="14" fill="white" stroke="#dbe3eb"/>')
        text(left+22,171,title,20,700)
        text(left+22,195,unit,14,500,'#465f72')
        for tick in ticks:
            line(x0,y(tick),x(128),y(tick))
            label=f'{tick//1000}k' if tick>=1000 else str(tick)
            text(x0-12,y(tick)+4,label,12,400,'#465f72','end')
        for b in BATCHES:
            text(x(b),467,b,12,400,'#465f72','middle')
        text(x0+151,494,'Batch size',13,600,'#465f72','middle')
        for n,arm in enumerate(ARMS):
            pts=[(b,data[arm,b][k]) for b in BATCHES if (arm,b) in data]
            coords=' '.join(f'{x(b):.3f},{y(v):.3f}' for b,v in pts)
            dash=' stroke-dasharray="6 4"' if n==1 else ''
            out.append(f'<polyline points="{coords}" fill="none" stroke="{colors[n]}" stroke-width="3"{dash}/>')
            for b,v in pts:
                out.append(f'<circle cx="{x(b)}" cy="{y(v)}" r="4.4" fill="{colors[n]}" stroke="white" stroke-width="1.5"><title>{arm}, B={b}, {v:.4f}</title></circle>')
    text(34,547,'Both axes use log scales. Rates use pooled totals. Peak allocation is the seed mean. NVML measures board power with no idle subtraction.',13,400,'#40596e')
    out.append('</g></svg>')
    return ('\n'.join(out)+'\n').encode()

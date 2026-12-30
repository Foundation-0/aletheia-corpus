"""Generate summary CSV and log-scale memory panels from integer receipts."""
import csv
import hashlib
import json
import re
from decimal import Decimal as D, getcontext
from pathlib import Path
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT/'results'
OUT = DATA/'bench'
COLORS = ['#283b57','#b86508','#00796a','#9d3687','#1a67af','#ae342e','#59821f','#7237be','#2f899f','#844730']
getcontext().prec = 70


def rates(n,k,f):
    z = D('1.959963984540054')
    t = D(f)/n
    center = f+z*z/2
    spread = z*(n*t*(1-t)+z*z/4).sqrt()
    lo = D(0) if not f else (center-spread)/(n+z*z)
    hi = D(1) if f==n else (center+spread)/(n+z*z)
    block = [t,lo,hi]
    logical = [1-(1-x)**(D(1)/k) for x in block]
    return [f'{v:.22f}' for v in block+logical]


def record(o):
    slug = o['code']
    c = json.loads((DATA/f'codes/{slug}.json').read_bytes())
    layers = json.loads((DATA/f'schedules/{slug}.json').read_bytes())['ticks']
    row = dict(code=slug,n=c['n'],k=c['k'],d=c['d'],depth=len(layers),
               ancillas=len(c['hx'])+len(c['hz']),cnots=sum(map(len,layers)),
               cycles=o['cycles'],p=f'0.00{o["u"]}',shots=o['shots'],seed=o['seed'],
               x=o['x'],z=o['z'],both=o['both'],fail=o['fail'],osd_x=o['osd'][0],osd_z=o['osd'][1])
    row.update(zip(('block','block_lo','block_hi','equiv','equiv_lo','equiv_hi'),
                   rates(o['shots'],c['k'],o['fail'])))
    return row


def sortkey(row):
    return (not row['code'].startswith('144-12-12'),row['code'],row['cycles'],row['p'])


def paired(path,first,second):
    def load(mask):
        digits = re.sub(r'\{(\d+)\}',lambda match:'0'*int(match[1]),mask)
        return int.from_bytes(bytes.fromhex(digits),'little')

    observed = {}
    with (OUT/'outcomes.csv').open(newline='') as f:
        for row in csv.DictReader(f):
            if row['cell'].split('_')[0] in (first,second):
                observed[row['cell']] = load(row['fail_x'])|load(row['fail_z'])
    if len(observed)!=24:
        return False
    with (OUT/path).open('w',newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(['cycles','p_milli','neither','first_only','second_only','both'])
        for r in (1,3,12):
            for u in (1,2,3,5):
                a,b = [observed[f'{slug}_{r}_{u}.json'] for slug in (first,second)]
                both = (a&b).bit_count()
                writer.writerow([r,u,131072-(a|b).bit_count(),a.bit_count()-both,b.bit_count()-both,both])
    return True


def plot(rows,focus=False):
    codes = list(dict.fromkeys(o['code'] for o in rows))
    if len(codes)>len(COLORS):
        raise ValueError('palette')
    color = dict(zip(codes,COLORS))
    if focus:
        codes = ['144-12-12','180-12-12-b']
    count = len(codes)
    top = 165 + 29*((count-1)//5)
    width,height = 1440,top+878
    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" viewBox="0 0 {width} {height}">',
           '<title>Memory failure under circuit-level noise</title>',
           '<desc>Each column gives the one-cycle, three-cycle, or code-distance duration. The bottom row normalizes by the number of logical qubits. Open arrows indicate zero failures.</desc>',
           f'<rect width="{width}" height="{height}" fill="#f7f9fc"/>',
           '<g font-family="DejaVu Sans, sans-serif" fill="#182b42">']

    def label(x,y,s,size=15,anchor='start',bold='normal',color='#182b42'):
        out.append(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{bold}" text-anchor="{anchor}" fill="{color}">{escape(s)}</text>')

    def line(x,y,a,b,c='#d6e0ea',w=1):
        out.append(f'<path d="M{x} {y} L{a} {b}" stroke="{c}" stroke-width="{w}" fill="none"/>')

    heading = 'Twelve logical qubits at depth seven' if focus else 'Circuit-level depolarizing memory'
    label(32,40,heading,28,bold='bold')
    label(32,69,'131,072 shots per point. Whiskers give pointwise Wilson 95% intervals. Open downward triangles mark the upper limit for zero failures.',16)
    for i,c in enumerate(codes):
        x,y = 36+280*(i%5),99+29*(i//5)
        line(x,y,x+32,y,color[c],3)
        out.append(f'<circle cx="{x+16}" cy="{y}" r="4" fill="{color[c]}"/>')
        caption = {'144-12-12':'Gross control','144-12-12-r':'Gross rescheduled',
                   '180-12-12':'180-12-12 A','180-12-12-b':'180-12-12 B'}.get(c,c)
        label(x+43,y+6,caption,17,bold='bold',color=color[c])
    for col,title in enumerate(['1 noisy cycle','3 noisy cycles','12 noisy cycles' if focus else 'd noisy cycles per code']):
        left = 88+457*col
        right = left+390
        label((left+right)//2,top-21,title,20,'middle','bold')
        for metric,(name,min_log) in enumerate([('block',-6),('equiv',-7)]):
            y0 = top + 389*metric
            bottom = y0+304
            out.append(f'<rect x="{left}" y="{y0}" width="390" height="304" rx="4" fill="#ffffff"/>')
            for u in (1,2,3,5):
                x = left+(u-1)*78
                out.append(f'<rect x="{x+1}" y="{y0}" width="76" height="304" fill="#edf2f8" opacity="0.65"/>')
            if col==0:
                title = 'Block failure' if metric==0 else 'Equivalent per logical'
                out.append(f'<text transform="translate(24,{y0+152}) rotate(-90)" font-size="16" font-weight="bold" text-anchor="middle">{title}</text>')

            def ypos(v):
                return min(bottom,max(y0,round(y0+304*D(v).log10()/min_log,2)))

            for j in range(-min_log+1):
                y = ypos(D(10)**(-j))
                line(left,y,right,y)
                label(left-8,y+5,'1' if j==0 else f'1e-{j}',13,'end')
            for u in (1,2,3,5):
                x = left+39+(u-1)*78
                line(x,y0,x,bottom,'#e9eff5')
                label(x,bottom+23,f'.00{u}',14,'middle')
            for i,c in enumerate(codes):
                prev = None
                for o in rows:
                    cycle = [1,3,o['d']][col]
                    if o['code']!=c or o['cycles']!=cycle:
                        continue
                    u = int(o['p'][-1])
                    x = left+39+(u-1)*78+round((i-(count-1)/2)*min(11,66/max(1,count-1)),2)
                    c0 = color[c]
                    y_hi = ypos(o[name+'_hi'])
                    if not o['fail']:
                        out.append(f'<path d="M{x-3} {y_hi} h6 l-3 6 Z" stroke="{c0}" stroke-width="1.8" fill="#ffffff"/>')
                        prev = None
                        continue
                    y = ypos(o[name])
                    y_lo = ypos(o[name+'_lo'])
                    line(x,y_lo,x,y_hi,c0,1.6)
                    for yb in (y_lo,y_hi):
                        line(x-3,yb,x+3,yb,c0,1.6)
                    if prev:
                        line(*prev,x,y,c0,1.7)
                    out.append(f'<circle cx="{x}" cy="{y}" r="3.65" fill="{c0}" stroke="#ffffff" stroke-width="0.7"/>')
                    prev = x,y
    label(720,height-99,'Physical fault probability per location',18,'middle','bold')
    scope = ('Both codes have data distance twelve. Each column compares the same number of noisy extraction cycles.'
             if focus else 'The two left columns compare equal storage time in extraction cycles. The last column varies duration with code distance.')
    label(32,height-58,scope,16)
    label(32,height-30,'The equivalent rate is 1 − (1 − block failure)^(1/k). Horizontal offsets separate codes. Low whiskers are clipped at the plotted floor.',16)
    out.append('</g></svg>')
    return '\n'.join(out)+'\n'


if __name__ == '__main__':
    rows = sorted([record(json.loads(p.read_bytes())) for p in OUT.glob('*.json')],key=sortkey)
    with (OUT/'memory.csv').open('w',newline='') as f:
        w = csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator='\n')
        w.writeheader()
        w.writerows(rows)
    (OUT/'memory.svg').write_text(plot(rows))
    (OUT/'head_to_head.svg').write_text(plot(rows,True))
    files=['memory.csv','memory.svg','head_to_head.svg']
    for args in [('paired.csv','144-12-12','144-12-12-r'),('paired180.csv','180-12-12','180-12-12-b')]:
        if paired(*args):
            files.append(args[0])
    (OUT/'presentation.sha256').write_text(''.join(
        hashlib.sha256((OUT/p).read_bytes()).hexdigest()+'  '+p+'\n'
        for p in files))

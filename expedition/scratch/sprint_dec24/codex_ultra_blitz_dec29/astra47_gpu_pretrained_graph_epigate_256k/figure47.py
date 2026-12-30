"""Self-contained vector plot derived exclusively from audited CSVs."""
from pathlib import Path
import csv,math,statistics,html
def rows(name):
    with open(name+'.csv',newline='') as fp:return list(csv.DictReader(fp))
def render():
    ink='#122b40';muted='#456277';teal='#007e78';blue='#355cc2';red='#bf4e30';gray='#798999';gold='#a16a0d'
    g=['<svg xmlns="http://www.w3.org/2000/svg" width="1400" height="994" viewBox="0 0 1400 994" role="img" aria-labelledby="title desc">',
       '<title id="title">Frozen SmolLM2 and a 32-slot graph through 256K</title>',
       '<desc id="desc">Layer-wise AUROC, historical shared extraction, independent learned extraction, and CUDA peak memory. Length units differ by experiment.</desc>',
       '<rect width="1400" height="994" fill="#f4f7f9"/>','<g font-family="DejaVu Sans, sans-serif">']
    def txt(x,y,s,size=16,color=ink,w=400,align='start'):
        g.append(f'<text x="{x:.2f}" y="{y:.2f}" fill="{color}" font-size="{size}" font-weight="{w}" text-anchor="{align}">{html.escape(str(s))}</text>')
    def line(x,y,u,v,c=gray,weight=1,dash=''):
        g.append(f'<path d="M{x:.2f} {y:.2f} L{u:.2f} {v:.2f}" stroke="{c}" stroke-width="{weight}" stroke-dasharray="{dash or "none"}" fill="none"/>')
    def point(x,y,c,r=4):
        g.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{c}" stroke="white" stroke-width="1.1"/>')
    txt(42,38,'ASTRA–47   /   FROZEN TRANSFORMERS     •     RTX 3080 LAPTOP     •     THREE SEEDS',15,teal,700)
    txt(40,83,'Can a frozen language model protect graph memory?',38,ink,700)
    txt(42,117,'SmolLM2-360M   |   32 slots, 640 bytes per sequence   |   ASSERT, NON_ASSERT and RETRACT',19,muted)
    def axes(j,title,sub,xticks,xmax,yticks,fn):
        a=36+672*(j%2);b=142+395*(j//2)
        g.append(f'<rect x="{a}" y="{b}" width="656" height="378" fill="white" rx="12" stroke="#dae3eb"/>')
        txt(a+20,b+33,'ABCD'[j],20,teal,700);txt(a+52,b+33,title,20,ink,700);txt(a+20,b+59,sub,14,muted)
        l=a+70;r=a+620;bottom=b+303;top=b+113
        def X(v):return l+(r-l)*v/xmax
        def Y(v):return bottom-(v-yticks[0])*(bottom-top)/(yticks[-1]-yticks[0])
        for y in yticks:
            xy=Y(y)
            line(l,xy,r,xy,'#dfe7ee')
            txt(l-11,xy+5,fn(y),13,muted,400,'end')
        for x,s in xticks:
            txt(X(x),bottom+22,s,13,muted,400,'middle')
        def curve(points,col,dash='',dots=True):
            coords=[(X(x),Y(y)) for x,y in points]
            d=' '.join(('M' if i==0 else 'L')+f'{x:.2f} {y:.2f}' for i,(x,y) in enumerate(coords))
            g.append(f'<path d="{d}" fill="none" stroke-linejoin="round" stroke="{col}" stroke-width="2.9" stroke-dasharray="{dash or "none"}"/>')
            if dots:
                for x,y in coords:point(x,y,col)
        def legend(params):
            for off,s,c,dash in params:
                x=a+20+off
                line(x,b+85,x+23,b+85,c,3,dash);txt(x+29,b+90,s,13,ink,600)
        def note(s):txt(a+20,b+359,s,14,muted)
        return X,Y,curve,legend,note
    xs=[(i,str(i)) for i in [0,4,8,12,16,20,24,28,31]]
    X,Y,curve,legend,note=axes(0,'Where polarity separates','OOD AUROC by block, averaged over seeds and pooling methods',xs,31,[.5,.6,.7,.8,.9,1.],lambda s:f'{s:.2f}')
    v=[r for r in rows('LAYERS') if r['model']=='smol' and r['split']=='ood']
    legend([(0,'Linear',blue,''),(120,'MLP',teal,''),(230,'Target 0.92',gold,'5 4'),(398,'Locked heads',red,'')])
    line(X(0),Y(.92),X(31),Y(.92),gold,1.6,'5 4')
    for name,c in [('linear',blue),('mlp',teal)]:
        curve([(i,statistics.mean(float(r['auc']) for r in v if r['head'].endswith(name) and int(r['layer'])==i)) for i in range(32)],c,dots=False)
    for r in v:
        if int(r['selected']):point(X(int(r['layer'])),Y(float(r['auc'])),red,5)
    note('Block index 0–31. Red dots show the three validation choices.')
    lengths=[16384,65536,131072,262144]
    for j,source in [(1,'SHARED'),(2,'E2E')]:
        v=rows(source)
        X,Y,curve,legend,note=axes(j,'Shared ASTRA-44 extractor' if j==1 else 'Learned SmolLM2 extractor',
            'All-task lookup accuracy by stream length in '+('bytes' if j==1 else 'tokens'),[(i,str(t//1024)+'K') for i,t in enumerate(lengths)],3,[0,.25,.5,.75,1],lambda s:f'{100*s:.0f}%')
        old='ASTRA44' if j==1 else 'SPAN'
        lines=[('GATE','clean',blue,'','Gate, clean'),('GATE','poison',teal,'6 4','Gate, poison'),(old,'poison',red,'','Old gate, poison' if j==1 else 'Span, poison'),('FIFO','clean',gray,'3 4','FIFO, clean')]
        legend([(i*156,s,c,d) for i,(_,_,c,d,s) in enumerate(lines)])
        for m,k,c,d,s in [lines[i] for i in (3,2,0,1)]:
            points=[(i,float(next(r['accuracy'] for r in v if int(r['length'])==t and r['seed']=='0' and r['condition']==k and r['task']=='all' and r['method']==m))) for i,t in enumerate(lengths)]
            curve(points,c,d)
        note('Fixed operands and margins. Same 4,032 attacked byte prompts.' if j==1 else 'Gate, clean and gate, poison coincide at all four lengths.')
    ticks=[(i,str(2**(i+1))+'K') for i in range(8)]
    X,Y,curve,legend,note=axes(3,'Peak CUDA allocation','MiB by input tokens, logarithmic horizontal scale',ticks,7,[0,2048,4096,6144,8192],str)
    legend([(0,'Full KV',red,''),(145,'Rolling',gray,'3 4'),(284,'Local',blue,''),(415,'Local + graph',teal,'6 4')])
    for m,c,d in [('FULL',red,''),('ROLL',gray,'3 4'),('LOCAL',blue,''),('GATE',teal,'6 4')]:
        curve(sorted((math.log2(int(r['tokens'])/2048),float(r['allocated_MiB'])) for r in rows('SERVING') if r['mode']==m),c,d)
    lo,hi=rows('OOM')[-2:]
    x=math.log2(int(lo['tokens'])/2048)
    curve([(5,float(next(r['allocated_MiB'] for r in rows('SERVING') if r['mode']=='FULL' and int(r['tokens'])==65536))),(x,float(lo['allocated_MiB']))],red,'4 4')
    line(X(x),Y(0),X(x),Y(8192),red,1.2,'4 5')
    txt(X(x)-10,Y(7460)+5,'OOM at '+format(int(hi['tokens']),','),14,red,700,'end')
    note('Batch one. Graph and local-only peaks may overlap.')
    txt(42,961,'K = 1,024. The two retrieval panels use different tasks and length units. No threshold was selected on OOD data.',16,ink)
    g.append('</g></svg>')
    return '\n'.join(g)+'\n'
if __name__=='__main__':Path('PRETRAINED_GRAPH_EPIGATE_256K.svg').write_text(render())

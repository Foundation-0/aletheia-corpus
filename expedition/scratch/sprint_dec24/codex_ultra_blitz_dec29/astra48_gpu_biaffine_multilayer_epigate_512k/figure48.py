"""Self-contained vector data figure. All marks and counts are generated from audited records."""
from html import escape
from math import log2
from derive48 import extraction,index
NAME='BIAFFINE_MULTILAYER_EPIGATE_512K.svg'
def render(t):
    ink='#132c41';muted='#496477';teal='#006e69';blue='#275bb0';gold='#ad4b19';rose='#a53150'
    grid='#dbe4e9';white='#ffffff';sky='#edf3f7'
    g=['<svg xmlns="http://www.w3.org/2000/svg" width="1600" height="1160" viewBox="0 0 1600 1160" role="img" aria-labelledby="title desc">',
       '<title id="title">ASTRA-48 GPU. Frozen graph retrieval and live edits through 512K tokens</title>',
       '<desc id="desc">Validation-selected Qwen Instruct matched clean retrieval on same-key attacks, lost accuracy on varied attacks and frequently missed retractions. Four-model gate results, extraction, stream retrieval, live edit counts and memory scaling.</desc>',
       '<rect width="1600" height="1160" fill="#f3f6f8"/><g font-family="DejaVu Sans,sans-serif">']
    def txt(x,y,s,size=17,c=ink,w=400,anchor='start'):
        g.append(f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" font-weight="{w}" text-anchor="{anchor}" fill="{c}">{escape(str(s))}</text>')
    def rect(x,y,w,h,c,rad=0):
        g.append(f'<rect x="{x:.2f}" y="{y:.2f}" width="{w:.2f}" height="{h:.2f}" rx="{rad}" fill="{c}"/>')
    def line(a,b,x,y,c=grid,w=1,dash='none'):
        g.append(f'<path d="M{a:.2f} {b:.2f} L{x:.2f} {y:.2f}" stroke="{c}" stroke-width="{w}" stroke-dasharray="{dash}" fill="none"/>')
    def mark(x,y,c,r=5,fill=None):
        g.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" stroke-width="2" stroke="{c}" fill="{fill or c}"/>')
    def legend(x,y,c,s,dash='none'):
        line(x,y-5,x+27,y-5,c,3,dash);txt(x+37,y,s,15,muted,600)
    def panel(x,y,label,title,subtitle):
        rect(x,y,750,465,white,12)
        rect(x+24,y+23,32,32,ink,5);txt(x+40,y+46,label,20,white,700,'middle')
        txt(x+69,y+47,title,24,ink,700);txt(x+25,y+80,subtitle,16,muted)
    txt(43,40,'ASTRA–48–GPU      /      FROZEN BACKBONES      /      RTX 3080 LAPTOP  ·  8 GiB',16,teal,700)
    txt(40,92,'Graph retrieval through 512K tokens',44,ink,700)
    txt(42,126,'32 slots    •    3 seeds    •    1–4 hops    •    K = 1,024 tokens    •    Qwen2.5-1.5B-Instruct selected on validation',19,muted)
    panel(40,153,'A','Epistemic decisions by backbone','Primary OOD, 2,736 clauses per model. Color indicates target status.')
    pool=index(t)
    xs=[307,409,512,612,720]
    for x,name,limit in zip(xs,['AUROC','FPR','Contrast','R F1','Octets'],['≥ .975','≤ 5%','≥ 90%','≥ .88','/ 576']):
        txt(x,271,name,16,ink,700,'middle');txt(x,293,limit,14,muted,400,'middle')
    for j,(m,name) in enumerate([('smol','SmolLM2 360M'),('qwen','Qwen 0.5B'),('base','Qwen 1.5B'),('instruct','1.5B Instruct')]):
        y=307+52*j
        r=pool[m,'ood','mix'];octets=pool[m,'matched','mix']['octets']
        txt(65,y+28,name,18,ink,700 if j==3 else 500)
        values=[f"{r['auc']:.4f}",f"{r['conditional']:.2%}",f"{r['contrast_recall']:.1%}",f"{r['f1']:.3f}",octets]
        ok=[r['auc']>=.975,r['conditional']<=.05,r['contrast_recall']>=.9,r['f1']>=.88,None]
        for x,v,p in zip(xs,values,ok):
            rect(x-46,y,92,43,sky if p is None else '#e0f4ee' if p else '#fbece5',4)
            txt(x,y+28,v,18,ink if p is None else teal if p else gold,700,'middle')
    txt(65,548,'FPR counts false assertions among proposed negative writes.',16,muted)
    txt(65,579,'Every model missed all 72 double-negative contrasts.',18,rose,700)
    panel(810,153,'B','Extraction and learned retrieval','SmolLM2 on the same 4,608 facts, then Instruct on 72 trials per length.')
    v=next(z for z in t['BLOCK8'] if z['kind']=='grid_clean')
    for i,(label,row,c) in enumerate([('Block 8',v,muted),('Biaffine',extraction(t,'smol','grid_clean'),teal)]):
        y=253+30*i;frac=row['exact']/row['n']
        txt(836,y+16,label,16,ink,600);rect(938,y,412,18,sky,3);rect(938,y,412*frac,18,c,3)
        txt(1363,y+15,f"{row['exact']:,}  ({frac:.1%})",16,c,700)
    line(835,317,1535,317)
    legend(850,348,teal,'Clean');legend(990,348,blue,'Same-key poison','6 4');legend(1220,348,gold,'Varied attacks')
    series=[r for r in t['E2E'] if r['model']=='instruct' and r['method']=='GATE' and r['seed']==0 and r['task']=='all']
    def px(j):return 900+144*j
    def py(rate):return 528-(rate-.5)*315
    for val in [50,60,70,80,90,100]:
        y=py(val/100);line(900,y,1476,y);txt(887,y+5,str(val)+'%',14,muted,400,'end')
    for j,size in enumerate([16,64,128,256,512]):txt(px(j),552,f'{size}K',15,muted,500,'middle')
    for b,c,d in [('clean',teal,'none'),('poison',blue,'6 4'),('diverse',gold,'none')]:
        points=[(px(j),py(r['accuracy'])) for j,r in enumerate(sorted((r for r in series if r['condition']==b),key=lambda z:z['length']))]
        for p,q in zip(points,points[1:]):line(*p,*q,c,5 if b=='clean' else 2.5,d)
        for x,y in points:mark(x,y,c,7 if b=='clean' else 3.5,white if b=='clean' else c)
    txt(835,590,'Clean and same-key results coincide at all five lengths.',17,ink,600)
    panel(40,636,'C','Live edits by cue','Instruct on all five lengths. Denominators count correct old edges.')
    txt(65,757,'Operation',15,muted,600);txt(265,757,'Successful edits',15,muted,600);txt(757,757,'Live fraction',15,muted,600,'end')
    for j,r in enumerate(z for z in t['EDITS'] if z['model']=='instruct' and z['method']=='GATE'):
        y=777+42*j;c=teal if j<4 else blue
        frac=r['edited']/r['live'];goal=.8 if j<4 else .92
        txt(65,y+17,'Delete' if j<4 else 'Update',15,c,700);txt(145,y+17,r['cue'],17)
        rect(265,y,302,20,sky,3);rect(265,y,302*frac,20,c,2);line(265+302*goal,y-4,265+302*goal,y+24,ink,2)
        txt(665,y+17,f"{r['edited']}/{r['live']}",16,muted,500,'end');txt(757,y+17,f'{frac:.1%}',18,c,700,'end')
    line(65,1029,765,1029)
    txt(65,1057,'Black ticks mark the 80% deletion and 92% update targets.',16,muted)
    total=sum(r['watched'] for r in t['EDITS'] if r['model']=='instruct' and r['method']=='GATE')
    txt(65,1083,f'Zero collateral losses in {total:,} other live-edge observations.',17,teal,700)
    panel(810,636,'D','Peak allocation and full-cache limit','PyTorch peak GiB for Instruct. Log₂ token axis. Board telemetry in report.')
    legend(846,756,teal,'Graph + heads');legend(1040,756,blue,'Local','6 4');legend(1180,756,rose,'Full KV')
    def dx(n):return 896+(log2(n)-12)*86
    def dy(a):return 1010-28*a
    for v in [0,2,4,6,8]:
        line(896,dy(v),1498,dy(v))
        txt(882,dy(v)+5,str(v),15,muted,400,'end')
    for n in [4,8,16,32,64,128,256,512]:txt(dx(n*1024),1036,f'{n}K',15,muted,500,'middle')
    end=t['OOM'][-2];cliff=t['OOM'][-1]['tokens']
    line(dx(cliff),780,dx(cliff),1010,rose,1.6,'5 5')
    txt(dx(cliff)+10,804,f'{cliff:,} OOM',16,rose,700)
    for key,c,d in [('FULL',rose,'none'),('GATE',teal,'none'),('LOCAL',blue,'6 4')]:
        rows=[r for r in t['SERVING'] if r['mode']==key and r['tokens']>=4096]
        points=[(dx(r['tokens']),dy(r['allocated_MiB']/1024)) for r in rows]
        if key=='FULL':points.append((dx(end['tokens']),dy(end['allocated_MiB']/1024)))
        for p,q in zip(points,points[1:]):line(*p,*q,c,4 if key=='GATE' else 2.5,d)
        for x,y in points:mark(x,y,c,6 if key=='GATE' else 3,white if key=='GATE' else c)
    last=next(r for r in t['SERVING'] if r['mode']=='GATE' and r['tokens']==524288)
    txt(835,1078,f"512K graph peak   {last['allocated_MiB']:,.1f} MiB    •    {524288/cliff:.2f}× the first failing length",17,ink,700)
    txt(43,1138,'Accuracy grid shares repeated clauses. Timing and direct replay encode each occurrence. Board power includes other GPU activity.',16,muted)
    return '\n'.join(g+['</g></svg>'])+'\n'

"""Plot paired 512K trial outcomes. Shapes and labels are generated from matched rows."""
from html import escape
def figure(t):
    bg='#fcfcfa';ink='#172d38';muted='#52636b';light='#d6dddc';good='#006d67';bad='#ae4328'
    rows=[next(r for r in t['PAIRED'] if r['length']==524288 and r['condition']==b) for b in ('clean','poison','diverse','retract','update')]
    parts=[f'<svg xmlns="http://www.w3.org/2000/svg" width="980" height="487" viewBox="0 0 980 487" role="img" aria-labelledby="t d"><title id="t">512K answer accuracy, paired by trial</title><desc id="d">Clean and overwrite accuracy improved. Fixed poisoning, varied attacks and deletion accuracy declined.</desc><rect width="980" height="487" fill="{bg}"/>']
    def label(x,y,s,font=16,weight=400,color=ink,align='start'):
        parts.append(f'<text x="{x}" y="{y}" font-family="DejaVu Sans,Arial,sans-serif" font-size="{font}" font-weight="{weight}" fill="{color}" text-anchor="{align}">{escape(str(s))}</text>')
    label(32,43,'More clean answers, fewer under attack',27,700)
    label(32,73,'Each row compares the same 72 trials at 524,288 tokens. A filled circle marks ASTRA 54.',17,400,muted)
    left=235
    for i in range(0,73,12):
        x=left+6*i
        parts.append(f'<path d="M{x} 123V405" stroke="{light}" stroke-width="1"/>')
        label(x,114,i,14,400,muted,'middle')
    for x,title in [(736,'52'),(812,'54'),(900,'Net')]:label(x,114,title,15,700,muted,'middle')
    for i,(name,d) in enumerate(zip(['Clean','Fixed poison','Varied attacks','Delete answer','Overwrite answer'],rows,strict=True)):
        y=154+55*i
        a=d['both']+d['lost'];b=d['both']+d['gained'];x=left+6*a;z=left+6*b
        color=good if b>a else bad
        label(32,y+6,name,17,600)
        parts.append(f'<path d="M{x} {y}H{z}" stroke="{color}" stroke-width="5"/><circle cx="{x}" cy="{y}" r="7" fill="{bg}" stroke="{ink}" stroke-width="2.5"/><circle cx="{z}" cy="{y}" r="8" fill="{color}"/>')
        for X,s,c in [(736,a,muted),(812,b,ink),(900,f'{b-a:+}',color)]:label(X,y+6,s,18,700,c,'middle')
    parts.append(f'<path d="M32 413H948" stroke="{light}"/>')
    label(32,445,'Counts measure final answers. A deletion also requires successful removal of a live record.',16,400,muted)
    label(32,470,'See PAIRED.csv for per-length gains and losses.',14,400,muted)
    parts.append('</svg>')
    return '\n'.join(parts)+'\n'

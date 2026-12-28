from pathlib import Path
import json
r=Path('../deliverable/results')
q=json.loads((r/'experiment-lens.json').read_text())['quality']
svg=['<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="404" viewBox="0 0 1000 404" role="img" aria-labelledby="title desc">',
'<title id="title">Rank eight compared with the raw projection</title>',
'<desc id="desc">Divergence fell on every window. Both losses rose on seven of eight windows.</desc>',
'<rect width="1000" height="404" rx="14" fill="#f9faf9"/>',
'<g font-family="system-ui,sans-serif" fill="#182c38" font-size="15">']
def label(x,y,text,attrs=''):
    svg.append(f'<text x="{x}" y="{y}" {attrs}>{text}</text>')
label(24,37,'Where teacher divergence and observed loss move apart','font-weight="bold" font-size="23"')
label(24,65,'Rank eight minus raw, in thousandths of a nat per target. Each column has its own scale.')
label(24,105,'Window','font-weight="bold"')
for i in range(8):label(48,135+i*28,str(i+1))
for j,(title,field,scale) in enumerate([('Teacher KL',2,1),('Raw loss',0,6),('Fitted loss',1,5)]):
    mid=205+j*290
    label(mid-92,105,title,'font-weight="bold"')
    svg.append(f'<path d="M{mid} 113v222" stroke="#71909c" stroke-width="1"/>')
    for i,(u,v) in enumerate(zip(q['rank8']['windows'],q['raw']['windows'],strict=True)):
        val=(u[field]-v[field])*1000
        w=94*abs(val)/scale
        x=mid-w if val<0 else mid
        y=124+28*i
        colour='#08786d' if val<0 else '#b54126'
        svg.append(f'<rect x="{x:.2f}" y="{y}" width="{w:.2f}" height="13" rx="2" fill="{colour}"/>')
        label(mid+166,y+12,f'{val:+.3f}',f'fill="{colour}" text-anchor="end" font-family="monospace"')
    label(mid,353,'0','text-anchor="middle" font-size="12"')
label(24,382,'Left of zero means lower error. All eight windows contain 256 targets each.')
svg.append('</g></svg>')
(r/'windows.svg').write_text('\n'.join(svg)+'\n')

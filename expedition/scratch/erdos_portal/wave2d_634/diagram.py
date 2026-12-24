from runpy import run_path
out=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1900 580" role="img" aria-labelledby="caption">',
'<title id="caption">Five regions of the scale-seven triangle and their 245 congruent pieces after a common vertical stretch</title>',
'<rect width="1900" height="580" fill="#fbfaf6"/>']
layout=run_path('layout.py')['layout']
target,groups=layout(2,3,7)
colours=['#90c8df','#97d4bf','#f6cb77','#e99279','#b6a5dc']
def grid(p,q,r,w,h):
 def at(i,j):
  return tuple(x+(y-x)*i//w+(z-x)*j//(h or w) for x,y,z in zip(p,q,r))
 for i in range(w):
  for j in range(h or w-i):
   yield at(i,j),at(i+1,j),at(i,j+1)
   if h or i+j<w-1:yield at(i+1,j+1),at(i+1,j),at(i,j+1)
def point(p):
 x,y=p
 return f'{4*x+3*y+420} {240-3*y}'
def paths(tris):
 return ''.join('M'+'L'.join(map(point,t))+'Z' for t in tris)
for n in (0,1):
 out.append(f'<g transform="translate({55+n*950} 70)" stroke="#203345" stroke-linejoin="round">')
 for colour,group in zip(colours,groups):
  tris=[t for part in group for t in grid(*part)]
  edges=set()
  for t in tris:
   for a,b in zip(t,t[1:]+t[:1]):
    e=tuple(sorted((a,b)))
    edges.add(e)
  out.append(f'<path stroke="none" fill="{colour}" d="{paths(tris)}"/>')
  if n:
   s=''.join('M'+point(a)+'L'+point(b) for a,b in sorted(edges))
   out.append(f'<path fill="none" stroke-width="2" d="{s}"/>')
 for poly in [[(0,0),(90,-60),(150,-60),(0,40)],[(0,40),(-60,80),(-60,0),(0,0)],[(0,0),(-40,0),(-40,-60),(40,-60)],[(-60,0),(-40,0),(-40,-60),(-60,-60)],[(0,0),(90,-60),(40,-60)]]:
  out.append(f'<path d="{paths([poly])}" fill="none" stroke-width="5"/>')
 if not n:
  out.append('<g font-family="serif" font-style="italic" font-size="34" text-anchor="middle" fill="#152f3c" stroke="none">')
  for label,x,y in [('A',-16,456),('B',858,456),('C',420,-19),('O',414,211),('S',600,456),('M',153,243),('D',80,456),('Y',582,116),('L',260,222),('R',400,456)]:
   out.append(f'<text x="{x}" y="{y}">{label}</text>')
  out.append('</g>')
 out.append('</g>')
out.append('<g font-family="sans-serif" font-size="24" fill="#203345" text-anchor="middle"><text x="475" y="567">Three stacks, a grid and a scaled tile</text><text x="1425" y="567">80 + 60 + 60 + 20 + 25 = 245 tiles</text></g>')
out.append('</svg>')
print('\n'.join(out))

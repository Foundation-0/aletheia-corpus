"""Check wire positions and straight-line couplers directly in the labelled vector drawings."""
from itertools import combinations
from xml.etree import ElementTree as ET


def verify(root,name,rotation):
    def check(value):
        if not value:
            raise ValueError('routing drawing')

    def turn(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

    def disjoint(a,b,c,d):
        for dim in (0,1):
            if min(a[dim],b[dim])>max(c[dim],d[dim]) or min(c[dim],d[dim])>max(a[dim],b[dim]):
                return True
        return turn(a,b,c)*turn(a,b,d)>0 or turn(c,d,a)*turn(c,d,b)>0

    for k,layer in enumerate(rotation['layers'],1):
        doc=ET.parse(root/'planar'/(name+'-layer'+str(k)+'.svg')).getroot()
        pixels={};edges={}
        for item in doc:
            tag=item.tag.split('}')[-1]
            check('transform' not in item.attrib)
            if tag in ('text','rect','title'):
                continue
            args=item.attrib
            if tag=='circle':
                i=int(args['id'][1:])
                check(i not in pixels)
                pixels[i]=(int(args['cx']),int(args['cy']))
            else:
                check(tag=='line')
                i,j=map(int,args['id'][1:].split('-'))
                check(i<j and (i,j) not in edges)
                edges[i,j]=tuple((int(args['x'+d]),int(args['y'+d])) for d in '12')
        check(set(pixels)==set(range(360)) and len(set(pixels.values()))==360)
        check(set(edges)=={(i,j) for i,r in enumerate(layer['rotation']) for j in r if i<j})
        for (i,j),(a,b) in edges.items():
            check((a,b)==(pixels[i],pixels[j]))
            for k0,c in pixels.items():
                if k0!=i and k0!=j:
                    check(disjoint(a,b,c,c))
        for ((i,j),(a,b)),((u,v),(c,d)) in combinations(edges.items(),2):
            if i not in (u,v) and j not in (u,v):
                check(disjoint(a,b,c,d))
    return sum(x['edges'] for x in rotation['layers'])

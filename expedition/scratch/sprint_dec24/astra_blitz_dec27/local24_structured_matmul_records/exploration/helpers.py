from pathlib import Path
q=Path('deliverable/orbit.py')
s=q.read_text()
a,b=[(186,),(),(4374,9801,2538,4047,6558,2529,7287)],[(108,),(475,),(3645,5,135,756,2190)]
def show(x,d,balanced):
 s=''
 for i in range(d):
  v=(x+1)%3-1
  x=(x-(v if balanced else v%3))//3
  s='-0+'[v+1]+s
 if x:raise ValueError()
 return '"'+s+'"'
data=[]
for seq,balance in [(a,True),(b,False)]:
 data.append('[\n'+''.join('        ['+', '.join(show(x,6 if i<2 else 9,balance) for x in terms)+'],\n' for i,terms in enumerate(seq))+'    ]')
extra='''def upper_bound(source, helpers):
    total = 5
    for part, additions in zip(zip(*source), helpers):
        dim = len(part[0])
        seen = {3**i for i in range(dim)}
        want = set(map(encode, part))
        available = want | {encode(tuple("0+-".index(c) for c in text)) for text in additions}
        if not all(len(x) == dim for x in additions):
            raise ValueError("helper dimension")
        total += len(available-seen)
        while not available <= seen:
            new = {v for x, y in combinations(seen, 2) for v in adjacent(x, y)}
            if not (new & available) - seen:
                raise ValueError("unreachable reference forms")
            seen.update(new & available)
    return total


'''
s=s.replace('def audit():',extra+'def audit():').replace('    p = ((1, 1, 0)',f'''    if upper_bound(source, {data[0]}) != 52:
        raise ValueError("first upper bound")
    if upper_bound(other, {data[1]}) != 51:
        raise ValueError("second upper bound")
    p = ((1, 1, 0)''')
q.write_text(s)

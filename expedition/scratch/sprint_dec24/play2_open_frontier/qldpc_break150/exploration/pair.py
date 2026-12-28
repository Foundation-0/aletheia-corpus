exec(open('beam.py').read().split('beam(base,')[0])
buf=set()
for i,b in enumerate(sups):
 for q in range(127):
  r=bits([x//127*127+(x+q)%127 for x in b])
  for j in range(i+1):
   s=base[j]^r
   if 0<s.bit_count()<=46:
    buf.add(s)
print(len(buf),Counter(v.bit_count() for v in buf),flush=True)
beam(sorted(buf),2000,10)

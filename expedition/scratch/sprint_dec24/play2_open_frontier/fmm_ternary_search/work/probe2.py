exec(open('probe.py').read())
for a,b,c,d in product(range(-1,2),repeat=4):
 if a*d-b*c==1 and abs(a-b)<=1 and abs(c-d)<=1:
  print(a,b,c,d)

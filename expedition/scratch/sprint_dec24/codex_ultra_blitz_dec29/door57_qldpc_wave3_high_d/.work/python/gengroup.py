import sys,math
seen=set()
for filename in sys.argv[1:]:
 with open(filename) as f:
  while line:=f.readline():
   slug,p,L,mx,w,dim,bad,rounds,nmax=line.split()
   p,L,mx,w,dim=map(int,(p,L,mx,w,dim))
   tail=[f.readline()for _ in range(1+mx*2+dim)]
   if p not in (4,8,9,12,16,18,20):continue
   if p==16 and w==7 and L==8:continue
   if p==8 and w==6 and L==18:continue
   if L==8 and w==8 and p>=16 and slug not in ('104-30-8','160-44-10'):continue
   if L==8 and w==7 and p>=18 and slug!='136-34-8':continue
   for a,b,c in [(a,b,p//(a*b)) for a in (1,2) for b in range(max(2,a),6) if p%(a*b*b)==0 and b%a==0]:
    if (slug,p,a,b) in seen:continue
    seen.add((slug,p,a,b))
    print(slug+'_'+str(a)+'x'+str(b)+'x'+str(c),p,L,mx,w,dim,a,b,c,0 if dim>=6 else 2,150,0 if p**dim<2500000 else 300000)
    print(*tail,sep='',end='')

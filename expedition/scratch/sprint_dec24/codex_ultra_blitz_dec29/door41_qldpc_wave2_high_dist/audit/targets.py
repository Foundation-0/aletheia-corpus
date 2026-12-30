import csv,sys
a=[r for j in sys.argv[1:] for r in csv.DictReader(open(j)) if r['type']=='CSS']
for loc in ['any','single','bilayer']:
 for w in (4,5,6,7):
  for d in range(4,11):
   best=0; top=[]
   for y in sorted(a,key=lambda r:(int(r['n']),-int(r['k']),-int(r['d']))):
    if int(y['w'])<=w and int(y['d'])>=d and (loc=='any' or y['class'] in ('single',loc)) and int(y['k'])>best:
     if int(y['n'])>150:break
     best=int(y['k']);top.append(y['slug']+('!' if int(y['d_circ'] or 0)>=d else ''))
   if top:print(loc,w,d,' '.join(top))

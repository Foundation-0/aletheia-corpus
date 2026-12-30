import csv
db=[]
for name in ('board','pending'):
 with open('../audit/initial/'+name+'.csv') as f:
  for row in csv.DictReader(f):
   if row['type']=='CSS':
    db.append(tuple(int(row[x]) for x in ('n','k','d','w'))+(['single','bilayer','unrestricted'].index(row['class']),int(row['d_circ'] or '0')))
def score(w,d,l,c=0):
 arr=[0]*145
 for a,b,e,f,g,h in db:
  if a<=144 and e>=d and f<=w and g<=l and (h>=c or h==0):
   arr[a]=max(arr[a],b)
 for i in range(1,len(arr)):
  arr[i]=max([arr[i],arr[i-1]]+[arr[j]+arr[i-j] for j in range(1,i)])
 return arr
if __name__=='__main__':
 for w in (4,5,6,7):
  for d in range(5,11):
   for l in (0,1,2):
    a=score(w,d,l)
    print(w,d,l,' '.join('%d:%d'%(i,a[i]) for i in range(1,len(a)) if a[i]>a[i-1]))

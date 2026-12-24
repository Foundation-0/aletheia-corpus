from collections import defaultdict
bases=[(3,3),(4,5),(6,7),(7,19),(9,41),(10,31),(11,71),(16,113),(20,181),(26,443),(30,991),(38,1559),(40,1721),(48,3217),(66,3631),(70,6791),(94,6863),(102,21727)]
front={1:3,3:12,4:22,5:35,6:53,7:78,8:98}
for i in range(1,28001):
 if i not in front:continue
 for k,p in bases:front[k*i]=max(front.get(k*i,0),front[i]*p)
v=0
for i in sorted(front):
 if front[i]>v:
    a=v+1
    if i**41>(a-1)**19:print(a,front[i],i,"square",i**2<=a,"1.1",(10*i)**41<=(11**41)*((a-1)**19),"1.25",(4*i)**41<=(5**41)*((a-1)**19))
    v=front[i]
    if v>=21727*2974:break

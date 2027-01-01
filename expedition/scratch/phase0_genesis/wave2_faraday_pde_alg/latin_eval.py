from collections import Counter
import sys
data=Counter()
for line in open(sys.argv[1]):
 v=list(map(int,line.split()[:-1]))
 data[tuple(sorted(tuple(v[i:i+5]) for i in range(0,15,5)))]+=1
print(len(data))
for k,c in sorted(data.items()): print(c,k)

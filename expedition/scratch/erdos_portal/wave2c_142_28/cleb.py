from itertools import combinations
for k in (4,5,6):
 sets=[s for s in combinations(range(16),k) if not {x^y for x,y in combinations(s,2)}&{1,2,4,8,15}]
 print(len(sets))
 if k==4:four=sets
 if k==5:
    print(min(len({x^y for x in a for y in b}) for a in sets for b in four))

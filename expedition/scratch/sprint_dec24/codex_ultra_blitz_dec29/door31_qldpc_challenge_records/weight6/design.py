import itertools
for perm in itertools.permutations(range(2,7)):
 seq=[1,*perm,1]
 edges={tuple(sorted(x)) for x in zip(seq,seq[1:])}
 shifted=[{tuple(sorted(((a+i)%7,(b+i)%7))) for a,b in edges} for i in range(1,7)]
 if all(len(f&edges)==1 for f in shifted): print(seq)

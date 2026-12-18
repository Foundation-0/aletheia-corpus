from itertools import combinations
exec(open("tries.py").read().split('for k in range(int(sys.argv')[0].replace('for t,A in enumerate(types(d,k,anchor),1):','for t,A in enumerate([Z],1):'))
for Z in types(5,10,1):
 if all(sum((v&x).bit_count()%2 for x in Z)<=6 for v in range(1,32)):
    print(Z)
    if solve(5,10,1):break

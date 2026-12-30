"""Generate collision-free paired-comparison schedules for every support of a fixed split."""
from itertools import permutations, combinations
from pathlib import Path

def orders(a, b, depth):
    partitions = [(x, y) for x in combinations(range(1,depth+1),a)
                  for y in combinations(sorted(set(range(1,depth+1))-set(x)),b)]
    out = set()
    for x,y in partitions:
        for aa,bb in partitions:
            if set(x)&set(bb) or set(y)&set(aa):
                continue
            for z in permutations(bb):
                for u in permutations(aa):
                    if all((x[i]<z[j])==(y[j]<u[i]) for i in range(a) for j in range(b)):
                        for ap in permutations(range(a)):
                            for bp in permutations(range(b)):
                                p = tuple(x[i] for i in ap)+tuple(y[j] for j in bp)
                                q = tuple(u[i] for i in ap)+tuple(z[j] for j in bp)
                                if p[0] > depth+1-p[0]:
                                    continue
                                out.add(('0'*(3-a)+''.join(map(str,p)), '0'*(3-a)+''.join(map(str,q))))
    return sorted(out)

if __name__ == '__main__':
    with Path("results/sweep/orders.csv").open("w") as f:
        print("weight,depth,x,z",file=f)
        for w,d in [(5,5),(5,6),(6,7)]:
            for x,z in orders(w-3,3,d):
                print(w,d,x,z,file=f,sep=",")

import sys,collections,itertools
for f in sys.argv[1:]:
 xs=[int(t,16)for t in open(f).read().split()[1:]]
 print(f,len(xs),max(xs).bit_length(),set(x.bit_count() for x in xs),collections.Counter((x^y).bit_count() for x,y in itertools.combinations(xs,2)),flush=True)

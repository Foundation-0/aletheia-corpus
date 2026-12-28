import collections,sys
for f in sys.argv[1:]:
 xs=[int(x,16)for x in open(f).read().split()[1:]]
 print(f,len(xs),collections.Counter(tuple(sorted((x>>i&127).bit_count()for i in range(0,56,7))[-3:]) for x in xs if x>>56))

import sys,time; sys.path.insert(0,'.')
import formal as f
k=sys.argv[1]; t=time.time()
if k=="mul":
    f.LANES.clear()
    for x in f.ASYNC+f.SYNC:
        t1=time.time(); r=f.arithmetic(x); print(x,len(r),round(time.time()-t1,1),flush=True)
    print("distinct",len(f.LANES))
    for it in f.LANES.items(): print(len(it[1]), len([1 for r in f.products(it) if r[1] and r[2]]),flush=True)
elif k=="mar":
    for x in f.ASYNC:
        r,rows=f.margins(x); print([y for y in r if False in y]); [print(q) for q in rows]
elif k=="crit": print(f.critical(f.ASYNC[0]))
else:
    for g in f.control(f.ASYNC[int(k)]):
        t1=time.time()
        try: print(f.sat(*g),round(time.time()-t1,1),flush=True)
        except Exception as e: print("ERR",str(e)[-300:])
print(k,"total",round(time.time()-t,1))

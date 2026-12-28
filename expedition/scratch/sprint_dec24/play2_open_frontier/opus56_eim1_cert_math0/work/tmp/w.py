import runpy,sys,time
m=runpy.run_path(sys.argv[1])
t=time.time()
print(m['wall']((96159173517946807642, 96159173517946807643)),time.time()-t)
for c in ((96159173517946807643, 96159173517946807644),(96159173517946807641, 96159173517946807642)):
    try: print('SURVIVED',m['wall'](c))
    except Exception as e: print(type(e).__name__,e)

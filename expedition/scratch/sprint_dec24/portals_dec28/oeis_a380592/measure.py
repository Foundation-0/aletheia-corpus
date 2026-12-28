import subprocess,sys,time,resource
with open(sys.argv[1],'w') as out,open(sys.argv[2],'w') as err:
    start=time.monotonic()
    subprocess.run(sys.argv[3:],stdout=out,stderr=err,check=True)
    print(sys.argv[1],round(time.monotonic()-start,3),resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,flush=True)

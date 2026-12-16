import sys,resource,os,subprocess
resource.setrlimit(resource.RLIMIT_AS,(149000*1024,149000*1024))
r=subprocess.run(sys.argv[1:])
print('rc',r.returncode,'ru_maxrss_KiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,file=sys.stderr)
sys.exit(r.returncode)

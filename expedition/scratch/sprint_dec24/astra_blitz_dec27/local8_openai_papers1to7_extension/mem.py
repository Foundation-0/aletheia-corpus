import subprocess,resource,sys
rc=subprocess.call(sys.argv[1:])
print('maxrss KiB',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
sys.exit(rc)

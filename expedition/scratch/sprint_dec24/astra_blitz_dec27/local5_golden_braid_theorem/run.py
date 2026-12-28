import resource, sys, subprocess
r = subprocess.run(sys.argv[1:])
print('rc',r.returncode, 'peak child RSS (KiB)',resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
sys.exit(r.returncode)

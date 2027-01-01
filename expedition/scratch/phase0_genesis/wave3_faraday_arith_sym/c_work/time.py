from subprocess import run
from resource import *
import sys
rv=run(sys.argv[1:])
ru=getrusage(RUSAGE_CHILDREN)
msg=f'{ru.ru_utime+ru.ru_stime:.6f} {ru.ru_maxrss} {str(sys.argv[1:])}'
print(msg,file=sys.stderr); open('cost','a').write(msg+'\n')
sys.exit(rv.returncode)

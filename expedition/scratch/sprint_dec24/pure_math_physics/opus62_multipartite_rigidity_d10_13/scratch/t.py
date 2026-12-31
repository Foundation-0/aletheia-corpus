import time,sys
from ex4 import *
d=int(sys.argv[1]); t=time.time(); B,F=bases(d); print(d,len(F),sum(x[0]<=d for x in F),len(B),"%.1fs"%(time.time()-t))

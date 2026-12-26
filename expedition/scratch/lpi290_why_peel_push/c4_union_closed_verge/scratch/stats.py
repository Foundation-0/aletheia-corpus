import sys,time; sys.path.insert(0,'.'); sys.dont_write_bytecode=True
from bridge5_fibre_pricing import *
for tx in sys.argv[1:]:
    L=parse(tx); n=max(L).bit_length(); t=time.perf_counter(); r=solve_lp(L,n)
    print(tx,r['v'],'gen',r['generated'],'nodes',r['nodes'],'final',r['final_nodes'],'maxpool',r['maxpool'],'%.2fs'%(time.perf_counter()-t),flush=True)

import sys; sys.path.insert(0,'.'); sys.dont_write_bytecode=True
from bridge5_fibre_pricing import *
for tx in ['123,124','123,145','123,124,456','123,456,367'] if len(sys.argv)<2 else sys.argv[1:]:
    L=parse(tx); n=max(L).bit_length()
    print(tx,[(m,(r:=solve_lp(L,n,retain=m))['v'],'gen',r['generated'],'nodes',r['nodes'],'pool',r['maxpool']) for m in ('tight','all')])

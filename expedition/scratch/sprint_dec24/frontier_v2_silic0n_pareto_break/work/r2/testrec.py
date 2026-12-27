import sys, time
sys.path.insert(0,'.')
from formal import *
t=time.time()
s,goals=receiver_miter()
s=s.replace('local_result == rx_result && rx_result[32]',sys.argv[1])
script="read_verilog -sv m.sv\nhierarchy\nproc\nflatten -noscopeinfo\nopt -full\ntechmap\nopt -full\nabc -g AND\nopt -full\nsat -prove ok 1 -timeout 12 receipt\n"
log,_=yosys(script,{"m.sv":s})
print(log[-1100:],time.time()-t)

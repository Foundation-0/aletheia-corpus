import sys,os
sys.path.insert(0,'.')
import yosys_verify_asynccore as v
v.code_group=lambda n:True
m=v.synth('di_mac8',v.read_rtl())['modules']['di_mac8']
import json
with open('../work/all.json','w') as f:json.dump(m,f)

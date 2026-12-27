import sys,json;sys.path.insert(0,'.')
import yosys_verify_zeroskip as y,energy
with open('../work/energy.json','w') as f:json.dump(energy.measure(y),f)

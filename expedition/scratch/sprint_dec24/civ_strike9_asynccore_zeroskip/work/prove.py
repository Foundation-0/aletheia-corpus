import sys,json;sys.path.insert(0,'.')
import yosys_verify_zeroskip as y
print(json.dumps(y.formal(),sort_keys=True))

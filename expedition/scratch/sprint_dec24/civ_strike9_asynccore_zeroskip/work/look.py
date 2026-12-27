import sys;sys.path.insert(0,'.')
import yosys_verify_zeroskip as y, json
orig=y.yosys
def fn(*args):
 log,out=orig(*args)
 with open('../work/netnames.json','w') as f: json.dump(out['n.json']['modules'][y.DI[0]]['netnames'],f)
 return log,out
y.yosys=fn
n,an=y.synth(y.DI[0],y.read_rtl())
print(an)

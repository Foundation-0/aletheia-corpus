from fractions import Fraction as Q
from pathlib import Path
import json
base=json.loads(Path("initial.json").read_text())
new=json.loads(Path("M2ML06_08_CERT.json").read_text())
b=new["benchmark"]
for key,d in b['sums']['books'].items():
 print(key,d['population'],[str(Q(d['population'][i],20*den)) for i,den in [('uniform',6561),('sparse',8**8)]],b['strict_wins'].get(key))
def prune(d):
 if type(d) is dict:return {k:prune(v) for k,v in d.items() if k!='population'}
 if type(d) is list:return [prune(v) for v in d]
 return d
if prune(new)!=base: raise ValueError("drift")
print('initial trials unchanged')

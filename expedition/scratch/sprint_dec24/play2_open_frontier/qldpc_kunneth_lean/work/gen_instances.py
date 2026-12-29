import json
r=json.load(open('../work/p127cert.json'))
def lst(t): return "[" + ",\n   ".join("["+", ".join("none" if v is None else f"some {v}" for v in x)+"]" for x in t)+"]"
def cert(m): return "["+",\n   ".join("["+",\n    ".join(hex(v) for v in row)+"]" for row in m)+"]"
s=open('../work/Instances.template').read()
for k,v in (("@@TX@@",lst(r['H_X_tab'])),("@@TZ@@",lst(r['H_Z_tab'])),("@@CX@@",cert(r['H_X'])),("@@CZ@@",cert(r['H_Z']))): s=s.replace(k,v)
open('QldpcKunneth/Instances.lean','w').write(s)

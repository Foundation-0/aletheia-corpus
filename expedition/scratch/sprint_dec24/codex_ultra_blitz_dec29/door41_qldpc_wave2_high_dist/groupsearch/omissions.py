from pathlib import Path
import json,sys
for src in sys.argv[1:]:
 doc=json.loads(Path(src).read_text())
 for z in range(len(doc['Z'])):
  hx=doc['X'][:-1]
  hz=[r for i,r in enumerate(doc['Z']) if i!=z]
  print(Path(src).stem+'-omit'+str(z)+'.json',2*len(doc['X']),len(hx),len(hz),*(j for r in hx+hz for j in [len(r),*r]))

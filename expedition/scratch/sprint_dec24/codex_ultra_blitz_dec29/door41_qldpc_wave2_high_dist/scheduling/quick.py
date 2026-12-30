from pathlib import Path
import os,sys,json
sys.path.insert(0,os.environ['w']+'/weight5')
exec(open(os.environ["w"]+"/weight5/routing.py").read().split("if __name__")[0].replace("range(40)", "range(3)"))
for f in sys.argv[1:]:
 p=Path(f)
 out=Path(p.name)
 doc=json.loads(p.read_text())
 print(p,flush=True)
 try: route(doc)
 except ValueError:continue
 out.write_text(json.dumps(doc,indent=1)+'\n')

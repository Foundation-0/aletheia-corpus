import sys, importlib.util, json
sp=importlib.util.spec_from_file_location("t",sys.argv[1]); t=importlib.util.module_from_spec(sp); sp.loader.exec_module(t)
g=t.genuine()
for k,c in g.items(): print(k, t.CK.verdict(json.dumps(c)), len(json.dumps(c))); 
if len(sys.argv)>2:
    for k,c in g.items(): print(k, json.dumps(c))

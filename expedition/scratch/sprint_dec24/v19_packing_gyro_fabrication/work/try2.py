import sys, json, time, importlib.util
spec=importlib.util.spec_from_file_location("t",sys.argv[1]); t=importlib.util.module_from_spec(spec); spec.loader.exec_module(t)
a=time.time(); r=t.SCANS[sys.argv[2]](); print(sys.argv[2],round(time.time()-a,1),r)

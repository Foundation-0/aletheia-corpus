import importlib.util,sys,json,time
sp=importlib.util.spec_from_file_location("v","[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v18_mechanism_matching_consensus/deliverable/verify_mechanism_consensus.py");V=importlib.util.module_from_spec(sp);sp.loader.exec_module(V)
t=time.time();print(sys.argv[1],V.SCANS[sys.argv[1]](),round(time.time()-t,1))

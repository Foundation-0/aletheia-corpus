import importlib.util,sys,time,json,os,multiprocessing
sp=importlib.util.spec_from_file_location('f',os.environ['S']+'/verify_codec_faults.py');f=importlib.util.module_from_spec(sp);sys.modules['f']=f;sp.loader.exec_module(f)
nl,h=f.V.load()
for side in('encoder','decoder'):
  for n,t in f.TESTS[side]:
    a=time.time()
    try:t(nl[side]);r='ok'
    except Exception as e:
        import traceback;r=traceback.format_exc()[-500:]
    print(n,r,round(time.time()-a,2),flush=True)
with multiprocessing.get_context('fork').Pool(8) as p:
    a=time.time();f.sec_flips(nl['decoder'],p);print(round(time.time()-a,2))
    a=time.time();f.sec_pulses(nl,p);print(round(time.time()-a,2))

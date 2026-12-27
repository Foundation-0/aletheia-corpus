import importlib.util,sys,time,os,multiprocessing
sp=importlib.util.spec_from_file_location('f',os.environ['S']+'/verify_codec_faults.py');f=importlib.util.module_from_spec(sp);sys.modules['f']=f;sp.loader.exec_module(f)
nl,h=f.V.load()
if __name__=='__main__':
  with multiprocessing.get_context('fork').Pool(4) as p:
    a=time.time();f.sec_pulses(nl,p);print(round(time.time()-a,2))

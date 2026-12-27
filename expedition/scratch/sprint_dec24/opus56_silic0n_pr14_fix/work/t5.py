import importlib.util,sys,os
sp=importlib.util.spec_from_file_location('f',os.environ['S']+'/verify_codec_faults.py');f=importlib.util.module_from_spec(sp);sys.modules['f']=f;sp.loader.exec_module(f)
nl,h=f.V.load();T=[0x3C,0x91,0xA5]
g,m=f.pulse_run(nl,T,(0,1,2,3),21,None,0,0);acc=[t for k,v,t in m if k=='tok' and v];print(g,m)
for w,t in((4,-28),(4,-26),(6,-26),(7,-30)):
    g,m=f.pulse_run(nl,T,(0,1,2,3),21,w,acc[1]+t,100);print(g,m[-1],len(m))

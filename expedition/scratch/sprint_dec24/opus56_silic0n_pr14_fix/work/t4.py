import importlib.util,sys,os,multiprocessing
sp=importlib.util.spec_from_file_location('f',os.environ['S']+'/verify_codec_faults.py');f=importlib.util.module_from_spec(sp);sys.modules['f']=f;sp.loader.exec_module(f)
nl,h=f.V.load()
def job(a):
    b,o,sd=a;toks=[0x3C,b,0xA5];g,m=f.pulse_run(nl,toks,o,sd,None,0,0);up=[t for k,v,t in m if k=='cpl' and v];acc=[t for k,v,t in m if k=='tok' and v];out=[]
    for wire in range(16):
        for t0 in range(up[1]+6,acc[1]+1,2):
            for w in f.PULSES:
                g,mk=f.pulse_run(nl,toks,o,sd,wire,t0,w)
                if g!=toks and g!=toks[:len(g)] and g!=[toks[0],toks[2]]: out.append((toks,g,wire,t0-acc[1],w,mk[-1],[(k,v,t-acc[1]) for k,v,t in mk if t>up[1]-1 and k!='runt'][:14]))
    return sd,out
if __name__=='__main__':
    cs=[(b,o,sd) for sd,(b,o) in enumerate([(0x91,(0,1,2,3)),(0xCC,(3,1,0,2)),(0x00,(2,3,1,0)),(0xC6,(1,0,3,2))]*3,21)]
    with multiprocessing.get_context('fork').Pool(12) as p:
        for sd,o in p.map(job,cs,chunksize=1):
            print(sd,len(o)); [print('  ',x) for x in o[:4]]

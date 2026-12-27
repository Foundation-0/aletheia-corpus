import importlib.util,sys,os
sp=importlib.util.spec_from_file_location('f',os.environ['S']+'/verify_codec_faults.py');f=importlib.util.module_from_spec(sp);sys.modules['f']=f;sp.loader.exec_module(f)
nl,h=f.V.load();n=nl['decoder']['nets'];pp=nl['decoder']['ports']
names={'d%d'%n['cpl'][0]:'cpl','d%d'%n['tok'][0]:'tok','d%d'%n['ok'][0]:'ok','d%d'%pp['valid_o'][0]:'valid','d%d'%pp['ready_i'][0]:'ready','d%d'%pp['illegal_o'][0]:'ill','hit0':'hit','smp':'smp','end':'end'}
orig=f.V.Sim.run
def run(s,limit=10**9):
    import heapq
    while s.q:
        s.t,_,net,val=heapq.heappop(s.q);s.ev+=1
        if s.ev>limit: raise RuntimeError('x')
        old=s.v[net]
        if old==val: continue
        s.v[net]=val
        if net in names and LO<s.t<HI: print(s.t,names[net],val)
        for p,c in s.fan.get(net,()):s.evalc(c,p,old)
        if net in s.hook:s.hook[net](val)
f.V.Sim.run=run
for c in nl['decoder']['cells']:
    if n['tok'][0] in c[1].values(): print(c)
LO,HI=0,0;g,m=f.pulse_run(nl,[0x3C,0xC6,0xA5],(1,0,3,2),24,None,0,0);acc=[t for k,v,t in m if k=='tok' and v][1];cp=[t for k,v,t in m if k=='cpl' and v][1]
b=0;print(acc,cp)
LO,HI=0,10**9
print(f.pulse_run(nl,[0x3C,0xC6,0xA5],(1,0,3,2),24,0,acc-73,1)[0])

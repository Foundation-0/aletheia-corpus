import importlib.util,sys,json
sp=importlib.util.spec_from_file_location('v',sys.argv[1]+'/verify_async_vlsi_interconnect.py');v=importlib.util.module_from_spec(sp);sp.loader.exec_module(v)
nl,h=v.load(); silent=stay=0; wit=[]
for d in range(16):
  for j in range(8):
    s=v.Sim();s.init=[];D=v.inst(s,nl['decoder'],'d',v.lcg(2))
    for c in s.init:s.evalc(c,None,0)
    s.run();s.put(D['rst_n'][0],1);s.run()
    w=v.S2X8[d]|v.S2X8[9]<<8
    for i in range(16):s.put(D['wire_i'][i],w>>i&1)
    s.run();s.put(D['wire_i'][j],1-(w>>j&1));s.run()
    va,il=s.v[D['valid_o'][0]],s.v[D['illegal_o'][0]];dat=sum(s.v[n]<<b for b,n in enumerate(D['data_o']))
    if va and not il: stay+=1
    if va and not il and dat!=(d|0x90): silent+=1;wit.append((hex(d|0x90),hex(dat),j))
print('valid&!illegal',stay,'silent wrong',silent,wit[:3])
from collections import Counter
for k in('encoder','decoder'):print(k,Counter(t for t,_ in nl[k]['cells']))

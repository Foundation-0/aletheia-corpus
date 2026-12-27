import importlib.util,sys,json,copy,multiprocessing as mp
P='../silic0n_repo/studies/async-vlsi-interconnect/'
import os
sp=importlib.util.spec_from_file_location('v',os.path.abspath(P)+'/verify_async_vlsi_interconnect.py');v=importlib.util.module_from_spec(sp);sp.loader.exec_module(v)
import subprocess
nl=json.loads(subprocess.check_output(['git','-C','../silic0n_repo','show','562df7f:studies/async-vlsi-interconnect/async_codec_netlist.json']))
_cell=v.Sim.cell; _ev=v.Sim.evalc
def evalc(s,c,pin,old):
    t,p,d,_=c;x=s.v
    if t=='$_BUF_': s.put(p['Y'],x[p['A']],d)
    elif t=='$_XNOR_': s.put(p['Y'],1-(x[p['A']]^x[p['B']]),d)
    elif t=='$_DLATCH_NN0_':
        if not x[p['R']]: s.put(p['Q'],0,d)
        elif not x[p['E']]: s.put(p['Q'],x[p['D']],d)
    else: _ev(s,c,pin,old)
v.Sim.evalc=evalc
SW=[{'$_AND_':'$_OR_','$_OR_':'$_AND_','$_XOR_':o,'$_NOT_':'$_BUF_','$_DFF_PN0_':'$_DFF_NN0_','$_DFF_NN0_':'$_DFF_PN0_','$_DLATCH_PN0_':'$_DLATCH_NN0_'} for o in('$_XNOR_','$_OR_','$_AND_')]
def suite(nl):
    try:
        for d in range(256):
            s=v.Sim();s.init=[];E=v.inst(s,nl['encoder'],'e',v.lcg(1))
            for c in s.init:s.evalc(c,None,0)
            s.run(20000);s.put(E['rst_n'][0],1);s.run(20000)
            for b in range(8):s.put(E['data_i'][b],d>>b&1)
            s.run(20000);s.put(E['req_i'][0],1);s.run(20000)
            if sum(s.v[n]<<j for j,n in enumerate(E['wire_o']))!=v.spec16(d):return 'R2'
        code={m:d for d,m in v.S2X8.items()}
        for pat in range(256):
            s=v.Sim();s.init=[];D=v.inst(s,nl['decoder'],'d',v.lcg(2))
            for c in s.init:s.evalc(c,None,0)
            s.run(20000);s.put(D['rst_n'][0],1);s.run(20000)
            f=pat|v.S2X8[9]<<8
            for j in range(16):s.put(D['wire_i'][j],f>>j&1)
            s.run(20000)
            a,i=s.v[D['valid_o'][0]],s.v[D['illegal_o'][0]];dat=sum(s.v[n]<<b for b,n in enumerate(D['data_o']))
            if pat in code:
                if (a,i,dat)!=(1,0,code[pat]|9<<4):return 'R3'
            elif v.pc(pat)<2:
                if (a,i)!=(0,0):return 'R3'
            elif i!=1:return 'R3'
        import itertools
        ords=list(itertools.permutations(range(4)));T=[];O=[]
        for i in range(6144):T.append((i*167+i//256)%256);O.append(ords[(i//256+T[-1])%24])
        r=v.Sim.run; v.Sim.run=lambda s,limit=10**7:r(s,min(limit,4_000_000))
        try:
            for seed,n,ad in((11,64,700),(11,6144,700),(12,6144,700),(13,6144,700),(14,512,5)):
                g,ill,_=v.link(nl,T[:n],O[:n],seed,ad)
                if g!=T[:n] or ill:return 'R5'
        finally: v.Sim.run=r
    except RuntimeError as e:return 'run '+str(e)[:20]
    return None
def one(a):
    m,k,i=a;n2=copy.deepcopy(nl);c=n2[m]['cells'][i];t=SW[k][c[0]]
    if t==c[0]:return None
    c[0]=t;return (m,i,nl[m]['cells'][i][0],k,suite(n2))
if __name__=='__main__':
    J=[(m,k,i) for m in('encoder','decoder') for i in range(len(nl[m]['cells'])) for k in range(3) if k==0 or nl[m]['cells'][i][0]=='$_XOR_']
    with mp.get_context('fork').Pool(14) as p: R=p.map(one,J,chunksize=2)
    for k in range(3):
        base=[r for r in R if r[3]==0 and r[2]!='$_XOR_' or r[3]==k and r[2]=='$_XOR_']
        s=[r for r in base if r[4] is None];print('xor op',k,'mutants',len(base),'survive',len(s),[(r[0][0],r[1],r[2]) for r in s])

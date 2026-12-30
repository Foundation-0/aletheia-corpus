"""Exercise the detector projection before the packaging run picks its own witnesses."""
from verify_door31_qldpc import *
a=json.loads((HOME/'inputs/76-13-5.json').read_text())
code=dict(n=76,k=13,checks={side:a[side] for side in 'XZ'},circuit=dict(rounds=5,d_circ={}),distance={'d':5})
x,z=matrix(code)
for side,own,opp,support in [('X',x,z,[11,24,27,35,41]),('Z',z,x,[0,2,9,17,22])]:
    a1=exact(76,own,opp,5,support)
    print(side,a1,flush=True)
for side,support in [('X',[0,2,9,17,22]),('Z',[11,24,27,35,41])]:
    c=stim.Circuit.from_file(HOME/'inputs/76-13-5'/('memory_'+side.lower()+'.stim'))
    order=check_skeleton(code,a,c,side)
    masks,projection=measurements(c,order,code,side,True)
    cols=model_columns(c)
    wit=[cols.index(masks[q-76]) for q in support]
    code['circuit']['d_circ'][side]=dict(value=5,witness=wit)
    print(side,memory(c,code,a,side),flush=True)

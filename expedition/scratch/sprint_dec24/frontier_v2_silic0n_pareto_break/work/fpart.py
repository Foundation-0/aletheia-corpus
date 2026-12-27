import sys,time; sys.dont_write_bytecode=True; sys.path.insert(0,'../deliverable')
from formal import *
w=sys.argv[1]; t=time.time()
def go(text,gs):
    r=sat(text,gs); print(w,[(a[:40],b,c) for a,b,c in r][:3],all(x[1] for x in r),len(r),round(time.time()-t,1),flush=True)
if w in('sum','zdet','mul'):
    for (k,text),l in tile_items(load(sys.argv[2])).items():
        if k==w: go(text,goals_of(k,k)[:4] if k=='mul' else goals_of(k,k))
elif w=='step': go(sync_step(load('sync_tile_clockgated')),[('step','step','','ok','hit')])
elif w=='ver':
    text,gs=verifier_mod(load(sys.argv[2]),int(sys.argv[3])); go(text,[gs[int(sys.argv[4])]])
elif w=='dr':
    size,text=dual_rail(); print(size); go(text,[('dr','dr',f'-set b {v}','ok','hit') for v in (3,171,255)])
elif w=='struct':
    print(slices_identical(load('proof_tile'),31),[two_phase_wiring(load(n)) for n in TILES[1:]])
    its=set()
    for n in TILES: its|={(k[0],hash(k[1])) for k in tile_items(load(n))}
    print('distinct',len(its),[i[0] for i in its])

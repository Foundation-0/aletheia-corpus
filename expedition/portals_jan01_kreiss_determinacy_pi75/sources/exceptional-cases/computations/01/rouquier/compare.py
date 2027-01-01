"""Optional cross-check with the independently computed CM chambers."""
import json
from pathlib import Path
from verify import GROUPS, ORDERS, expand, load_files

assert __debug__
C,T=load_files()
chambers=json.loads(Path('../binary/chambers.json').read_text())
print('ST CM_walls Rouquier_records common unequal_generic_wall_partitions')
for i in GROUPS:
    cm=chambers[str(i)]
    assert cm['orders']==sorted(set(ORDERS[i]))
    M=['']+[b+'.'+str(k) for b,k in C[i]]
    generic={B[0]:B for B in expand(range(1,len(M)),T[i][()])}
    G={x:B[0] for B in cm['generic'] for x in B}
    assert sorted(sorted(M[j] for j in v) for v in generic.values())==sorted(sorted(B) for B in cm['generic'])
    walls={tuple(h):b for h,b in cm['walls']}
    count=differs=0
    for h,row in T[i].items():
        if not h:
            continue
        assert h in walls
        count+=1
        cm_block={x:sub for sub in walls[h] for x in sub}
        merges=[sorted(G[M[j]] for j in s) for s in row]
        for B in merges:
            assert all(x in cm_block[B[0]] for x in B)
        if sorted(merges)!=sorted(sorted(s) for s in walls[h]):
            differs+=1
    print(i,len(walls),len(T[i])-1,count,differs)

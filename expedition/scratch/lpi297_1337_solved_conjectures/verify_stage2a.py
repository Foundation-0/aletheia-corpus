"""uv run --no-project --with jsonschema --with sympy python -B verify_stage2a.py /path/to/aletheia"""
import sys,json,jsonschema,sympy as sy
from pathlib import Path
from collections import Counter
schema=json.loads((Path(sys.argv[1])/'schemas/alg_sieve_v1.schema.json').read_text())
def packet(name):
    data=json.loads(Path(name+'.json').read_text())
    jsonschema.validate(data,schema)
    return data
for side in ('OUR_MATH','HISTORICAL'):
    raw=packet('CATALOG_1337_VS_'+side)
    result=packet('SIEVE_1337_VS_'+side)
    assert result['null']['B']==100000 and int(result['null']['seed'],0)==42
    for key in ['source_objects','target_objects']:
        for x,y in zip(raw[key],result[key],strict=True):
            assert x['id']==y['id']
            if x['kind']=='sequence':continue
            coeff=x.get('coeffs') or list(reversed(sy.Matrix(x['dim'],x['dim'],x['entries']).charpoly().all_coeffs()))
            assert coeff==y['polynomial'],(x,y)
            p=sy.Poly.from_list(coeff[::-1],sy.Symbol('x'))
            assert sy.gcd(p,p.diff()).degree()==y['deg_gcd']
            if y['discriminant'] is not None:assert p.discriminant()==y['discriminant'],(x,y)
    pairs=result['pairs_by_score']
    assert {(a['id'],b['id']) for a in raw['source_objects'] for b in raw['target_objects']}=={(p['source_id'],p['target_id']) for p in pairs}
    for suffix in ('pooled','stratified'):
        running=0
        for j,p in enumerate(sorted(pairs,key=lambda p:p['p_'+suffix])):
            running=max(running,min(100001,round(p['p_'+suffix]*100001)*(len(pairs)-j)))
            assert round(p['p_holm_'+suffix]*100001)==running
    print(side,'validated',len(pairs))
    for suffix in ('pooled','stratified'):
        assert all(round(p['p_'+suffix]*100001)==p['hits_'+suffix]+1 for p in pairs)
    assert len(pairs)==result['counts']['pairs']
    print('hits verified',suffix)
    def matrix(x):
        return sy.Matrix(x['dim'],x['dim'],x['entries'])
    tab={o['id']:o for key in ['source_objects','target_objects'] for o in raw[key]}
    if side=='OUR_MATH':
        a=matrix(tab['weetman.C5'])
        assert a==matrix(tab['c5_odd_girth_adj'])
        assert matrix(tab['horn_copositive_5x5'])==sy.ones(5)-2*a
        assert matrix(tab['pentagon.gram'])==sy.ones(5)+2*sy.eye(5)+a
        assert matrix(tab['m23.C7'])==matrix(tab['rainbow.C7'])
        x=sy.Symbol('x')
        assert sy.expand(matrix(tab['m23.C7']).charpoly(x).as_expr()-(x-2)*sum(c*x**i for i,c in enumerate(tab['c7_spectral_minimal_cubic']['coeffs']))**2)==0
        assert matrix(tab['betermin.FCC'])*matrix(tab['betermin.BCC'])==4*sy.eye(3)
        assert matrix(tab['rank4_axial_2plus2_gram'])==3*sy.eye(4)+matrix(tab['folkman.symp2'])
    else:
        from itertools import accumulate
        assert tab['e1192.delta']['terms']==tab['karaji_triangular_seq']['terms']
        assert list(accumulate(tab['e1192.delta']['terms']))==tab['shen_kuo_tetrahedral_seq']['terms']
        assert matrix(tab['jalan.H4'])==matrix(tab['nasir_tusi_walsh_h4'])
        assert [16*t+1 for t in tab['thabit_powers_of_two_seq']['terms']]==tab['sidon.size']['terms'][:12]
    spectral={o['id']:sy.Poly.from_list(o['polynomial'][::-1],sy.Symbol('x'),domain='QQ') for key in ('source_objects','target_objects') for o in result[key] if o['kind']!='sequence'}
    lifts=[(p['source_id'],p['target_id']) for p in pairs if p['class']=='B_one_step_lift' and p['source_id'] in spectral]
    print('spectral lifts',len(lifts),'literal divisibility',[(a,b) for a,b in lifts if spectral[b]%spectral[a]==0])

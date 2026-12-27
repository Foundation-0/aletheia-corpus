"""Full-precision signed discrepancies from both the printed and archived R1 tables."""
from pathlib import Path
import json,csv,re
ROOT=Path(__file__).resolve().parent
def load(name):
    return json.loads((ROOT/name).read_text())

def compare():
    md=(ROOT/'FINDINGS.md').read_text().replace('**','')
    original={v['name']:v for v in load('verification_results.json')}
    new={v['name']:v for v in load('r2_audit.json')}
    order=['new_8coil','new_8coil_wide','baseline_16coil_k3','baseline_16coil_k5',
           'baseline_two_stage_16coil','baseline_two_stage_8coil','hybrid_4planar_4shaped']
    lines=[line for line in md.splitlines() if line.startswith('|') and '%' in line]
    if len(lines)!=10 or set(order)!=set(new) or set(new)!=set(original):
        raise ValueError('table coverage')
    rows=[]
    def add(src,n,k,b,a):
        rows.append([src,n,k,b,a,a-b,(a-b)/b if b else 'undefined'])
    def numbers(s):
        return list(map(float,re.findall(r'\d+(?:\.\d+)?',s)))
    for name,line in zip(order,lines[:7]):
        old=original[name]
        v=new[name]
        ref=numbers(line.split('|',2)[2])
        e=v['lines'][-1]
        cols=['n_coils','types','edge_QS_percent','kappa_max','coil_plasma_min','coil_coil_min',
              'length_total','well_percent','iota_axis','iota_edge','force_max_MN_per_m']
        vals=dict(v,edge_QS_percent=100*e['fqs'],iota_edge=e['iota'])
        for key,x in zip(cols,ref,strict=True):
            add('printed',name,key,x,vals[key])
        for k,b,a in [('aspect',5.91,e['aspect']),('edge_target',.420,e['iota']),('nfp',2,load('coils/'+name+'.json')['nfp'])]:
            add('header',name,k,b,a)
        for k in ('axis_R','axis_Z','G_Tm','G_measured','Vprime_axis','coil_plasma_min','coil_coil_min',
                  'length_total','length_max','kappa_max','force_max_MN_per_m','well_percent','n_coils','quadrature_rel_err'):
            add('archive',name,k,old[k],v[k])
        for i,(b,a) in enumerate(zip(old['lines'],v['lines'],strict=True)):
            for k in ('R_start','iota','fqs','B00','B10','Vprime','volume','aspect','max_break'):
                add('archive',name,f'surface_{i+1}_{k}',b[k],a[k])
            add('diagnostic',name,f'surface_{i+1}_puncture',b['island_bound'],a['cv'])
        for i,(b,a) in enumerate(zip(old['scan_iota'],v['scan_iota'],strict=True)):
            add('archive',name,f'scan_{i+1}_iota',b,a)
    old_mc=load('montecarlo_results.json')
    values=load('r2_displacements.json')
    if len(values)!=12:
        raise ValueError('missing displacement ensembles')
    for i,(b,a) in enumerate(zip(old_mc,values,strict=True)):
        n=a['name']
        if (n,a['sigma'])!=(b['name'],b['sigma']):
            raise ValueError('displacement ordering')
        k=i%3
        fields=lines[7+k].split('|')
        col=numbers(fields[2+i//3])
        for x,r in zip(('sigma','passed','samples','fqs_median'),[float(fields[1]),col[0],col[1],col[2]/100]):
            add('printed_MC',n,f"{a['sigma']}_{x}",r,a[x])
        for x in ('samples','passed','confined','fqs_median'):
            add('archive_MC',n,f"{a['sigma']}_{x}",b[x],a[x])
    with (ROOT/'r2_discrepancies.csv').open('w',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['source','coil_set','quantity','R1','R2','R2_minus_R1','relative_signed'])
        out.writerows(rows)
    print(len(rows),'paired measurements')
if __name__=='__main__':
    compare()

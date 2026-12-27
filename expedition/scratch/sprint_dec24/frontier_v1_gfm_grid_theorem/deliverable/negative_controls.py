"""Semantic rejections, independent of any file hashes."""
import sys
from pathlib import Path
from copy import deepcopy
sys.path.insert(0,str(Path(__file__).resolve().parent))
import independent_verifier as v
import certificate as C


def require(ok, label):
    if not ok:
        raise RuntimeError(label)


def main(traces, report):
    certs = v.read('certificates.json')['certificates']
    ts = v.read(traces)
    config = v.read(report)['settings']
    counts = []
    def rejected(bad, name):
        require(bad, 'accepted sabotage: '+name)
        counts.append(name)

    cert = certs[1]
    out,_,fm = v.verify(cert)
    require(all(out.values()) and all(C.check(cert)[0].values()),'positive control')
    require(v.check_settings(config) and v.coverage(certs,ts),'invalid baseline')
    for key,val in [('lam','0'),('lam','-100'),('kappa','1'),('eps','2'),('theta','-1'),
                    ('zeta','-1'),('c','0'),('gamma','-1'),('t_clear','-1/5'),('Omega','1')]:
        try:
            v.verify(dict(cert,**{key:val}))
        except ValueError:
            counts.append(key+'='+val)
        else:
            raise RuntimeError('invalid domain accepted: '+key)

    for key,val,reason,primary in [
            ('lam','1000','B_decrease_form_positive','decrease_matrix'),
            ('zeta','1/10000000000','B_coercive','coercive'),
            ('gamma','100000','B_saturation_slack','slack_positive'),
            ('t_clear','1','B_clearing_time','clearing_claim')]:
        obj = dict(cert,**{key:val})
        rejected(v.verify(obj)[0].get(reason) is False and not C.check(obj)[0][primary],reason)

    for label in ['branch','setpoint','rotation','wrong law','rating','network map','trip','iota','unknown']:
        obj = deepcopy(cert)
        if label=='branch':
            obj['net']['branch'][0][2] = '1/2'
        elif label=='setpoint':
            obj['setpoints'][0][1] = '0'
        elif label=='rotation':
            obj['controller']['rotation'][1]='-60/61'
        elif label=='wrong law':
            obj['controller']['law']='dvoc'
        elif label=='rating':
            obj['net']['Imax'][0]='1/100'
        elif label=='network map':
            obj['Z_post'][0][0][1] += 1
        elif label=='trip':
            obj['trip']=[-1]
        elif label=='iota':
            obj['iota_pre'][0][0]='1'
        else:
            obj['droop_gain']=-5
        try:
            invalid = not all(v.verify(obj)[0].values())
        except ValueError:
            invalid = True
        rejected(invalid,label)
        if label=='branch':
            # This case previously reused a solve cached under the old network name.
            try:
                C.check(obj)
            except ValueError:
                pass
            else:
                raise RuntimeError("stale primary cache")
    for ctrl,key in [('droop','mp'),('droop','wc'),('dvoc','alpha'),('dvoc','mp'),('spro','gam')]:
        bad = deepcopy(config)
        bad[ctrl][key] *= -1
        rejected(not v.check_settings(bad),ctrl+' '+key)

    t = next(t for t in ts if t['certificate']==1)
    require(v.trajectory((fm,t))[0],"positive trajectory")
    for label in ['negative current','peak','NaN','missing event','voltage','tail','overcurrent','growth']:
        bad=deepcopy(t)
        if label=='negative current':
            bad['rows'][0][3]=-1
        elif label=='peak':
            bad['peak']=1.1
        elif label=='NaN':
            bad['rows'][0][2]=float("nan")
        elif label=='missing event':
            bad['rows'].pop(0)
        elif label=='voltage':
            bad['rows'][0][1]*=3
        elif label=='tail':
            bad['rows'].pop()
        elif label=='overcurrent':
            bad['rows'][0][3]=1.01
        else:
            bad['rows'][3][1]*=1.2
        rejected(not v.trajectory((fm,bad))[0],label)
    rejected(not v.coverage(certs,ts[:-1]+[ts[0]]),'duplicate pair')
    rejected(not v.coverage(certs,[]),'empty sample')
    rejected(not v.ldl_positive([[1,2],[2,1]]),'indefinite matrix')
    rejected(not v.ldl_positive([[1,1],[1,1]]),'singular matrix')
    print(f"Negative controls rejected {len(counts)}/{len(counts)}")


if __name__=='__main__':
    main(*sys.argv[1:])

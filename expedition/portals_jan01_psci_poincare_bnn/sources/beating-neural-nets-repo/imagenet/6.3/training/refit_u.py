"""Single fixed refit, after release. No validation labels are scored here."""
from full_u import prepare_fit,make
from core import np,t,json,Path,s,log,full_order,order
from bank_u import audit,append

def refit():
    assert Path('freeze.md').is_file() and not Path('submission').exists()
    spec=json.load(open('selected.json'))
    t.manual_seed(0)
    np.random.seed(0)
    assert s.index['extra'].dtype.kind in 'iu'
    ids=s.index['extra'].astype(np.int64)
    assert np.array_equal(ids,np.arange(1261167,1281167))
    s.index['extra']=ids
    rows=full_order(True)
    assert len(rows)==1281167 and len(rows)==len(s.y)
    assert np.array_equal(rows[:len(order)],order)
    assert spec['name']=='observation'
    audit(spec['name'])
    append(spec['name'],ids)
    bundle=prepare_fit(spec,True)
    y=bundle[3]['y']
    assert bundle[-1] is None
    assert np.array_equal(y.cpu().numpy(),s.y[rows])
    counts=t.bincount(y,minlength=1000).tolist()
    assert counts==np.bincount(s.y,minlength=1000).tolist()
    n=sum(counts)
    assert n==1281167
    make(bundle,spec['post'],'submission','choice/model.py')
    with open('full-fit.json','x') as f:
        json.dump(dict(n=n,seed=0,counts=counts,fit=len(s.fit),dev=len(s.dev),extra=len(ids),
                       frozen_dictionary=32768,frozen_local_pca=32768,patches_per_photo=144,
                       frozen_observation_rows=len(order),new_observation_rows=len(ids),
                       observations=n,center=n,shared_covariance=n,discriminant=n,
                       positive_scatter=n,hard_negatives=n,leverage_estimate=1024,
                       quantization=n,frequency=n,conditional_likelihood=n,classifier=n),f,indent=2)
    log('refit finished',n)
if __name__=='__main__':refit()

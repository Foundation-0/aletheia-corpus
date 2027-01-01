"""Reproduce the specified estimator and its two-bit package, with no search."""
from regime import solve_model
from ingest import dataset
from common import np,t,sys,json,s,log,Path,full_order,dev,ranks
from ratiofit import final_parameters
from compact import output
import importlib.util

def fit_one(frozen,final):
    name='localimage'
    ca,mu,y,cnt,q=dataset(final,name)
    assert len(y)==(1281167 if final else 1245167)
    assert set(frozen)=={'origin','format','recipe','post'}
    parts=solve_model(ca,mu,y,cnt,**frozen['recipe'],correct=True)
    del ca
    assert frozen['format']=='quadratic'
    par,extra=final_parameters((*parts,y,cnt,q),frozen['post'])
    cfg,d=t.load(name+'.pt',weights_only=True,map_location='cpu')
    cfg.update(extra)
    assert cfg['mode']=='rgbmore' and cfg['k']==1248 and d['mu'].size()==(1248,96)
    return cfg,d,par,q,cnt.long().tolist()

def run(final):
    t.manual_seed(0)
    np.random.seed(0)
    with open('fixed.json') as f:frozen=json.load(f)
    if final:
        assert Path('choice.sha256').is_file() and Path('freeze.md').is_file()
        assert not Path('submission').exists()
        assert s.index['extra'].dtype.kind in 'iu'
        s.index['extra']=s.index['extra'].astype(np.int64)
        assert len(full_order(True))==1281167
        from fresh import extra
        extra("localimage","fast",s.index['extra'])
        t.cuda.empty_cache()
        log("extended observations checked")
    else:
        assert not Path('freeze.md').exists()
        assert not Path('choice').exists() and len(s.y)==1261167
    cfg,d,par,q,counts=fit_one(frozen,final)
    if final:
        assert q is None and counts==np.bincount(s.y,minlength=1000).tolist()
        output('submission','choice/model.py',cfg,d,par)
        with open('full-fit.json','x') as f:
            n=sum(counts)
            json.dump(dict(n=n,seed=0,counts=counts,fit=len(s.fit),dev=len(s.dev),extra=len(s.index['extra']),
                           dictionary=32768,local_pca=32768,observations=n,mean=n,shared_covariance=n,
                           positive_and_negative_constraints=n,classifier=n,compression=n,
                           leverage_estimate=1024,conditional_density=n),f,indent=2)
    else:
        output('choice','production.py',cfg,d,par)
        spec=importlib.util.spec_from_file_location('single_image','choice/model.py')
        mod=importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        top=ranks(mod.classify(q,par,cfg))
        np.savez_compressed('expected.npz',row=dev,top5=top)
        s.score(top,dev,name='cached')
    log('done')

if __name__=='__main__':
    assert sys.argv[1:] in (['choice'],['refit'])
    run(sys.argv[1]=='refit')

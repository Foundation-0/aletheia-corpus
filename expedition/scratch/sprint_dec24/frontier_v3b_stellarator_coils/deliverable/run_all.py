#!/usr/bin/env python3
"""Offline checks. Pass --full to repeat both particle grids, trial traces and R2 displacements."""
from pathlib import Path
import ast, concurrent.futures, hashlib, json, math, os, shutil, signal, subprocess, sys, tempfile, time

ROOT=Path(__file__).resolve().parent
ENV=dict(os.environ,OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
PY=[sys.executable,'-I','-B']+['-O']*sys.flags.optimize+sum((['-W',w] for w in sys.warnoptions),[])
START=time.monotonic()

def require(ok,reason):
    if not ok:
        raise RuntimeError(reason)

def integrity():
    sums={}
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        h,name=line.split('  ',1)
        require(name not in sums and hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==h,'checksum '+name)
        sums[name]=h
    files={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
           if p.is_file() and '__pycache__' not in p.parts and p.name!='SHA256SUMS'}
    require(set(sums)==files,'manifest coverage '+str(files.symmetric_difference(sums)))
    for p in ROOT.rglob('*.py'):
        require(not any(isinstance(t,ast.Assert) for t in ast.walk(ast.parse(p.read_text()))),str(p))
    print('Verified',len(sums),'files',flush=True)

def stage(w,args):
    path=w.parent/('_'.join(args)+'.log')
    with path.open('w') as log:
        p=subprocess.Popen(PY+list(args),cwd=w,stdout=log,stderr=subprocess.STDOUT,env=ENV,start_new_session=True)
        try:
            code=p.wait(timeout=3600 if '--full' in args else 1800)
        except BaseException:
            os.killpg(p.pid,signal.SIGKILL)
            p.wait()
            raise
    text=path.read_text()
    if code or 'Exception ignored' in text or 'Traceback (most recent call last)' in text:
        raise RuntimeError(str(args)+'\n'+text[-3500:])
    print('%4ds OK '%(time.monotonic()-START)+' '.join(args),flush=True)

def compare(w,name,keys):
    def read(base):
        return json.loads((base/name).read_text())
    original,repeat=read(ROOT),read(w)
    require(len(original)==len(repeat)>0,name+' count')
    def compare_values(x,y,field):
        if isinstance(x,(bool,str)) or isinstance(x,int):
            require(x==y,field)
        else:
            require(math.isclose(x,y,abs_tol=1e-8,rel_tol=1e-3),field+' '+str((x,y)))
    for a,b in zip(original,repeat):
        for k in keys:
            compare_values(a[k],b[k],name+' '+k)
        if 'lines' in a:
            require(len(b['lines'])==4,name)
            for x,y in zip(a['lines'],b['lines']):
                for k in ('iota','Vprime','fqs','aspect','B00'):
                    compare_values(x[k],y[k],name+' '+k)
            if 'certificates' in a:
                require(a['certificates']==b['certificates'],'R1 certificates')
            if 'forces' in a:
                for k in a['forces']:
                    compare_values(a['forces'][k],b['forces'][k],k)
    print('Matched',name,flush=True)

def run(w,full):
    shutil.copytree(ROOT,w,ignore=shutil.ignore_patterns('__pycache__'))
    def batch(*tasks):
        with concurrent.futures.ThreadPoolExecutor(max_workers=len(tasks)) as pool:
            jobs=[pool.submit(stage,w,args) for args in tasks]
            for job in jobs:
                job.result()
    stage(w,('r2_compare.py',))
    require((w/'r2_discrepancies.csv').read_bytes()==(ROOT/'r2_discrepancies.csv').read_bytes(),'comparison table')
    batch(('near_axis_theory.py',),('single_stage_solver.py',),('r2_symbolic_verify.py',),
          ('independent_fieldline_verifier.py',))
    batch(('coil_optimizer_and_biot_savart.py','evaluate'),('coil_optimizer_and_biot_savart.py','montecarlo'),
          ('r2_independent_audit.py','surfaces'))
    common=['name','axis_R','well_percent','length_total','coil_coil_min','kappa_max','force_max_MN_per_m','coil_plasma_min']
    compare(w,'verification_results.json',common)
    compare(w,'montecarlo_results.json',['name','sigma','confined','passed','fqs_median'])
    compare(w,'r2_audit.json',common+['iota_axis','nested_polygons'])
    stage(w,('r2_transport.py','--cache','surfaces')+(('--full',) if full else ()))
    if full:
        batch(('r2_independent_audit.py','--trials'),('r2_independent_audit.py','--displacements'),('r2_public.py',),
              ('r2_margin.py',))
        compare(w,'r2_search_results.json',['tag','iota','fqs','aspect','coil_coil_min','coil_plasma_min','kappa_max'])
        compare(w,'r2_displacements.json',['name','sigma','passed','fqs_median'])
        compare(w,'r2_public.json',['public_ID'])
        compare(w,'r2_margin.json',['tag','length_total','well_percent','iota_axis','nested_polygons',
                                   'coil_coil_min','coil_plasma_min','kappa_max','MA_m'])
        batch(('r2_refinement.py',),('r2_refinement.py','surfaces'))
        for path in ['r2_public.json','r2_mesh.json','r2_twelve.json']:
            ref=json.loads((ROOT/path).read_text())
            new=json.loads((w/path).read_text())
            def values(x):
                if path=='r2_twelve.json':
                    return [v['fqs'] for v in x['lines']]
                if path=='r2_mesh.json':
                    return [v['edge_refit']['fqs'] for v in x]
                return [v['fqs'] for row in x for v in row['measurements']]
            for a,b in zip(values(ref),values(new),strict=True):
                require(math.isclose(a,b,rel_tol=.01),path)
    print('ALL CHECKS PASS in %.1f s'%(time.monotonic()-START))

if __name__=='__main__':
    require(sys.argv[1:] in ([],['--full']),'usage: run_all.py [--full]')
    integrity()
    with tempfile.TemporaryDirectory() as d:
        run(Path(d)/'replay','--full' in sys.argv)

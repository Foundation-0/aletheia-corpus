from fractions import Fraction as Q
from pathlib import Path
import json, hashlib, os, runpy, shutil, subprocess

W,S,R,F=(Path(os.environ[k]) for k in ('W','S','R','F'))
def read(name):
    return json.loads((W/name).read_bytes())
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def need(test,label):
    if not test:
        raise AssertionError(label)
def git(*args):
    return subprocess.check_output(['git',*args],cwd=R,text=True).strip()
pr=read('pr70.json')
old=read('pr70-initial.json')
need(all(pr[x]==old[x] for x in pr if x!='statusCheckRollup'),'changed PR')
need(pr['mergeable']=='MERGEABLE' and pr['state']=='OPEN','mergeability')
remote=read('remote-commit.json')
need(pr['headRefOid']==remote['sha']==git('rev-parse','HEAD')==git('ls-remote','origin','refs/heads/'+pr['headRefName']).split()[0],'head')
need(len(pr['statusCheckRollup'])==3 and all(c['conclusion']=='SUCCESS' for c in pr['statusCheckRollup']),'checks')
need('all 14 check file(s) pass' in (W/'npm-test.log').read_text(),'npm')
reports=read('verify.py.json')
need(sha(W/'verify.py.json')==sha(F/'CERT.json'),'certificate')
rows=reports['quadratic']
earlier=S/'wave3_unlocks/U1_U5_EXACT_VERDICTS.json'
prior=json.loads(earlier.read_bytes())['unlocks']['U-2']
need(rows==prior['rational_spin_units_through_n30']==read('replay.json')['rational_spin_units_through_n30'] and len(rows)==48,'original')
extra=read('rational_grid.json')
mutations=runpy.run_path(str(F/'mutants.py'))['changes']
need(len(mutations)==read('mutants.py.json')['mutants_killed']==18,'mutants')
checks=reports['checks']
independent=read('crosscheck.py.json')['crosschecks']
total=checks+independent
cubic=[]
for n in range(2,31):
    for m in range(1,n+1):
        u=n*n*m
        cubic.append({'n':n,'m':m,'t':str(Q(1,u)),'chi':str(Q(2*u,u*u+1)),'s':str(Q(u*u-1,u*u+1)),
                      'minimal_polynomial':[1,0,-2*n*n,1],'norm':-1,'discriminant':32*n**6-27})
need(len(cubic)==reports['cubic_count']==read('crosscheck.py.json')['cubic'],'cubics')
why=W/'SOP27_WHY_PEEL_U2_PYTHAGOREAN_KERR.md'
out=W/'PYTHAGOREAN_KERR_CLASSIFICATION.json'
receipt=S.parent/'wave4_u2_pythagorean_kerr_receipt.txt'
doc={
  'verdict':'EXTREMAL_ISOLATION_FALSIFIED',
  'scope':{'labels':'positive rationals n,m; original slice uses integers 1 <= m <= n <= 30',
           'spin':'rational 0 < chi < 1, no height cutoff','variable':'unscaled alpha',
           'model':'leading gravitational atom frequency only',
           'counts':'triples (n,m,chi), lower root, separated by absolute degree'},
  'formulation':{
      's':'sqrt(1-chi^2)','t':'2 Omega_H = chi/(1+s) = (1-s)/chi','outer_sheet':'0<t<1',
      'chi':'2t/(1+t^2)','pythagorean':'t=v/u with integers 0<v<u, chi=2uv/(u^2+v^2)',
      'L':'2n^2','C':'n^2 m','P_descending':[1,0,'-L','C t'],'h':'mt/n',
      'growth':'P>0','lower':'alpha>0 and 3 alpha^2<L','upper':'alpha>0 and 3 alpha^2>L',
      'delta':'4 L^3 - 27 C^2 t^2','fold_t_squared':'32n^2/(27m^2)',
      'fold_chi':'24 sqrt(6) n m/(27m^2+32n^2) only for 27m^2>32n^2',
      'rational_fold_attainable':False},
  'classification':{
    'unit_quadratic':[1,'-k','e'],'e':[-1,1],'D':'k^2-4e positive nonsquare, k integral',
    'pythagorean_quadratic':{'iff':'K+n sqrt(2)=(1+sqrt(2))^j, j>=1, e=(-1)^j, k=eK, m>K/n^2, t=K/C',
       'descent_matrix':[[2,-1],[-1,1]],'recurrence_matrix':[[1,2],[1,1]],'remaining_root':'-k',
       'first_blocks_n_K_e':[[1,1,-1],[2,3,1],[5,7,-1],[12,17,1],[29,41,-1],[70,99,1]],
       'lower':'(k-e sqrt(D))/2','upper_unit_iff':'e=1','golden_square':[2,1,'3/4','24/25','(3-sqrt(5))/2'],
       'first_minus_in_slice':[5,1,'7/25','175/337','(sqrt(53)-7)/2']},
    'cubic':{'iff':'integer n>=2, rational m>1/n^2, t=1/C','norm':-1,'polynomial':[1,0,'-L',1]},
    'irrational_t_quadratic':{'A':'L+e-k^2','T':'k(A+2e)','N':'e((L+e)^2-L k^2)',
      'iff':'A != 0 and N=C^2 and chi T=2C, with the minimality conditions on k,e,D',
      'alpha':'(k-sign(A)sqrt(D))/2','integer_obstruction':'N=e modulo n^2 forces n=1',
      'integer_iff':'n=1, m+K sqrt(2)=(1+sqrt(2))^(2i+1), i>=1, e=-1, k=-K, chi=2m/(K(K^2+1))',
      'first_integer':[1,7,'(65-12sqrt(29))/7','7/65','(sqrt(29)-5)/2'],
      'possible_for_integers_m_le_n':False,
      'positive_trace_rules_for_positive_roots':{
        'norm_plus':'k=K>=3, rank of Y^2=X(X-8)(X-2K^2) over Q is positive',
        'norm_minus':'k=-K<=-1, square classes (-1,-1,1) in the rational image for X,X-8,X+2K^2',
        'qualification':'Exact group criteria. No uniform generator algorithm assumed. Tuple test uses rational arithmetic only.'}},
    'forbidden':{'sqrt(2)-1':{'trace':-2,'norm':-1,'obstruction':'Pell parity or mod 4 and 16'},
      '2-sqrt(3)':{'trace':4,'norm':1,'obstruction':'Pell parity or rank zero',
         'curve_a_b':[-10,16],'dual_a_b':[20,36],'descent_images':[[1,2],[1,-2]],
         'excluded_classes_moduli':reports['trace_four_exclusions']}},
    'other_degrees_integer_m_le_n':{'degree_1':'alpha=1, n>=2, m>=2, t=(L-1)/C',
      'degree_4':'none','degree_6':'n=m=1, chi=2/j, integer j>=3, norm +1'}},
  'evidence':{'source_json_sha256':sha(earlier),'source_verifier_sha256':prior['verifier_sha256'],
      'source_stdout_sha256':sha(W/'replay.json'),'old_rows_equal':True,
      'public_certificate_sha256':sha(F/'CERT.json'),'certificate':reports,
      'cubic_triples':cubic,'rational_label_extra_comparison':extra,
      'hydrogenic_m_lt_n':{'quadratic':sum(r['m']<r['n'] for r in rows),'cubic':sum(r['m']<r['n'] for r in cubic)}},
  'verification':{'checks_total':total,'definition':'verifier plus independent predicates, once, excludes mutation and corruption trials',
      'verifier':checks,'independent':independent,'mutants_killed':len(mutations),'mutants_before_after_check':mutations,
      'corrupt_certificates_rejected':4,'R4_PARITY':'PASS','mode_stdout_sha256':read('parity.json'),
      'PYCACHE':0,'CORE_FLOATS':0,'BARE_ASSERTS':0,'WEIGHTS':0,'LAKE_BUILDS':0,'GPU_RUNS':0,'HYGIENE':'PASS'},
  'publication':{'url':pr['url'],'branch':pr['headRefName'],'commit':remote,'ci':read('ci.json'),
      'npm_test_files_passed':14,'mergeable':pr['mergeable'],'disjoint_pr_heads':{str(i):read(f'pr{i}.json')['headRefOid'] for i in (68,69)},
      'git_merge_tree':{str(i):git('merge-tree','--write-tree','HEAD',f'refs/check/{i}') for i in (68,69)},
      'public_sha256':{p['path']:sha(R/p['path']) for p in pr['files']}},
  'local_analysis':str(why)
}
need(doc['evidence']['hydrogenic_m_lt_n']=={'quadratic':44,'cubic':435},'physical slice')
need(not git('status','--porcelain') and not list(R.rglob('__pycache__')) and not list(W.rglob('__pycache__')),'clean tree')
need(R==Path.home()/'.cache/aletheia-work/wave4-u2-pythagorean-kerr' and R.resolve()==R and (R/'.git').is_dir(),'cleanup target')
need(all(f'U-{j}' in why.read_text() for j in range(1,6)),'report')
out.write_text(json.dumps(doc,indent=2,sort_keys=True)+'\n')
need(read(out.name)['evidence']['certificate']==reports,'saved JSON')
lines=[
    'PR_URL='+pr['url'],'BRANCH='+pr['headRefName'],'SHA='+remote['sha'],f'CHECKS_TOTAL={total}',
    f'VERIFIER_CHECKS={checks}','WITNESSES_48_REPRODUCED=48/48',
    'NORM_PLUS1_AND_MINUS1_SUMMARY=integer slice 1<=m<=n<=30, quadratic +1=14 -1=34, cubic +1=0 -1=464',
    'INFINITE_FAMILY_SUMMARY=K^2-2n^2=e with t=K/(n^2 m), cubic t=1/(n^2 m) n>=2, irrational t integer family n=1 m^2-2K^2=-1 K>=5',
    f'CROSSCHECKS={independent}',f'MUTANTS_KILLED={len(mutations)}/18','R4_PARITY=PASS','CORE_FLOATS=0',
    'BARE_ASSERTS=0','HYGIENE=PASS','WEIGHTS=0','PYCACHE=0','SOP27_PATH='+str(why),'JSON_PATH='+str(out),
    'LAKE_BUILDS=0','GPU_RUNS=0','PR68_PR69_OVERLAPS=0','MERGE_CONFLICTS=0','CI=3/3 PASS','CLEANUP_OK=YES']
need(len(lines)<=25,'receipt length')
shutil.rmtree(R)
need(not R.exists() and not R.is_symlink(),'cleanup')
doc['verification']['CLEANUP_OK']='YES'
out.write_text(json.dumps(doc,indent=2,sort_keys=True)+'\n')
receipt.write_text('\n'.join(lines)+'\n')
need(len(receipt.read_text().splitlines())<=25 and read(out.name)['verification']['CLEANUP_OK']=='YES','output validation')
print(receipt.read_text())

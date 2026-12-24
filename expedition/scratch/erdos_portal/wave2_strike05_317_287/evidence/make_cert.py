"""Construct the local receipt from live metadata and the three replays."""
from pathlib import Path
import json, hashlib, sys, re
D=Path(__file__).resolve().parent
S=Path(sys.argv[1])
def sha(path):
 return hashlib.sha256(path.read_bytes()).hexdigest()
def load(path):
 return json.loads(path.read_text())
modes={"regular":"python3 -I -B verify.py","optimized":"python3 -I -O -B verify.py","warning":"python3 -I -B -W error verify.py"}
digest=sha(S/'CERT.json')
for tag in modes:
 if sha(D/(tag+'.full'))!=digest: raise AssertionError(tag)
cert=load(S/'CERT.json')
pairs=load(S/'pairs.json')
end=cert['chain']['through_depth_five']
if not end==27*425535101**127//5>4*10**1096: raise AssertionError('last power')
if not cert['chain']['sha256']==sha(S/'pairs.json'): raise AssertionError('table hash')
if len(cert['mutants'])<12: raise AssertionError('controls')
if cert['bands']!=load(D/'check317'):raise AssertionError('independent re-run')
references=[]
for path in sorted(D.glob('*:*.json')):
 p=load(path)
 references.append({key:p[key] for key in ('url','title','state','headRefOid')})
snapshot={}
for n,state in [('317','open'),('287','falsifiable')]:
 html=(D/(n+'.html.text')).read_text()
 block=(D/'current.yaml').read_text().split('- number: "' + n + '"')[1].split('- number:')[0]
 if 'state: "'+state+'"' not in block: raise AssertionError(n)
 snapshot[n]=dict(url='https://www.erdosproblems.com/'+n,state=state,comments=int(re.search(r'Comments \((\d+)\)',html)[1]),claims=int(re.search(r'Proof claims \((\d+)\)',html)[1]),statement_sha256=sha(D/(n+'.html.text')))
inputs=['ASTRA_PURE_MATH_STRIKE_SPEC.json','ERDOS_7PILLAR_CONVERGENCE_MATRIX.md','COLLAB_SWEEP_1337_0THERNES.md','OUR_ORGS_OPEN_PRS_INDEX.md','probes/probe2_erdos287_padic_unit_propagation.py','probes/probe4_erdos317_1088_1093_1094_exact.py']
obj={
 'schema':'erdos-317-287/v1','task':'STRIKE-05','date_utc':'2026-12-18',
 'scope':{'317':'PARTIAL','287':'PARTIAL','proof_type':'written arithmetic proofs and exact finite replay','universal_resolution':False},
 'live':snapshot, 'operator_sources':references,'input_sha256':{f:sha(D.parent/f) for f in inputs},
 'execution':{'model':'gpt-6.3-astra','effort':'ultra','via':'codex exec, model_reasoning_effort configuration','model_log_sha256':sha(D/'model.log'),'role':'Independent obstruction analysis. Formal claims limited to the study proofs.'},
 'signed':{
    'L':'lcm(1,...,n)','B':'L times the least positive absolute ternary signed reciprocal sum',
    'reachability':{'quantifier':'all n>=1 and integral u with abs(u)<=L*(2 H_isqrt(n)-H_n)',
      'iff':'for each prime p<=n, q=max power of p<=n, k=floor(n/q), u mod p belongs to (L/q) times ternary subset sum of inverses 1..k',
      'automatic_if':'k >= (1+ceil(log2 p))^2','conclusion':'applies to u=1 for all n'},
    'finite':{'equality_through':2000000000,'equal_at':[1,2,3,4], 'B_squared_gt_n_inclusive':[29,2000000000],'band_fields':['from','through','prime_1','prime_2','number_of_events'],'prime_3':'from'},
    'density':{'event':'B(n)<=exp(alpha*n)','upper_1':'6*alpha for 0<alpha<=1/8','upper_2':'1-(1-alpha)*(2/7-70*(8*alpha-1)/(7*(23/6-25*alpha))) for 1/8<=alpha<233/1830'},
    'remaining':'Exclude simultaneous acceptance of u=1 for every sufficiently large cutoff, or show infinitely many acceptances.'},
 'positive':{
    'projection':'For a fixed p and partial assignment remove powers above the span, force neighbours, take every free unit, discard initial levels with >=p-1 free terms each, test remaining residues modulo p^(H-ell). Exact for one prime.',
    'coverage':[[2,5,'direct propagation'],[6,20000,'depth two'],[20001,cert['chain']['through_depth_two'],'prime neighbours'],[cert['chain']['through_depth_two']+1,end,'prime-power neighbours']],
    'two_intervals':'[max(2*p,q),3*p-1]','power_intervals':'[2*q^e+1,floor(27*q^e/5)]',
    'remaining':'Above last endpoint find a common support across primes with endpoints, isolated omissions and mass in (0,2), or prove none exists.',
    'pairs':pairs},
 'replay':cert,'modes':modes,'byte_identical_sha256':digest,
 'audits':{'core_floats':0,'bare_asserts':0,'pycache':0,'lake_builds_local':0,'gpu_runs':0,'weights':0,'third_party_prs':0,'matched_nulls':['317 small equalities and independent uniform residues','287 identical suffix at depths one and two'],'crosscheck_scope':'Independent small words, supports and residues, complete prime-power counts per band, both order tests for all power links. One residue sweep implementation at full scale.'},
 'study_sha256':{p.name:sha(p) for p in sorted(S.iterdir()) if p.is_file()},
 'pr':load(D/'published.json')
}
(D/'ERDOS_317_287_CERT.json').write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n')
print(cert['checks_total'],cert['crosschecks'],len(cert['mutants']),len(str(end)),str(end)[:10])

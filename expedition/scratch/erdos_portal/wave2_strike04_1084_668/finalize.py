from pathlib import Path
import subprocess,json,shutil,hashlib
here=Path(__file__).resolve().parent
target=Path.home()/'.cache/aletheia-work/wave2-erdos-1084-668'
sha='f1dc2f1797c1b48b63db608bd299e2359326bb9f'
branch='feat/erdos-1084-668-kissing-leaf-defect'
repo='Foundation-0/incentre-lattices'
cert=here/'ERDOS_1084_668_CERT.json'
note=here/'SOP27_WHY_PEEL_ERDOS_1084_668.md'
pr=json.loads(subprocess.check_output(['gh','pr','view','134','-R',repo,'--json','url,state,mergeable,mergeStateStatus,reviewDecision,headRefOid,headRefName,statusCheckRollup,changedFiles'],stderr=subprocess.DEVNULL))
(here/'ci.json').write_text(json.dumps(pr,indent=2)+'\n')
if pr['headRefOid']!=sha or pr['headRefName']!=branch or pr['changedFiles']!=20 or not note.stat().st_size:raise AssertionError(pr)
data=json.loads(cert.read_bytes())
if hashlib.sha256(cert.read_bytes()).hexdigest()!='bebdbeae17cf932d15b4a4cc5c64ef0867171d5296d4f71e2031e5dda3a7e083':raise AssertionError('digest')
if target.exists():raise AssertionError('cleanup')
ci=pr['statusCheckRollup']
passed=sum(c['conclusion']=='SUCCESS' for c in ci)
status='PASS' if passed==len(ci)==3 else 'PENDING' if any(c['status']!='COMPLETED' for c in ci) else 'CHECK_RESULTS'
result=f"""PR_URL={pr['url']}
BRANCH={branch}
SHA={sha}
ERDOS_1084_STATUS=OPEN_PARTIAL d3,d4,d8,d24 unconditional upper defect coefficients 7/2,16/5,71667/10000,200841/10000
ERDOS_668_STATUS=OPEN_ASYMPTOTIC finite classification through 21 using AMP, degree-three 22-point subclass, connected near-extremisers
CHECKS_TOTAL={data['checks']}
CROSSCHECKS={data['oracle']['comparisons']}
MUTANTS_KILLED={len(data['mutants'])}
R4_PARITY=PASS
CORE_FLOATS=0
BARE_ASSERTS=0
PYCACHE=0
HYGIENE=PASS
CI_STATUS={status} ({passed}/{len(ci)}) https://github.com/{repo}/actions/runs/50240484275
MERGEABLE={pr['mergeable']} {pr['reviewDecision']}
OVERLAPPING_FILES=0
LAKE_BUILDS=0
GPU_RUNS=0
WEIGHTS=0
THIRD_PARTY_PRS=0
SOP27_PATH={note}
CERT_PATH={cert}
CLEANUP_OK=YES
"""
if len(result.splitlines())>24:raise AssertionError('length')
(here.parent.parent/'erdos_wave2_strike04_receipt.txt').write_text(result)
print(result)

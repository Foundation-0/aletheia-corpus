"""Conditional receipt recovery only. Never repeat calibration or overwrite a stage file."""
from pathlib import Path
import sys, subprocess, time, os, json
from datetime import datetime, timezone
C=Path(__file__).resolve().parent
sys.path.insert(0,str(C.parent))
import pilot_c_stage1_v1_1 as p
import zoo_replay_c_v1_1 as zoo
import stage1_runtime_v1_1 as rt
p.require((C/'exit.txt').read_text().strip()=='1','unexpected stage exit')
aborted=json.loads((p.ROOT/'decision.json').read_bytes())
p.require(aborted['outcome']=='KILL' and aborted['error'].startswith('JSONDecodeError:')
          and 'json.loads(raw)' in (C/'stage.stderr').read_text(),'not the stdout failure')
start=datetime.fromisoformat((C/'start.utc').read_text().strip())
def elapsed():
    return (datetime.now(timezone.utc)-start).total_seconds()
frozen,_=rt.read_run()
zoo.verify_search(frozen)
warnings=(C/'stage.stdout').read_bytes()
p.require(len(warnings.splitlines())==2 and all(s.startswith(b'[ERROR] `past_key_values` is part of Lfm3')
          for s in warnings.splitlines()),'unexpected diagnostic prefix')
reports={}
for name in p.CFG['studies']:
    path=p.ROOT/(name+'.json')
    p.require(not path.exists(),'refuse overwrite')
    raw=subprocess.check_output([sys.executable,'-I','-B',str(p.HERE/'pilot_c_stage1_v1_1.py'),
                                 '--study',name,'--study-device','cuda'],timeout=2100-elapsed())
    with (C/(name+'.stdout')).open('xb') as stream:
        stream.write(raw)
    p.require(raw.startswith(warnings),'unknown child output')
    report=json.loads(raw[len(warnings):])
    p.require(report['freeze_sha256']==p.sha(p.ROOT/'freeze.json') and report['name']==name and
              report['device']=='cuda' and report['bitwise_cold_reload'],'unbound receipt')
    p.emit(path,report)
    reports[name]=report
    print('Verified study',name,file=sys.stderr,flush=True)
result=zoo.evaluate_studies(reports)
peak=max(aborted['peak_reserved_gib'],frozen['stage_peak_reserved_gib'],
         *(r['peak_reserved_gib'] for r in reports.values()))
seconds=elapsed()
checks=zoo.resource_checks(frozen,reports,peak,seconds)
decision=dict(**result,checks=checks,gpu=frozen['gpu'],peak_reserved_gib=peak,seconds=seconds,
              receipts={name:p.sha(p.ROOT/(name+'.json')) for name in reports},
              freeze_sha256=p.sha(p.ROOT/'freeze.json'),original_kill_sha256=p.sha(p.ROOT/'decision.json'),
              supplemental_only=True)
decision['outcome']='REVIEW_FOR_PROMOTION' if result['evidence_pass'] and all(checks.values()) else 'KILL'
p.emit(p.ROOT/'supplement.json',decision)
print(p.canonical(decision))

"""Offline verification only. No inference on the rejected base."""
from pathlib import Path
from datetime import datetime
from decimal import Decimal as D
import hashlib, json, csv, sys, re, os, types
here=Path(__file__).resolve().parent
base=here.parent
sys.path.insert(0,str(base))
import pilot_c_stage1 as p
def filehash(file):
    with file.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()
def read(name):
    return (here/name).read_text().strip()
def save(name,obj):
    (here/name).write_text(json.dumps(obj,indent=2,allow_nan=False)+'\n')
def check(ok,msg):
    if not ok: raise ValueError(msg)
check(os.environ['CUDA_VISIBLE_DEVICES']=='' and os.environ['HF_HUB_OFFLINE']=='1','offline')
spec=p.CFG['base']
w=Path(spec['path'])/'model.safetensors'
with w.open('rb') as f:
    size=int.from_bytes(f.read(8),'little')
    header=hashlib.sha256(f.read(size)).hexdigest()
digest=filehash(w)
prior=base/'../../gpu_strike20_gauss_seidel_deconv/deliverable/pins.json'
source=json.loads(prior.read_text())['source']['model.safetensors']
payload=dict(snapshot=spec['revision'],path=str(w),bytes=w.stat().st_size,metadata_matches={k:filehash(w.parent/k)==v for k,v in spec['metadata_sha256'].items()},header_sha256=header,expected_sha256=spec['weight_sha256'],sha256=digest,repo_blob=Path(os.readlink(w)).name,shared_blob=w.resolve().name,earlier_source_sha256=source,earlier_pins_sha256=filehash(prior))
check(w.stat().st_size==spec['weight_bytes'] and header==spec['weight_header_sha256'] and all(payload['metadata_matches'].values()),'size/header/metadata')
check(digest==source==payload['repo_blob'] and digest in read('payload.log') and digest!=spec['weight_sha256']==payload['shared_blob'],'pin mismatch diagnosis')
check(read('exit.txt')=='1' and read('stage.stderr').endswith('ValueError: base weight payload drift'),'guard')
check(read('measured.exit')=='1' and 'decision.json' in read('measured.stderr'),'replay')
check(read('cold.exit')=='1' and 'freeze.json' in read('cold.stderr'),'study')
files=['freeze.json','decision.json','search.json','angles.json']+[a+'.safetensors' for a in p.ARMS]+[a+'.json' for a in p.CFG['studies']]
missing=[f for f in files if not (p.ROOT/f).is_file()]
check(not os.path.lexists(p.ROOT) and missing==files,'unexpected output')
save('cold_reload.json',dict(status='BLOCKED_NO_FREEZE',root=str(p.ROOT),missing=missing,decoded_weights_bitwise_equal=None,s16_max_abs_diff=None,study_parity=None))
rows=list(csv.reader(read('nvml.csv').splitlines()))
dt=[datetime.strptime(r[0],'%Y/%m/%d %H:%M:%S.%f') for r in rows]
watts=[D(r[1].strip()) for r in rows]
intervals=[D(str((b-a).total_seconds())) for a,b in zip(dt,dt[1:])]
check(min(intervals)>0 and not read('nvml.err'),'NVML')
sec=sum(intervals)
energy=sum(t*(a+b)/2 for t,a,b in zip(intervals,watts,watts[1:]))
nvml=dict(samples=len(rows),sample_span_s=float(sec),peak_mib=max(int(r[2]) for r in rows),peak_util_pct=max(int(r[3]) for r in rows),peak_W=float(max(watts)),time_weighted_W=float(energy/sec),trapezoid_J=float(energy),Wh=float(energy/3600))
paths=(here/'before.nul').read_bytes()
check(paths==(here/'after.nul').read_bytes(),'inventory changed')
teardown=json.loads(read('torch_teardown.json'))
mem,util=map(int,read('idle.csv').split(','))
teardown.update(memory_used_mib=mem,utilization_pct=util,compute_processes=len(read('compute_pids.txt').splitlines()))
check(mem<50 and util==teardown['compute_processes']==teardown['memory_allocated']==0,'teardown')
for local,pin in [('dry.json','normal.json'),('fixtures.json','zoo_normal.json')]:
    check(filehash(here/local)==filehash(base/'checks'/pin),'fixture drift')
check(read('recheck.log').count(': OK')==16,'manifest')
start=read('start.utc')
audit=read('preflight.log').splitlines()[-2]
check(datetime.fromisoformat(audit)<datetime.fromisoformat(start),'preregistration order')
wall=re.search(r'real\s+(\d+)m([\d.]+)s',read('wall.log'))
metrics=dict(attempt_verdict='KILLED_STAGE1',reason='base weight payload drift',guard_exit=1,preregistration_readback_utc=audit,launch_utc=start,wall_s=60*int(wall[1])+float(wall[2]),stage_seconds=None,peak_reserved_gib=None,teacher=payload,nvml=nvml,teardown=teardown,existing_paths=paths.count(b'\0'),inventory_sha256=hashlib.sha256(paths).hexdigest(),new_weights=0,overlap_64grams=json.loads(read('dry.json'))['inputs']['overlap_64grams'],measured_replay='BLOCKED_NO_DECISION',studies_scored=0,proposal_counts={'rot_rsi':0,'rot_random':0},scores=None,latency=None,calibration=None,decision=None)
save('metrics.json',metrics)
print(json.dumps(metrics,indent=2))

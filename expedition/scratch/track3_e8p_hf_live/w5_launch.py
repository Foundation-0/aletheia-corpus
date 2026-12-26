import base64, gzip, hashlib, json, shlex, subprocess, sys
from pathlib import Path
D = Path(__file__).resolve().parent
j = json.loads((D/'hf_job_live_inspect_2.json').read_text())[0]
if j['id'] != '6b2121ac382910e4f024c05d' or j['command'][:2] != ['bash','-ec'] or j['docker_image'] != 'pytorch/pytorch:2.5.1-cuda12.4-cudnn9-devel': raise SystemExit('unexpected template')
blob, tail = j['command'][2].split(' | base64 -d | gzip -d > /tmp/wave4.py; ',1)
prior = gzip.decompress(base64.b64decode(shlex.split(blob)[1])); local = (D/'e8p_continuous_and_qat.py').read_bytes()
if prior != local: raise SystemExit('Wave 4b worker mismatch')
def send(raw, name): return 'echo '+shlex.quote(base64.b64encode(gzip.compress(raw,mtime=0)).decode())+' | base64 -d | gzip -d > /tmp/'+name
w5 = (D/'w5_gpu.py').read_bytes(); shell = send(prior,'wave4.py')+'; '+send(w5,'wave5.py')+'; '+tail.removesuffix('python -u /tmp/wave4.py --gpu')+'python -u /tmp/wave5.py'
if not tail.endswith('python -u /tmp/wave4.py --gpu'): raise SystemExit('unexpected bootstrap')
live = sys.argv[1:] == ['--submit-once']; dry = sys.argv[1:] == ['--dry-run'];
if not (live or dry): raise SystemExit('use --dry-run or --submit-once')
cmd = ['hf','jobs','run','--name','wave5-block8-ldlq','--flavor','l4x1','--timeout','15m','--attempts','1','--detach','--json']
for k,v in sorted(j['environment'].items()): cmd.extend(['--env',f'{k}={v}'])
args=['--',j['docker_image'],'bash','-ec',shell]; digest=hashlib.sha256(json.dumps(cmd+args).encode()).hexdigest()
if dry:
    p=subprocess.run([x for x in cmd if x != '--json']+['--dry-run']+args,text=True,capture_output=True,check=True); preview=p.stderr+p.stdout
    if shlex.join(args[-3:]) not in preview or '(dry run) Job not submitted.' not in preview: raise SystemExit('CLI preview failed')
    (D/'w5_dry_run.txt').write_text(preview); (D/'w5_spec.sha256').write_text(digest+'\n'); print(digest,'verified; not submitted')
else:
    if (D/'w5_spec.sha256').read_text().strip()!=digest: raise SystemExit('spec not previewed')
    with (D/'w5_submission.lock').open('x') as f: f.write(digest+'\n')
    p=subprocess.run(cmd+args,capture_output=True,text=True); (D/'w5_submission.stderr').write_text(p.stderr); (D/'w5_submission.json').write_text(p.stdout); print(p.stdout); p.check_returncode()

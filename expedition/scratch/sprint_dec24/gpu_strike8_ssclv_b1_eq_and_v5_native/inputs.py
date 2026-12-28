from pathlib import Path
import hashlib,json
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
report={}
for mode,pattern,loader in [('hybrid','dory*v4*','dory_lut4_v4.py'),('dense','nemotron*v3*','nemotron_lut4.py')]:
 (packed,)=(Path.home()/'hf-releases').glob(pattern)
 revision=json.loads(Path('deliverable/results/quality-'+mode+'.json').read_text())['revision']
 (base,)=(Path.home()/'.cache/huggingface/hub').glob('models--*/snapshots/'+revision)
 def size(path):return sum(p.stat().st_size for p in path.glob('*.safetensors'))
 paths=sorted(packed.glob('*.safetensors'))
 expected=dict((b.strip(),a) for a,b in [line.split(None,1) for line in (packed/'SHA256SUMS').read_text().strip().splitlines()])
 report[mode]=dict(revision=revision,source_bytes=size(base),release_bytes=size(packed),source_shards=[p.resolve().name for p in sorted(base.glob('*.safetensors'))],release_shards=[expected[p.name] for p in paths],loader_sha256=sha(packed/loader),config_sha256=sha(packed/'config.json'),tokenizer_sha256=sha(packed/'tokenizer.json'))
 print(mode,base,packed,report[mode]['source_bytes'],report[mode]['release_bytes'])
Path('deliverable/results/inputs.json').write_text(json.dumps(report,indent=2)+'\n')

from pathlib import Path
import json
C=Path(__file__).resolve().parent
raw=(C/'cpu_probe.stdout').read_bytes()
messages=(C/'stage.stdout').read_bytes()
if not raw.startswith(messages): raise ValueError('unexpected prefix')
body=raw[len(messages):]
probe=json.loads(body)
if len(probe['rows'])!=3 or any(len(v)!=4 or any(len(r)!=4 for r in v.values()) for v in probe['rows'].values()):
    raise ValueError('probe coverage')
if not probe['bitwise_s16_logits'] or not probe['kl_nll_exact'] or probe['max_abs_diff']!=0:
    raise ValueError('probe equality')
with (C/'cpu_probe.json').open('xb') as fh:
    fh.write(body)
print(probe['cpu_gpu_max_abs'])

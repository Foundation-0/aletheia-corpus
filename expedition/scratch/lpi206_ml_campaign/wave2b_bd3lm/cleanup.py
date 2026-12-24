from pathlib import Path
import json
D=Path(__file__).resolve().parent
roots=[Path('/tmp/hf_bd3lm_work'),Path.home()/'.cache/huggingface/wave2b_bd3lm_work']
removed=[]
for root in roots:
    if not root.exists():
        continue
    for p in root.iterdir():
        allowed=(p.name in ('PCWSC-VB.safetensors','H128-PCWSC-VB.safetensors','RandProt-Q4.safetensors','parity.safetensors') or
                 (p.name.startswith(('eval_short_','eval_long_')) and p.suffix=='.safetensors'))
        if not allowed or (not p.is_file() and not p.is_symlink()):
            raise RuntimeError(f'Unexpected temp item: {p}')
        p.unlink()
        removed.append(str(p))
    root.rmdir()
weights=[str(p) for p in D.rglob('*') if p.is_file() and p.suffix in ('.safetensors','.bin','.pt','.pth','.gguf','.ckpt')]
if weights:
    raise RuntimeError(f'Weights in experiment directory: {weights}')
print(json.dumps(dict(temporary_files_removed=len(removed),created_weight_files_in_expedition=len(weights),upstream_cache_retained=True)))

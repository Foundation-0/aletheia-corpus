from pathlib import Path
import os,shutil
src=Path('/tmp/hf_bd3lm_work')
dst=Path.home()/'.cache/huggingface/wave2b_bd3lm_work'
dst.mkdir(mode=0o700,exist_ok=True)
partial=src/'PCWSC-VB.header.tmp'
if partial.exists():
    partial.unlink()
for arm in ('PCWSC-VB','H128-PCWSC-VB','RandProt-Q4'):
    name=arm+'.safetensors'
    source=src/name
    target=dst/name
    if source.is_symlink():
        continue
    shutil.copyfile(source,target)
    target.chmod(0o600)
    if source.stat().st_size!=target.stat().st_size:
        raise RuntimeError('copy length')
    link=src/(name+'.link')
    link.symlink_to(target)
    os.replace(link,source)

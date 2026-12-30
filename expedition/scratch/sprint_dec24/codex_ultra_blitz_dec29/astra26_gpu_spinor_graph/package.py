"""Seal the measured inputs, then assemble and check a relocatable archive."""
import ast
import hashlib
import json
import re
import sys
from pathlib import Path
from zipfile import ZipFile,ZIP_DEFLATED
import os

os.chdir(Path(__file__).resolve().parent)
def pin(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def files(groups):
    return sorted({p for g in groups for p in Path('.').glob(g) if p.is_file()})

def manifest(name,items):
    Path(name).write_text(''.join(f'{pin(p)}  {p}\n' for p in items))

def validate(p):
    if p.suffix=='.py':
        tree=ast.parse(p.read_text())
        if any(isinstance(x,ast.Assert) for x in ast.walk(tree)):
            raise ValueError(f'optimization-sensitive check in {p}')
    forbidden=[rb'/ho'+rb'me/',rb'\b[0-9a-fA-F]{8}-(?:[0-9a-fA-F]{4}-){3}[0-9a-fA-F]{12}\b',
               rb'\b(?:thread|session|user|internal)_'+rb'id\b',rb'\b(?:turn\d+\w+\d+|item_\d+)\b']
    if any(re.search(expr,p.read_bytes()) for expr in forbidden):
        raise ValueError(f'nonportable metadata in {p}')

inputs=files(['raw/*','PREREGISTRATION.*','WIKI_CLASSES.npz','PREFIXES.json','CORPUS.json',
              'detectors.json','*.sh','kernel_scan.py','stimuli.py','models.py','graph.py','prompts.py',
              'run_benchmark.py','online.py','serving.py','fit.py','retrieval.py','phase.py','wiki.py',
              'decode.py','limit.py','check_corpus.py','wiki_features.py'])
if sys.argv[1:]==['receipts']:
    for p in inputs:
        validate(p)
    manifest('RECEIPTS.sha256',inputs)
    print(len(inputs),'receipt files')
elif sys.argv[1:]==['archive']:
    paths=files(['raw/*','*.py','*.sh','*.csv','*.json','*.sha256','*.npz','*.svg','r4/*.stdout',
                 'ASTRA26_GPU_REPORT.md','README.md'])
    for p in paths:
        validate(p)
    manifest('SHA256SUMS',paths)
    target='ASTRA26_GPU.zip'
    with ZipFile(target,'w',ZIP_DEFLATED,compresslevel=6) as z:
        for p in paths+[Path('SHA256SUMS')]:
            z.write(p)
    with ZipFile(target) as z:
        if z.testzip() is not None:
            raise ValueError('zip CRC')
        for p in paths:
            if z.read(str(p))!=p.read_bytes():
                raise ValueError(str(p))
    print(len(paths),'files verified in archive',pin(Path(target)))
else:
    raise SystemExit('choose receipts or archive')

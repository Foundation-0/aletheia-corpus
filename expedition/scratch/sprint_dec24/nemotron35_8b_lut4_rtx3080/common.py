import os, sys, math, json, hashlib, time, gc, shutil
from pathlib import Path
import torch
import torch.nn.functional as F
from safetensors import safe_open
from utils import check, read, save, sha
import nemotron_lut4 as rt

HERE = Path(__file__).resolve().parent
HOME = Path.home()
REPO = 'nvidia/NVIDIA-Nemotron-3.5-Decision-8B-BF16'
REV = 'cb83b363e8cbef0b2345a5f656eee0c5fc820146'
HUB = HOME/'.cache/huggingface/hub'
SRC = HUB/('models--'+REPO.replace('/','--'))/'snapshots'/REV
ROOT = HOME/'hf-releases/nemotron-3.5-decision-8b-spheremap-v3-lut4'
WORK = ROOT/'.work'
RTN = WORK/'rtn'
INDEX = read(SRC/'model.safetensors.index.json')['weight_map']
FILES = ['LICENSE','NOTICE','decision.json','decision_utils.py','decision_attention.py',
         'decision_template.jinja','modeling_nemotron_decision.py','chat_template.jinja',
         'tokenizer.json','tokenizer_config.json','special_tokens_map.json']
for p in (ROOT, WORK, RTN):
    check(p.absolute()==p.resolve(), 'unsafe staging directory')
check(os.environ.get('HF_HUB_OFFLINE')=='1','offline execution only')
def source(key):
    with safe_open(SRC/INDEX[key],framework='pt') as f:
        return f.get_tensor(key)
def tbytes(x):
    return memoryview(x.detach().contiguous().cpu().view(torch.uint8).numpy()).cast('B')
def copy_sidecars():
    for name in FILES:
        shutil.copyfile(SRC/name,ROOT/name)
    shutil.copyfile(SRC/'NOTICE',ROOT/'NOTICE_UPSTREAM_LICENSE.txt')
    shutil.copyfile(HERE/'nemotron_lut4.py',ROOT/'nemotron_lut4.py')

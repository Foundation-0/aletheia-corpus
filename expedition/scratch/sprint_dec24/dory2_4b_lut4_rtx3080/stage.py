"""Prepare only an eligible local release, from the file that was actually scored."""
import os,sys,shutil
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyse import read,write,require,digest,compare,PRIMARY

home=Path.home()
root=home/'hf-releases/dory-2.0-4b-spheremap-v3-lut4'
tmp=root/'.work'
base=home/'hf-releases/dory-2.0-4b-spheremap-v2/tier2_cuda_metal_ih4'
revision='d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be'
source=home/'.cache/huggingface/hub/models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots'/revision
repo='ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4'

def stage():
    r=read('eval_nvml_receipt.json')
    require(r['decision']==compare(r['quality'],r['decode'],r['weights']),'eligibility changed')
    winner=r['decision']['winner']
    require(root.resolve()==root and tmp.resolve()==tmp and set(root.iterdir())=={tmp},'unexpected staging contents')
    if not winner:
        print('No eligible configuration')
        return
    meta=r['weights'][winner]
    folder=tmp/winner
    weights=folder/'model.safetensors'
    require(digest(weights)==meta['sha256'] and weights.stat().st_size==meta['file_bytes'],'tested weights changed')
    cfg=read(folder/'config.json')
    require(cfg['lut4_config']==meta['config'],'recipe')
    original=read(source/'config.json')
    require({k:v for k,v in cfg.items() if k!='lut4_config'}==original,'upstream configuration')
    cfg['lut4_config']['loader']='dory_lut4.load_packed'
    write(root/'config.json',cfg)
    for filename in ['modeling_dory2.py','configuration_dory2.py','LICENSE','LICENSE-APACHE-2.0.txt','NOTICE_UPSTREAM_LICENSE.txt']:
        shutil.copyfile(base/filename,root/filename)
    for filename in ['generation_config.json','tokenizer_config.json','tokenizer.json','chat_template.jinja','special_tokens_map.json']:
        require(digest(source/filename)==digest(base/filename),'tokenizer drift')
        shutil.copyfile(source/filename,root/filename)
    shutil.copyfile('dory_lut4.py',root/'dory_lut4.py')
    os.link(weights,root/'model.safetensors')
    os.chmod(root/'model.safetensors',0o644)
    print(winner,meta['sha256'])

if __name__=='__main__': stage()

import sys,json,tempfile,hashlib,subprocess
from pathlib import Path
from types import SimpleNamespace as NS
from unittest.mock import patch
import torch
from huggingface_hub import HfApi
from huggingface_hub.hf_api import is_xet_available
from huggingface_hub.repocard import ModelCard
sys.path.insert(0,'scripts')
import stage_cathedral as st, load_cathedral as loader
from cathedral import require
d=Path(__file__).resolve().parent
data=json.loads((d/'live.json').read_text())
m={k:v for r in data['metrics'] for k,v in r.items()}
h={p['matrix']:p['held'] for p in data['projections']}
g={p['matrix']:p['gauge'] for p in data['projections']}
with tempfile.TemporaryDirectory() as tmp:
 root=Path(tmp)/'export'
 st.prepare(root)
 card=ModelCard.load(root/'README.md')
 require(card.data.license=='apache-2.0','license')
 writer=loader.Writer(root,limit=4096)
 for i in range(18):
    writer.add(f"norm{i}.weight",torch.ones(2048,dtype=torch.bfloat16))
 writer.finish()
 (root/'power.jsonl').write_text('[0,100000,60,1]\n')
 layout=dict(bytes=writer.total,parameters=200000)
 receipt=dict(held=h,gauges=g,layout=layout,source_commit='synthetic',layer_stats=data['layers'],power=m['power'],mean_forward_kl=m['mean_forward_kl'],reload_exact=True,held_tokens=16384,ocr_exact=12,bf16_ocr_exact=12)
 api=HfApi(token=False)
 require(is_xet_available(),'Xet')
 def pipeline(api,**kwargs):
    ops=kwargs['add_operations']
    require({op.path_in_repo for op in ops}=={p.name for p in root.iterdir()},'files missing')
    require(kwargs['parent_commit']=='a'*40,'parent')
    print('offline pipeline',len(ops),'files',writer.number,'shards')
    return NS(oid='b'*40)
 def info(repo,files_metadata=False,**kwargs):
    files=[]
    for p in root.iterdir():
        b=p.read_bytes()
        f=NS(rfilename=p.name,size=len(b),lfs=None,blob_id=hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest())
        if p.suffix=='.safetensors' or len(b)>10000000: f.lfs=NS(sha256=loader.digest(p))
        files.append(f)
    return NS(private=True,sha=('b' if files_metadata else 'a')*40,siblings=files)
 with patch.object(api,'create_repo'),patch.object(api,'model_info',side_effect=info),patch.object(api,'_validate_yaml'),patch('huggingface_hub._upload_pipeline.pipelined_upload',side_effect=pipeline),patch.object(st,'budget',return_value=layout):
    st.stage(api,root,receipt)
 subprocess.run(['sha256sum','--check','--quiet','SHA256SUMS'],cwd=root,check=True)
 report=json.loads((root/'receipt.json').read_text())
 require(report['aggregate']==m['aggregate'] and report['power']==m['power'],'bad receipt')
 print('PASS real processor metadata + synthetic shards, carrier tests only, mocked network, all digests checked')

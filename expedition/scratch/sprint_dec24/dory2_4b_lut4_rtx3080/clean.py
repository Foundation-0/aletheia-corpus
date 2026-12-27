"""Remove only temporary files made by this run. Keep the verified winning link."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from stage import root,tmp,require,digest,read
from analyse import check_worker,write
from safetensors import safe_open
d=read('eval_nvml_receipt.json')
winner=d['decision']['winner']
if winner:
    require((root/'model.safetensors').samefile(tmp/winner/'model.safetensors'),'missing release link')
    check_worker('smoke-sealed')
    test=read('smoke.json')
    require(test['chat_match'] and test['perplexity']['match'] and test['decode']['match'],'smoke')
    require(test['model_sha256']==d['weights'][winner]['sha256'] and
            test['loader_sha256']==digest(root/'dory_lut4.py'),'smoke identity')
require(tmp.resolve()==tmp and tmp.parent==root,'temporary folder')
expected={tmp/f'bf16-hidden-{i}.raw' for i in range(148)}
levels={}
for arm,meta in d['weights'].items():
    folder=tmp/arm
    require(folder.parent==tmp and folder.resolve()==folder,'path')
    require(digest(folder/'model.safetensors')==meta['sha256'],'checkpoint hash')
    with safe_open(folder/'model.safetensors',framework='np') as ckpt:
        levels[arm]=ckpt.get_tensor('lut4.levels').tolist()
    expected.update(folder/k for k in ['config.json','model.safetensors','configuration_dory2.py','modeling_dory2.py'])
require(set(tmp.rglob('*'))==expected|{tmp/arm for arm in d['weights']} and
        all(f.is_file() and not f.is_symlink() for f in expected),'unexpected temp files')
require(levels['raw']==levels['metal'] and len(levels['raw'])==16,'reference table')
require(levels['lut']==levels['protected']==levels['rms']==read('codebook.json'),'Gaussian table')
write('reference_levels.json',levels['raw'])
for f in expected: f.unlink()
for arm in d['weights']: (tmp/arm).rmdir()
tmp.rmdir()

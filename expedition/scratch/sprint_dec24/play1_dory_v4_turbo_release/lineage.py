import sys,hashlib,json
from pathlib import Path
from huggingface_hub import HfApi
v,g=map(Path,sys.argv[1:])
api=HfApi()
m=api.model_info('ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4',files_metadata=True)
data=json.loads((g/'results/inputs.json').read_text())
expected={'model.safetensors':data['release_shards'][0],'config.json':data['config_sha256'],'dory_lut4_v4.py':data['loader_sha256'],'tokenizer.json':data['tokenizer_sha256'],**data['runtime_files']}
print(m.sha,m.private,flush=True)
for f in m.siblings:
 if f.rfilename=='.gitattributes':continue
 p=v/f.rfilename
 with p.open('rb') as b: sha=hashlib.file_digest(b,'sha256').hexdigest()
 if f.rfilename in expected: assert sha==expected[f.rfilename]
 if f.lfs: assert sha==f.lfs.sha256
 else: assert hashlib.sha1(b'blob %d\x00'%f.size+p.read_bytes()).hexdigest()==f.blob_id
 print(f.rfilename,sha,flush=True)
for slug in ['siliquant-flagships-6b09fd348ec8b911eb469008','siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768']:
 c=api.get_collection('ahrazzle/'+slug); print(slug,c.slug,c.title,c.description,[(i.item_id) for i in c.items if 'Dory' in i.item_id])

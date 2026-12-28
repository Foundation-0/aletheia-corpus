from pathlib import Path
import sys,json,gzip,re,hashlib,struct
h,k=map(Path,sys.argv[1:])
pat=re.compile(rb'/home/|/Users/|Projects/expedition|\bTrack[-_ ]S[0-9]|EXP-Q[0-9]|\b(?:KG|SOP|CS|AUDIT|LPI)-[A-Z0-9]|GPU_STRIKE|PLAY1|#45[0-9]{2}|hf_[A-Za-z0-9]{20}|gh[ops]_[A-Za-z0-9]{20}|github_pat_[A-Za-z0-9_]{20}|sk-[A-Za-z0-9]{20}|AKIA[0-9A-Z]{16}|BEGIN (?:RSA |OPENSSH )?PRIVATE KEY',re.I)
for root in [h,k]:
 sums={n:sha for sha,n in (line.split('  ',1) for line in (root/'SHA256SUMS').read_text().splitlines())}
 paths={str(f.relative_to(root)):f for f in root.rglob('*') if not f.is_dir()}
 assert set(paths)==set(sums)|{'SHA256SUMS'}
 if root==h:
  d=json.loads((root/'verification_receipt.json').read_text())
  assert d['file_sha256']=={a:b for a,b in sums.items() if a!='verification_receipt.json'}
 for name,f in paths.items():
  assert f.is_file() and not f.is_symlink()
  if f.suffix=='.gz':
   b=gzip.decompress(f.read_bytes())
  elif f.suffix=='.safetensors':
   assert root==h and name=='model.safetensors'
   with f.open('rb') as a:
    b=a.read(struct.unpack('<Q',a.read(8))[0])
   print('Weight header entries',len(json.loads(b)))
  else:
   b=f.read_bytes()
   if f.suffix=='.json':json.loads(b)
  if pat.search(b) or pat.search(name.encode()): raise ValueError(name)
  if f.suffix=='.md':assert '—' not in b.decode()
  assert f.suffix not in ['.bin','.npz','.pt','.gguf','.pth','.so','.o','.pyc','.a']
 print(root.name,'PASS',len(paths),'files')
assert not any(f.suffix in ['.safetensors','.gguf','.bin','.pt','.npz'] for f in Path.cwd().rglob('*'))
print("No weight files in the report tree")

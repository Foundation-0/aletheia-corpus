from pathlib import Path
import ast,re
files=[p for root in ('scripts','tests') for p in Path(root).glob('*') if p.suffix in ('.sh','.py')]
a=[(p,n.lineno) for p in files if p.suffix=='.py' for n in ast.walk(ast.parse(p.read_text())) if isinstance(n,ast.Assert)]
w=[p for p in Path('.').rglob('*') if p.is_file() and '.git' not in p.parts and (p.suffix.lower() in ('.safetensors','.bin','.pt','.pth','.ckpt','.gguf','.ggml','.onnx','.h5','.npz','.npy','.pkl') or p.stat().st_size>100_000_000)]
pattern=r'(/home/|/Users/|[A-Z]:\\Users\\|\b(?:LPI|SOP|EXP)-\d+|Track S\d+|6b280f251ba84414f287d486|6b28150eb24e6835cb5c6c60|GLIMMER-RUN2|hf_[a-zA-Z0-9]{24,}|gh[pousr]_\w{24,}|github_pat_\w+|-----BEGIN [A-Z ]*PRIVATE KEY)'
matches=[(p,i) for p in files for i,line in enumerate(p.read_text().splitlines(),1) if re.search(pattern,line,re.I)]
print('scripts/tests files',len(files),'bare asserts',len(a),'host paths/internal IDs/secrets',len(matches),'WEIGHTS='+str(len(w)))
if a or matches or w: raise SystemExit(str((a,matches,w)))

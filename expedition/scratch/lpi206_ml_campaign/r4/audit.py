import ast,re,subprocess,pathlib
files=subprocess.check_output(['git','diff','--cached','--name-only','HEAD^']).decode().splitlines()
if len(files)!=10:raise ValueError(files)
for f in files:
 b=subprocess.check_output(['git','show',':'+f])
 if b!=pathlib.Path(f).read_bytes():raise ValueError(f)
 s=b.decode()
 if re.search(r'(?i)\.(safetensors|bin|pt|gguf)$',f):raise ValueError(f)
 for pat in [r'(?i)/home/|/users/|shahid|[a-z]:\\users\\|LPI-|SOP-|EXP-|Track S|AUDIT-|CS-|KG-|\bTODO\b|FIXME|NotImplementedError',r'(?i)\b(?:hf_(?!reference_|hub_download)|gh[pousr]_|github_pat_|sk-|AKIA|ASIA|xox[baprs]-)[\w-]{12,}|-----BEGIN .*PRIVATE KEY|Bearer\s+[\w.-]{10,}|(?:password|secret|token|api[_-]?key)\s*[:=]\s*["\x27]?[\w./+-]{8,}|://[^/\s]+:[^/\s]+@']:
  if re.search(pat,s):raise ValueError(f)
 if f.endswith('.py') and any(isinstance(x,(ast.Assert,)) for x in ast.walk(ast.parse(s))):raise ValueError(f)
print('PASS 10 files, WEIGHTS=0')

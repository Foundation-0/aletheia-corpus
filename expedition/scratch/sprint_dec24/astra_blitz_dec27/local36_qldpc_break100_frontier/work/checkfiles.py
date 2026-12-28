from pathlib import Path
import json, zipfile, hashlib, csv, re
base=Path('deliverable')
bad=re.compile(r'/home/|/Users/|LOCAL\d+|LPI-|SOP-|Track S|EXP-Q|AUDIT-|CS-|—|claude|codex|gpt-|OpenAI|ChatGPT|Anthropic|Deepmind|Google|Gemini|Mistral|Llama|Qwen|Grok|Copilot|DeepSeek|Bard CLI',re.I)
for p in base.rglob('*'):
    if (p.is_symlink() or p.name.startswith('.') or p.name=='__pycache__' or
        p.suffix in {'.pyc','.o','.olean','.ilean','.html','.so'} or bad.search(str(p))):
        raise ValueError(p)
    if not p.is_file(): continue
    s=p.read_text()
    if bad.search(s):raise ValueError((p,bad.search(s).group()))
    if p.suffix=='.md':
        for link in re.findall(r'\]\(([^)]*)\)',s):
            if not link.startswith('https://') and not (p.parent/link).exists(): raise ValueError((p,link))
    if p.suffix=='.json': json.loads(s)
    if p.suffix=='.py': compile(s,str(p),'exec')
files={'codes/'+p.name:p.read_bytes() for p in (base/'data/codes').glob('*.json')}
if len(files)!=5:raise ValueError('size')
with zipfile.ZipFile('challenge-codes.zip') as z:
    if z.testzip() or sorted(z.namelist())!=sorted(files):raise ValueError('archive entries')
    for key,data in files.items():
        if z.read(key)!=data:raise ValueError(key)
        row=json.loads(data)
        if row['provenance']['authors']!=['Anonymous']:raise ValueError(key)
if hashlib.sha256((base/'lean/CyclicChecks.lean').read_bytes()).hexdigest() not in (base/'results/formal.txt').read_text():
    raise ValueError('stale source')
print('clean tree, links and anonymous archive confirmed')

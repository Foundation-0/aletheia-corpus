import subprocess,re,ast,hashlib,json
from pathlib import Path
pkg=Path('../pr_stage/pr_math0_anti_holospheric_cancellation')
def git(*a):
    return subprocess.check_output(['git','-C',str(pkg),*a])
branch=git('branch','--show-current').decode().strip()
if branch != 'feat/anti-holospheric-cancellation-and-bedrock-dichotomy':raise ValueError(branch)
print(branch)
git('diff','--cached','--check')
names=git('ls-files','--cached').decode().splitlines()
print('staged files',len(names))
lean=0
checks=0
leaks=re.compile(r'/home/|/Users/|Co-Authored-By|\b(?:LPI|SOP|EXP|PREREG)-?\d+|stage_s\d|s\d_fork|\b(?:shahid|mistral|astra|codex|claude|openai|gpt|chatgpt|gemini|anthropic|google|vibe|github|huggingface)\b', re.I)
for n in names:
    src=git('show',':'+n)
    if (pkg/n).read_bytes()!=src or not n.startswith('pkg/') or '.lake/' in n or '.olean' in n: raise ValueError(n)
    text=src.decode()
    if leaks.search(text): raise ValueError(n,leaks.search(text).group())
    if n.endswith('.lean'):
        lean+=1
        if re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|partial|extern|implemented_by|Mathlib|sorryAx)\b',text):raise ValueError(n)
        imports=re.findall('^import (.+)$',text,re.M)
        if any(i!='Init' and not i.startswith('Cancellation.') for i in imports): raise ValueError(imports)
        checks+=len(re.findall('^theorem ',text,re.M))
    if n.endswith('.py'):
        if any(isinstance(x,ast.Assert) or (isinstance(x,ast.Constant) and isinstance(x.value,(float,complex))) or (isinstance(x,ast.Name) and x.id in ('float','complex')) for x in ast.walk(ast.parse(text))): raise ValueError(n)
    print(hashlib.sha256(src).hexdigest(),n)
if lean!=9 or checks!=len(Path('work/join/axioms.log').read_text().splitlines()):raise ValueError('missing module or theorem')
print('PASS',lean,'modules',checks,'theorems')

from pathlib import Path
import ast,re,sys,subprocess,json
here=Path(__file__).resolve().parent
work=Path('/tmp/erdos634_work')
source=work/'erdos_634'
def check(c,msg):
    if not c:
        raise ValueError(msg)
def git(*args):
    return subprocess.check_output(['git',*args],cwd=work,text=True).strip()
paths=set(git('diff','--name-only','main').splitlines())
check(paths and all(s.startswith('erdos_634/') for s in paths),paths)
check(not list(work.rglob('__pycache__')) and not list(work.rglob('*.pyc')), 'bytecode')
check(not git('ls-files','--others','--exclude-standard'), 'untracked files')
git('diff','--check','main')
banned=r'LPI-|SOP-|STRIKE-|Wave|O07|P702|CS-|EXP-|/home/|/tmp/|/Users/|expedition/|GPT|Anthropic|Claude|Gemini|OpenAI|ChatGPT|Codex|Co-Authored-By|__pycache__|\.pyc\b|gh[pousr]_[a-zA-Z0-9]{15,}|github_pat_|BEGIN [A-Z ]*PRIVATE KEY|password=|secret='
files=[work/x for x in paths]+[here/'body.md',here/'title.txt']
for path in files:
    data=path.read_text()
    m=re.search(banned,path.name+'\n'+data,re.I)
    check(m is None, (path,m))
    if path.suffix=='.py':
        for node in ast.walk(ast.parse(data)):
            check(not isinstance(node,(ast.Assert,ast.Div)), (path,ast.dump(node)))
            if isinstance(node,ast.Constant):
                check(not isinstance(node.value,(float,complex)), path)
            if isinstance(node,ast.Name):
                check(node.id not in {'float','complex','eval','exec'},path)
if git('rev-parse','HEAD')!=git('rev-parse','main'):
    author=git('log','-1','--format=%an <%ae>%n%cn <%ce>').splitlines()
    check(author==['Ahraz Arifuddin <shahid@askaconsult.com>']*2,author)
    check(not git('status','--porcelain'), 'dirty')
    check(not re.search(banned,git('log','-1','--format=%B'),re.I),'commit message')
num=0
for pr in json.load(open(here/sys.argv[1])):
    if pr['headRefName']==git('branch','--show-current'):
        continue
    check(len(pr['files'])==pr['changedFiles'],pr['number'])
    cross=paths.intersection(x['path'] for x in pr['files'])
    check(not cross,cross)
    num+=1
print(f'{num} other open PRs with complete lists; OVERLAPPING_FILES=0')
print('CORE_FLOATS=0 BARE_ASSERTS=0 PYCACHE=0 HYGIENE=PASS')

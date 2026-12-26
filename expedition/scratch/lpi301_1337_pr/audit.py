import re,sys,subprocess,pathlib
def git(*args):
 return subprocess.check_output(['git','-C',sys.argv[1],*args],text=True)
base='origin/main'
data=[git('log','--format=fuller',base+'..HEAD'),git('diff','--name-only',base,'HEAD')]
data.extend(l[1:] for l in git('diff','-U0',base,'HEAD').splitlines() if l.startswith('+') and not l.startswith('+++ '))
data.extend(pathlib.Path(p).read_text() for p in sys.argv[2:])
patterns={
'internal IDs':r'(?i)\b(?:LPI|SOP|CS|EXP|KG|AUDIT)-|\bTrack\s*S|#45\d\d',
'host paths':r'/(?:home|Users|root|tmp|mnt|private|opt)/',
'secrets':r'(?i)(?:gh[pousr]_|github_pat_|sk-[a-z0-9]{10}|AKIA[A-Z0-9]{16}|Bearer\s+\S+|PRIVATE KEY|(?:password|token|api.?key|secret)\s*[:=]|://[^/\s]+@)',
'private refs':r'(?i)(?:wave\s*1[89]|expedition|shahid|internal notes|scratch/|private (?:repo|note)|swarm|\.local/|\.codex)',
'tools':r'(?i)\b(?:codex|claude|gpt|openai|anthropic|gemini|copilot|ollama|mistral|chatgpt|gh|CLI|astra)\b',
'prose':r'—|&mdash;|\s–\s|(?i:\b(?:notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay)\b)',
}
for key,pat in patterns.items():
 hits=re.findall(pat,'\n'.join(data))
 print(key,len(hits))
 if hits: raise SystemExit(1)
for p in sys.argv[2:]:
 if p.endswith('body.md'):
  s=pathlib.Path(p).read_text().rstrip()
  end='> Automated posting by agentic team with human oversight.'
  if not s.endswith('\n'+end) or s.count(end)!=1: raise SystemExit(1)
print(set(re.findall(r'https://[^\s)]+','\n'.join(data))))

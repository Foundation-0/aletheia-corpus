"""Additional checks on every byte of the six drafts, including inline code."""
import re,hashlib
from pathlib import Path
root=Path(__file__).resolve().parent.parent
posts=sorted((root/'posts').iterdir())
footer='> Automated posting by agentic team with human oversight.'
assert {p.stem for p in posts}=={'comment_math0_378','comment_interp_39','comment_weft_565','comment_kernels_64','comment_holosphere_36','directive_m1_max_next_wave'}
bans=[
    r'/home/|/Users/|[A-Z]:\\Users\\',
    r'\bV(?:[1-9]|1\d|20)\b|LPI-|SOP-|Track\s+S|CS-|AUDIT-|WHY_?PEEL',
    r'\u2014|&mdash;|&#8212;|&#x2014;|\\textemdash|---|\s(?:--|\u2013)\s',
    r'\b(?:openai|anthropic|apple|nvidia|google|intel|amd|microsoft|meta|qwen\w*|nemotron|gemma\w*|dory\w*|nanbeige\w*|claude|gpt\w*|gemini|codex|chatgpt|llama\w*|deepseek|mistral|grok|opus|sonnet|gh|git|bash|zsh|python\d*|nvcc|clang|nvidia-smi|leanchecker|nanoda|elan|lake|triton|cuda|cli)\b',
    r'notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay|once this ships|when this merges|if this one lands|should be closed'
]
for p in posts:
    t=p.read_text()
    assert p.suffix=='.md' and not p.is_symlink()
    for pat in bans:
        assert not re.search(pat,t,re.I),(p.name,pat)
    assert t.count(footer)==1 and t.endswith('\n\n'+footer+'\n')
    assert '@' not in t and all(l.count('$')%2==0 for l in t.splitlines())
    assert max(len(par) for par in t.split('\n\n'))<=420
    print(p.name,hashlib.sha256(t.encode()).hexdigest(),'footer 1, leaks 0')
d=(root/'posts/directive_m1_max_next_wave.md').read_text()
assert re.findall(r'^(\d)\. ',d,re.M)==list('12345')
assert d.count('https://github.com/Moissanite-Labs/kernels/issues/52')==1
print('6 drafts, 0 host paths, 0 internal IDs, 0 em dashes, 0 name or prose hits')

from pathlib import Path
import sys,ast,subprocess,re
expected={'README.md','WHY_PEEL.md','SPEC.md','verify_cdqi_v4.py','SHA256SUMS'}
files={Path(x) for x in sys.argv[1:]} | {Path(x) for x in expected}
if set(subprocess.check_output(['git','diff','--cached','--name-only','--relative'],text=True).splitlines()) != expected:
    raise SystemExit("Unexpected staging set")
if list(Path.cwd().rglob('__pycache__')) or any(p.suffix in ('.pt','.pth','.ckpt','.bin','.safetensors','.gguf','.npz','.npy','.pyc') for p in Path.cwd().rglob('*')):
    raise SystemExit("Study contains binary or cache")
rules={
 'host':r'/home/|/Users/|[A-Z]:\\Users\\',
 'internal':r'\b(?:Track\s+S|SOP-|LPI-|EXP-|CS-|KG-|W1[89]-|AUDIT-)',
 'names':r'\b(?:OpenAI|Anthropic|Mistral|Cohere|DeepMind|Google|Meta|NVIDIA|Intel|AMD|Apple|Metal|ANE|CUDA[ ]GPU|Microsoft|Amazon|Alibaba|Grok|GPT|ChatGPT|Qwen|Llama|Gemini|Claude|Opus|Codex|DeepSeek|Dory|Astra|Sonnet|Phi-\d|M1 Max|RTX|H100)(?:[ -]?\d|\b)',
 'credentials':r'-----BEGIN [A-Z ]*PRIVATE KEY|gh[pousr]_[a-z0-9]{20,}|github_pat_|hf_[A-Za-z0-9]{20,}|sk-(?:proj-)?[\w-]{20,}|AKIA[A-Z0-9]{16}|xox[baprs]-|\b(?:passw(?:or)?d|auth_token|api[_-]?key|access[_-]?token|secret|bearer)\b|https?://[^/\s]*@',
 'dash':r'—| – | -- |&mdash;|\\textemdash',
 'cache':r'__pycache__|\.(?:safetensors|ckpt|pt|pth|bin|gguf|pyc)\b',
}
for f in sorted(files):
    data=f.read_text()
    for rule,pattern in rules.items():
        bad=re.search(pattern,data,re.I)
        if bad:raise SystemExit(f"{f} fails {rule} at {bad.start()}")
    if f.suffix=='.py' and any(isinstance(x,ast.Assert) for x in ast.walk(ast.parse(data))):raise SystemExit('bare assert')
    print('clean',f.name)
print('WEIGHTS=0 bare_asserts=0')

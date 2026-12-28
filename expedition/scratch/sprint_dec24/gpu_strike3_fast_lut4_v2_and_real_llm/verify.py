from pathlib import Path
import re,ast
D=Path('deliverable')
for p in Path('.').rglob('*'):
    if p.suffix.lower() in ('.safetensors','.bin','.pt','.pth','.ckpt','.gguf'):
        raise RuntimeError(f'weight {p}')
    if p.suffix=='.py':
        source=p.read_text()
        if any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(source))):
            raise RuntimeError(f'bare assertion {p}')
        compile(source,str(p),'exec')
    if D not in p.parents:
        continue
    if p.is_symlink() or '__pycache__' in p.parts:
        raise RuntimeError(f'unexpected package entry {p}')
    if not p.is_file():
        continue
    if p.read_bytes().startswith(b'\x7fELF'):
        raise RuntimeError(f'object {p}')
    leak=re.search(r'/home/|LOCAL|GPU_STRIKE|LPI-|SOP-|CS-\d|EXP-Q|Track S|sprint_dec|Qwen|Dory|Nemotron|NVIDIA|GeForce|RTX\s?3080|Hugging\s?Face|OpenAI|Gemini|Codex|Claude|Aletheia|Anthropic|Shahid|hf_[A-Za-z0-9]{20}|sk-[A-Za-z0-9]{20}|BEGIN (RSA |OPENSSH )?PRIVATE KEY',str(p)+'\n'+p.read_text(),re.I)
    if leak:
        raise RuntimeError(f'forbidden text {p} {leak.group()}')
print('source and package checks passed')

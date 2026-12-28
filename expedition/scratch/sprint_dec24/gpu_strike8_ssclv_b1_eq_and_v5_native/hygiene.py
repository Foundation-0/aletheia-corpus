from pathlib import Path
import ast,gzip,re,hashlib
root=Path("deliverable")
pattern=re.compile(r"—|aletheia|[.]gemini|[.]venvs|/home/|GPU_STRIKE|LPI-|SOP-|AUDIT-|Track S|#45\d\d|openai|claude|agent|anthropic|gemini|codex|chatgpt|google|salesforce|nvidia|microsoft|huggingface|grok|EXP-Q|CS-|dory|nemotron|qwen|gemma|llama|spheremap|deepseek",re.I)
seen=0
for path in sorted(root.rglob("*")):
 if path.name.endswith(".tar.gz") or path.is_symlink() or path.name=="__pycache__": raise RuntimeError(path)
 if path.is_dir(): continue
 if path.suffix in (".bin",".pt",".pth",".safetensors",".ckpt",".gguf",".so",".o",".pyc") or path.read_bytes().startswith(b'\x7fELF'):
    raise RuntimeError(path)
 text=gzip.decompress(path.read_bytes()).decode() if path.suffix=='.gz' else path.read_text()
 if pattern.search(text):
    raise RuntimeError((path,set(pattern.findall(text))))
 if path.suffix==".py":
    seen+=1
    if any(isinstance(node,ast.Assert) for node in ast.walk(ast.parse(text))):raise RuntimeError(path)
print(seen,"Python files checked")

"""Local publication surface check. Inspect raw bytes, parsed JSON and tensor headers."""
from pathlib import Path
import ast,hashlib,json,re,sys,subprocess
D=Path("deliverable")
R=Path.home()/"hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v3"
patterns=[r"/home/|/Users/|\$HOME|\.venvs/|/tmp/|/mnt/|/root/|shahid|ahrazzle|ahraz|aletheia|host_resource_guard|verify_apros_gate|Projects/expedition|lpi239|gpu_strike|scratch/sprint|strike1[89]|strike2[01]|lpi-|sop-|cs-\d|exp-q|audit-|track s\b|kg-\d|W1[89]-|W2[01]-|\bASTRA\b",r"\b(?:anthropic|gemini|claude|codex|chatgpt|openai|gpt-[0-9]|gemma|grok|mistral|hermes|antigravity|qwen|copilot)\b"]
illegal=re.compile("|".join(patterns),re.I)
def inspect(p):
    if p.suffix==".safetensors":
        with p.open("rb") as f:
            n=int.from_bytes(f.read(8),"little")
            body=f.read(n).decode()
            if "__metadata__" in json.loads(body):
                raise RuntimeError("unexpected metadata")
            needle=[x.encode() for x in ('[REDACTED_SECRET:unix_home_path]','ALETHEIA_RESOURCE_GUARD_ACTIVE','host_resource_guard.py','verify_apros_gate.py','Projects/expedition','lpi239','gpu_strike','ahrazzle')]
            overlap=b""
            while data:=f.read(2**23):
                data=overlap+data
                if any(t in data for t in needle):
                    raise RuntimeError("binary leak")
                overlap=data[-64:]
    else:
        body=p.read_text()
    if p.suffix==".py" and any(isinstance(n,ast.Assert) for n in ast.walk(ast.parse(body))):
        raise RuntimeError("bare assertion")
    checks=[p.name,body]
    if p.suffix in (".json",".safetensors"):
        checks.append(json.dumps(json.loads(body),ensure_ascii=False))
    for v in checks:
        hits=set(illegal.findall(v))
        if hits:
            print("review",p.name,sorted(hits))
            return False
    return True

def run(root,seal):
    paths=sorted(root.rglob("*"))
    if any(p.is_symlink() or p.name.startswith(".") or p.name=="__pycache__" for p in paths):
        raise ValueError("strays")
    files=[p for p in paths if p.is_file() and p.name!="SHA256SUMS"]
    if root==D:
        if any(p.suffix in (".bin",".safetensors",".pt",".pth",".gguf",".slqi",".slhs",".ckpt",".logits",".npy",".npz",".onnx",".pkl") or p.stat().st_size>2**22 for p in files):
            raise ValueError("weights")
        if any(p.suffix not in (".md",".py",".sh",".json",".sha256",".log") for p in files):
            raise ValueError("unexpected file")
    else:
        expected=set("LICENSE NOTICE NOTICE_UPSTREAM_LICENSE.txt README.md config.json generation_config.json chat_template.jinja tokenizer.json tokenizer_config.json special_tokens_map.json lut4.py model.safetensors test_cpu.py verify_gpu.py verification.json measurements.json".split())
        if {str(p.relative_to(root)) for p in files}!=expected:
            raise ValueError("release files")
        pins=json.loads((D/"pins.json").read_text())
        for p in files:
            k=p.name if p.name!="NOTICE" else "LICENSE"
            if k in pins["source"] and k!="model.safetensors" and hashlib.sha256(p.read_bytes()).hexdigest()!=pins["source"][k]:
                raise ValueError(p.name)
    ok=[inspect(p) for p in files]
    if not all(ok):
        raise ValueError("leak")
    print(root.name,"files",len(files),"leaks=0 bare_asserts=0 strays=0 caches=0", "WEIGHTS=0" if root==D else "WEIGHTS=1")
    if seal:
        def line(p):
            with p.open("rb") as f:
                return hashlib.file_digest(f,"sha256").hexdigest()+"  "+str(p.relative_to(root))+"\n"
        manifest=root/"SHA256SUMS"
        manifest.write_text("".join(map(line,files)))
        if not inspect(manifest):
            raise ValueError("manifest")
        report=subprocess.check_output(["sha256sum","-c","SHA256SUMS"],cwd=root,text=True)
        if report.count(": OK")!=len(files):
            raise ValueError("coverage")
        print("verified",len(files),hashlib.sha256(manifest.read_bytes()).hexdigest())

run(D,"--seal" in sys.argv)
if R.exists():
    run(R,"--seal" in sys.argv)

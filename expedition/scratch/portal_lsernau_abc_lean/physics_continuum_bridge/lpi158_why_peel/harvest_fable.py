import json
from pathlib import Path

base = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/physics_continuum_bridge/lpi158_why_peel")
chunks = []
for name in ("fable_peel.log", "fable_synth.log"):
    src = base / name
    if not src.exists():
        continue
    for n, line in enumerate(src.read_text(errors="replace").splitlines(), 1):
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            obj = json.loads(line)
        except Exception:
            continue
        role = obj.get("type", "")
        blocks = obj.get("message", {}).get("content", [])
        if not isinstance(blocks, list):
            blocks = [blocks]
        for b in blocks:
            if not isinstance(b, dict):
                continue
            bt = b.get("type", "")
            if bt in ("text", "thinking"):
                txt = (b.get("text") or b.get("thinking") or "").strip()
                if txt:
                    chunks.append(f"## {name}:L{n} {role}/{bt}\n{txt}\n")
            elif bt == "tool_use" and b.get("name") == "Write":
                inp = b.get("input", {})
                if isinstance(inp, dict) and inp.get("content"):
                    chunks.append(f"## {name}:L{n} WRITE {inp.get('file_path','')}\n{inp['content']}\n")

out = base / "FABLE_HARVEST_FULL.md"
text = "\n".join(chunks)
out.write_text(text)
print(f"blocks={len(chunks)} bytes={len(text.encode())}")

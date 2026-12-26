import json, sys, pathlib

def dump_codex(src, dst):
    msgs = []
    for line in pathlib.Path(src).read_text(errors="replace").splitlines():
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            obj = json.loads(line)
        except Exception:
            continue
        if obj.get("type") == "item.completed":
            it = obj.get("item", {})
            if it.get("type") == "agent_message" and it.get("text"):
                msgs.append(it["text"])
    out = "\n\n---\n\n".join(msgs)
    pathlib.Path(dst).write_text(out)
    print(f"codex msgs={len(msgs)} bytes={len(out)} lines={out.count(chr(10))+1}")
    if msgs:
        print("=== LAST CODEX MSG (first 35 lines) ===")
        for ln in msgs[-1].splitlines()[:35]:
            print(ln[:160])

def inspect_claude(src, dst):
    texts = []
    tools = []
    for line in pathlib.Path(src).read_text(errors="replace").splitlines():
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            obj = json.loads(line)
        except Exception:
            continue
        if obj.get("type") == "assistant":
            for blk in obj.get("message", {}).get("content", []):
                if blk.get("type") == "text" and blk.get("text"):
                    texts.append(blk["text"])
                elif blk.get("type") == "tool_use":
                    tools.append(f"{blk.get('name')}({str(blk.get('input', {}))[:80]})")
    pathlib.Path(dst).write_text("\n\n---\n\n".join(texts))
    print(f"claude texts={len(texts)} tools={len(tools)} last_tools={tools[-5:]}")
    if texts:
        print("=== LAST CLAUDE TEXT (first 20 lines) ===")
        for ln in texts[-1].splitlines()[:20]:
            print(ln[:160])

if __name__ == "__main__":
    base = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade")
    dump_codex(base / "blinded_audit_k4_astra63.jsonl", base / "BLINDED_AUDIT_K4_ASTRA_LOG_MSGS.md")
    inspect_claude(base / "self_meta_opus56_finish.jsonl", base / "OPUS56_META_PARTIAL.md")

import json

with open('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/w2_1b_hexagon_vibe.log') as f:
    raw = f.read()
start = raw.index('[')
data, end = json.JSONDecoder().raw_decode(raw[start:])

out = []
for i, e in enumerate(data):
    t = e.get('type', '?')
    if t == 'reasoning':
        text = e.get('text', '')
        out.append(f"===== [{i}] REASONING =====\n{text}\n")
    elif t == 'message' and e.get('role') == 'assistant':
        c = e.get('content', [])
        if isinstance(c, list):
            for item in c:
                if item.get('type') == 'text':
                    out.append(f"===== [{i}] ASSISTANT TEXT =====\n{item.get('text','')}\n")

with open('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_vibe_followup/parsed_reasoning.txt', 'w') as f:
    f.write('\n'.join(out))

print(f"Wrote {len(out)} entries, total {sum(len(x) for x in out)} chars")

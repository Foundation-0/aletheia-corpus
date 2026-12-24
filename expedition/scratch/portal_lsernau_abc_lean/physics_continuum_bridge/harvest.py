"""Extract notes, calls and findings verbatim with JSONL source lines."""
import json
from pathlib import Path
source = Path(__file__).with_name('fable_physics_continuum.log')
for n, row in enumerate(source.open(), 1):
    event = json.loads(row)
    role = event['type']
    blocks = event.get('message', {}).get('content', [])
    for b in blocks if isinstance(blocks, list) else [blocks]:
        if not isinstance(b, dict):
            b = {'type':'text','text':b}
        if b['type'] in ('text','tool_use','tool_result'):
            print(f"@@ {n} {role} {b['type']} {b.get('name','')}")
            data = event.get('tool_use_result') or b.get('text', b.get('content', b.get('input')))
            print(data['stdout'] + data['stderr'] if isinstance(data, dict) and 'stdout' in data else data)

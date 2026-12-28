import json,re
from pathlib import Path
catalog=[json.loads(x) for x in Path('../deliverable/data/portal/catalog.jsonl').read_text().splitlines()]
for r in catalog:
 if sum(len(x) for y in r['statements'] for x in y['expressions'])<24:print(r['index'],r['result'])

from pathlib import Path
import json
s=json.loads(Path('finalseeds.json').read_text())
order=[43 if i==17 else i for i in range(14,40)]
tab=',\n'.join('    '+json.dumps(s[str(i)],separators=(',',':')) for i in order)
f=Path('Front.lean').read_text()+Path('Back.txt').read_text().replace('TABLE',tab)
Path('Fourteen.lean').write_text(f)

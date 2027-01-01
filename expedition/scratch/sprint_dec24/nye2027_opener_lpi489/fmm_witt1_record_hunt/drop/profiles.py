from pathlib import Path
import json
for f in [Path('../literature/5x5x5.json')]+sorted(Path('sym').glob('*_r93_Z.json')):
    x=json.loads(f.read_text())
    terms=x.get('terms',x.get('integer_or_fraction_terms_row_major_ABC'))
    print(f,len(terms))
    for t in terms:
        for u in t: print(*u)

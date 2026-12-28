"""Extract the terms, definition and links from the two saved OEIS views."""
from html import unescape
from pathlib import Path
import re

folder = Path('evidence')
page = (folder / 'oeis.html').read_text()
source = (folder / 'oeisinternal.html').read_text()
fields = [unescape(s.strip()) for s in re.findall(r'<tt>(%.*?)</tt>', source, re.S)]
name, = [row[3:] for row in fields if row.startswith('%N ')]
data, = [row[3:] for row in fields if row.startswith('%S ')]
terms = [int(x) for x in data.split(',')]
if name not in page or ', '.join(map(str, terms)) not in page or '%O 1,2' not in fields:
    raise ValueError('inconsistent OEIS views')
for n,expected in enumerate(terms, 1):
    value = int(Path(f'deliverable/receipts/{n}.txt').read_text().split()[-1])
    if value != expected:
        raise ValueError(f'term {n} differs')
(folder / 'record.txt').write_text('\n'.join(fields)+'\n')
print('https://oeis.org/A380592')
print('https://oeis.org/A380592/internal')
print(name)
print('Published and recomputed:', terms)
print('Formula fields:', sum(row.startswith('%F ') for row in fields))

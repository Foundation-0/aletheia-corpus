"""Compare each local portal record with the downloaded problem and discussion."""
from pathlib import Path
from html import unescape
import re
import json

base = Path(__file__).resolve().parent
catalog = base.parent
evidence = catalog / 'full_solve_live_evidence'
rank = next(it for it in json.loads((catalog / 'FULL_SOLVE_CANDIDATES_RANKED.json').read_bytes())
            if it['problem_number'] == 352)
markdown = (catalog / 'FULL_SOLVE_CANDIDATES_RANKED.md').read_text().split('## 5. [#352]')[1].split('## 6.')[0]
rec = json.loads((evidence / 'extracted.json').read_bytes())['352']
pages = {}
for name, label in [('problem','352'), ('thread','forum_thread_352'),
                    ('discuss','forum_discuss_352'), ('claims','forum_thread_352_proof-claims')]:
    archived = (evidence / ('352_' + name + '.html')).read_text()
    pages[name] = (base / 'refs' / (label + '.html')).read_text()
    def normalize(content):
        clean = re.sub('data-cfemail="[a-f0-9]+"', 'data-cfemail=""', content)
        return re.sub(r'<script>\(function\(\)\{function c\(\).*?</script>', '', clean)
    if normalize(archived) != normalize(pages[name]):
        raise SystemExit('content changed in ' + name)
    print(name, 'matches stored HTML after omitting Cloudflare email tokens and injected challenge script')
statement = unescape(re.search('<div id="content">([^<]*)</div>', pages['problem']).group(1)).strip()
if not (statement == rec['statement'] == rank['exact_statement'] and statement in markdown
        and rank['falsification_trap_check'] in markdown):
    raise SystemExit('statement/trap mismatch')
print('MATCH', statement)
ids = re.findall('<li id="post-([0-9]+)"', pages['thread'])
if ids != [p['id'] for p in rec['posts']] or len(set(ids)) != 17:
    raise SystemExit('forum id mismatch')
if re.search('<li id="post-',pages['claims']) or rec['claims'] or rec['expositions']:
    raise SystemExit('claims or expositions changed')
print('Matches all 17 IDs in order', ', '.join(ids))
print('No claims or expositions in these records.')

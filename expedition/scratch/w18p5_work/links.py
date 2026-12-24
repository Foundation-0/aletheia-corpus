import sys, re, os
from html.parser import HTMLParser
from urllib.parse import urlsplit, unquote
root = sys.argv[1]
files = ['docs/index.html','docs/paper/index.html','docs/paper/value-brake-bit-allocation/index.html','docs/paper/sleep-consolidation-resolvent/index.html']
class P(HTMLParser):
    def __init__(s): super().__init__(); s.refs=[]; s.ids=set()
    def handle_starttag(s, t, a):
        a=dict(a)
        if 'id' in a: s.ids.add(a['id'])
        for k in ('href','src'):
            if a.get(k): s.refs.append((t,k,a[k]))
cache={}
def parse(path):
    if path not in cache:
        p=P(); p.feed(open(path,encoding='utf-8').read()); cache[path]=p
    return cache[path]
total=broken=ext=0
for f in files:
    fp=os.path.join(root,f); p=parse(fp)
    for t,k,v in p.refs:
        if v.startswith(('http://','https://','mailto:','data:','javascript:')) or '${' in v: ext+=1; continue
        total+=1
        u=urlsplit(v); path=unquote(u.path)
        tgt = fp if not path else os.path.normpath(os.path.join(os.path.dirname(fp), path))
        if os.path.isdir(tgt): tgt=os.path.join(tgt,'index.html')
        ok=os.path.isfile(tgt) and tgt.startswith(os.path.join(root,'docs'))
        if ok and u.fragment and tgt.endswith('.html'):
            ok = u.fragment in parse(tgt).ids
        if not ok: broken+=1; print('BROKEN', f, v)
print('internal refs checked', total, 'broken', broken, 'external skipped', ext)

import re, json
from pathlib import Path
from functools import lru_cache
root=Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo')
out=Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/bsd_verge_scan')
changed=set((out/'merged_files.txt').read_text().splitlines())
excluded=set((out/'shared_costs_files.txt').read_text().splitlines())
@lru_cache(None)
def check(module):
    p=Path(*module.split('.')).with_suffix('.lean'); src=root/p; obj=root/'.lake/build/lib/lean'/p.with_suffix('.olean')
    if not src.exists(): return ('missing source '+str(p),)
    if not obj.exists(): return ('missing olean '+str(p),)
    if str(p) in changed or str(p) in excluded: return ('changed/excluded '+str(p),)
    if src.stat().st_mtime_ns>obj.stat().st_mtime_ns: return ('source newer '+str(p),)
    problems=[]
    for line in src.read_text().splitlines():
        m=re.match(r'^\s*(?:public\s+|private\s+|meta\s+)*import\s+([^/]+)',line)
        if m:
            for imp in m.group(1).split():
                if imp.startswith('OAI.'):
                    problems.extend(check(imp))
    return tuple(problems)
res=[]
for area in ['HeckeWeil','Transcendence','BSD/RADCOM/C10','BSD/RADCOM/C11','BSD/RADCOM/C12','BSD/RADCOM/C13','BSD/RADCOM/C14','BSD/RADCOM/C15','RankCircuits']:
    paths=list((root/'OAI/NumberTheory'/area).rglob('*.lean'))
    valid=[]
    for p in paths:
        rel=p.relative_to(root); mod='.'.join(rel.with_suffix('').parts)
        if not check(mod):
            valid.append((len(p.read_text().splitlines()),str(rel)))
    valid.sort(reverse=True)
    res.append({'area':area,'source_files':len(paths),'fresh_eligible':len(valid),'largest':valid[:20]})
(out/'freshness_inventory.json').write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps(res,indent=2))

import json, os, subprocess
from pathlib import Path
root = Path(os.environ['ROOT'])
queue = root / 'cartography/UPSTREAM_PR_QUEUE.md'
before = queue.read_text()
lines = before.splitlines(keepends=True)
def head(d):
    return Path('audit',d,'head').read_text().strip()
hkv = head('HKV')
url = f'https://github.com/ashhart/HKV/blob/{hkv}'
l4 = url+'/palimpsest/mlx_x0/l4_archive.py#L134-L177'
mla = url+'/horizonkv/torch_mla.py#L393-L465'
receipt = ['# Upstream contributions', '', '| Queue item | Repository and checked HEAD | Action and live link | Live apros |','| --- | --- | --- | --- |']
entries = [
('HKV-01','ashhart/HKV','',l4),
('HKV-02','ashhart/HKV','',mla),
('KATAGO-01','hzyhhzy/KataGo_Transformer','scale','Infinity reproduced in CPU bit arithmetic. NaN wrap is conditional.'),
('CYBERTOFUE-01','CyberTofue/Superintelligence-4','packed','CPU regression failed on base and passed on the patch. Padded logit delta fell to 0.'),
('CYBERTOFUE-02','CyberTofue/Superintelligence-1','config','Current HF revision verified. Export can set zero intentionally at `export.py:198-199`.'),
('CYBERTOFUE-03','CyberTofue/Superintelligence-1','selection','Synthetic loader confirmed 32 in round one and 64 in round two (`config.py:110,135`, `grpo_r2.py:78-88`).')]
for item,repo,key,detail in entries:
    sha = head(repo.split('/')[1])
    indices = [i for i,s in enumerate(lines) if f'`PRQ-{item}`' in s]
    if len(indices)!=1: raise ValueError(item)
    idx = indices[0]
    if not key:
        if item=='HKV-01':
            lines[idx] = lines[idx].replace('`PENDING_PI_SIGNOFF`', '`SKIPPED_ALREADY_FIXED`').replace('3rd-party `MIT` PR candidates',f'Public MIT, no CONTRIBUTING.md. HEAD `{hkv}` already uses [upward scale rounding]({l4}) and [direct division with outward checks]({mla}). CPU replay missed 0/2,000 and 0/3,152 respectively. No post. Earlier audit')
        action = f'[Skipped, fixed in source]({detail})'
        status = 'N/A, no post'
    else:
        live = json.loads(Path('live',key+'.json').read_text())
        link = live['html_url']
        if live['state']!='open' or not link.startswith('https://github.com/'+repo+'/'): raise ValueError(link)
        for ext in ['.md','.title.txt']:
            if Path('live',key+ext).read_bytes()!=Path('drafts',key+ext).read_bytes(): raise ValueError(key)
        if Path('results',key+'.live.log').read_text().count('0 failure(s), 0 warning(s)')!=2: raise ValueError(key)
        kind = 'PR' if key=='packed' else 'Issue'
        action = f'[{kind} #{live["number"]}]({link})'
        status = '0/0'
        extra = f' Patch `{live["head"]["sha"]}`.' if key=='packed' else ''
        lines[idx] = lines[idx].replace('`AWAITING_PI_SIGNOFF` | ',f'`OPEN (3P)` | {action} (`SUBMITTED`, public, no CONTRIBUTING.md, HEAD `{sha}`, live apros 0/0).{extra} {detail} ')
        if key=='selection': lines[idx]=lines[idx].replace('(default 32)','(round one default 32)')
        if key=='scale': lines[idx]=lines[idx].replace('Raw NaN bits can wrap the signed exponent path and saturate finite siblings.','If raw NaN bits reach the addition and signed arithmetic wraps, the exponent clamps to 1.')
    receipt.append(f'| `PRQ-{item}` | {repo} `{sha}` | {action} | {status} |')
if sum(x!=y for x,y in zip(lines,before.splitlines(keepends=True)))!=5: raise ValueError('Unexpected row count')
receipt += ['', 'All four repositories were public. HKV and KataGo_Transformer use MIT. Both Superintelligence repositories use Apache-2.0.', 'No CONTRIBUTING.md, contribution template or CLA requirement found. All open and closed issues and PRs checked.', 'Checks ran on CPU without downloaded weights. Each live title and body matched its draft and passed the strict duplicate check.', 'The NaN case assumes signed wraparound. The release checkpoint and its selection process remain unverified.']
if len(receipt)>30: raise ValueError('line limit')
Path('results/queue.before.md').write_text(before)
candidate = Path('results/queue.after.md')
candidate.write_text(''.join(lines).replace('`1337isnot1337/erdos-99` retired `2026-12-23` (no PRs/issues/agents)', '`1337isnot1337/erdos-99` retired `2026-12-23` (no pull requests, issues or agents)'))
def audit(p):
    subprocess.run(['aletheia','audit-check',str(p),'--safety-scan','--include-host-hygiene'],check=True)
audit(candidate)
if queue.read_text()!=before: raise ValueError('Queue changed during verification')
queue.write_text(candidate.read_text())
audit(queue)
Path('SHIP_RECEIPT.md').write_text('\n'.join(receipt)+'\n')

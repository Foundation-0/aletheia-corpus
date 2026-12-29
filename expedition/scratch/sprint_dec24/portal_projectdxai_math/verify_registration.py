import hashlib, json, pathlib
EXP = pathlib.Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition')
WORK = EXP / 'scratch/sprint_dec24/portal_projectdxai_math'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
files = [EXP/'cartography/PI_IDEAS_LEDGER.md', EXP/'cartography/PI_INBOX.jsonl',
         EXP/'cartography/frontier_portals.md', EXP/'cartography/EXPERIMENTATION_QUEUE.md',
         EXP/'verification/AUDIT_LOG.md', EXP/'cartography/UPSTREAM_PR_QUEUE.md',
         WORK/'PROJECTDXAI_MATH_REPORT.md']
for p in files:
    print(p.relative_to(EXP), sha(p), 'LPI-419 count=', p.read_text().count('LPI-419'))
# JSONL validity
lines = (EXP/'cartography/PI_INBOX.jsonl').read_text().splitlines()
objs = [json.loads(l) for l in lines]
print('JSONL valid lines', len(objs), 'last id', objs[-1]['id'])
rep = sha(WORK/'PROJECTDXAI_MATH_REPORT.md')
audit = (EXP/'verification/AUDIT_LOG.md').read_text()
print('report hash in AUDIT_LOG:', rep in audit)
print('placeholders remaining:', '<H_' in (WORK/'PROJECTDXAI_MATH_REPORT.md').read_text())
print('queue WIP header:', [l for l in (EXP/'cartography/EXPERIMENTATION_QUEUE.md').read_text().splitlines() if l.startswith('## Active Ranked Queue')][0][:220])

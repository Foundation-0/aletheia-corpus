#!/usr/bin/env python3
"""Surgical SOP-12 registration for LPI-419 (all 5 files + UPSTREAM_PR_QUEUE candidate)."""
import hashlib, json, pathlib
EXP = pathlib.Path('[REDACTED_SECRET:unix_home_path]/Projects/expedition')
WORK = EXP / 'scratch/sprint_dec24/portal_projectdxai_math'

def sha256(p):
    h = hashlib.sha256()
    with p.open('rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def append(path, frag):
    before = path.stat().st_size
    data = frag.read_text()
    with path.open('ab') as f:
        f.write(data.encode('utf-8'))
    assert path.stat().st_size == before + len(data.encode('utf-8'))
    return sha256(path)

ledger = EXP / 'cartography/PI_IDEAS_LEDGER.md'
inbox = EXP / 'cartography/PI_INBOX.jsonl'
frontier = EXP / 'cartography/frontier_portals.md'
queue = EXP / 'cartography/EXPERIMENTATION_QUEUE.md'
audit = EXP / 'verification/AUDIT_LOG.md'
upstream = EXP / 'cartography/UPSTREAM_PR_QUEUE.md'

# Guard against duplicate registration
for p in (ledger, inbox, frontier, queue, audit):
    assert 'LPI-419' not in p.read_text(), f'LPI-419 already present in {p}'

h_ledger = append(ledger, WORK / 'append_ledger.md')
h_inbox = append(inbox, WORK / 'append_inbox.jsonl')
h_frontier = append(frontier, WORK / 'append_frontier.md')

# Validate JSONL strictly
lines = inbox.read_text().splitlines()
assert json.loads(lines[-1])['id'] == 'LPI-419'

# Queue header surgical WIP update + row append
qtext = queue.read_text()
old_hdr = '## Active Ranked Queue (21 K-09-counted open rows + 1 `RUNNING` frontier row + 1 reserved program slot; active WIP `23/25 <= 25`, 2026-12-29 `LPI-418`'
new_hdr = '## Active Ranked Queue (22 K-09-counted open rows + 1 `RUNNING` frontier row + 1 reserved program slot; active WIP `24/25 <= 25`, 2026-12-29 `LPI-419`'
assert qtext.count(old_hdr) == 1
queue.write_text(qtext.replace(old_hdr, new_hdr, 1))
h_queue = append(queue, WORK / 'append_queue_row.md')
h_upstream = append(upstream, WORK / 'append_upstream.md')

# Patch report hash placeholders
report = WORK / 'PROJECTDXAI_MATH_REPORT.md'
rtext = report.read_text()
for key, val in [('<H_LEDGER>', h_ledger), ('<H_INBOX>', h_inbox),
                 ('<H_FRONTIER>', h_frontier), ('<H_QUEUE>', h_queue),
                 ('<H_UPSTREAM>', h_upstream)]:
    assert rtext.count(key) == 1, key
    rtext = rtext.replace(key, val)
report.write_text(rtext)
h_report = sha256(report)

# Append AUDIT_LOG preregistration receipt with final report SHA-256
audit_entry = f"""
## 2026-12-29T02:05Z | `LPI-419` — Full T⁰ `ProjectDXAI/math` Excavation + Paper XL Discovery + SOP-12 Living Registration

- **T⁰ excavation (CPU-only, `PYTHONDONTWRITEBYTECODE=1`, zero GPU, zero external posts):** `gh auth status` OK; `gh api repos/ProjectDXAI/math` (`isPrivate=false`, HEAD `606354db541ace136a7a037a8bf54792108f9d57`, 1 branch `main`, 0 non-default, 0 open PRs, 0 open issues, 2 releases `v0.12.0`/`v0.13.8`, 11 stars, `NOASSERTION` = MIT code + CC BY 4.0 docs, no `CONTRIBUTING.md`); all 7 public `orgs/ProjectDXAI/repos` (`isPrivate=false`) with per-repo branches/PRs/issues in `ORG_REPOS_DETAIL.json`; `orgs/ProjectDXAI/members` `[]`. Clone `scratch/sprint_dec24/portal_projectdxai_math/repo_math` (`--depth 1`): 554 files / 43,367,975 B / 246,122 lines; 40 papers (44 `.tex`, 47 `.pdf`, 561 TeX theorem/lemma environments), 252 Lean / 118,134 lines / 10,504 decls / 7,189 theorems (**0 `sorry`/`sorryAx`/`admit`/custom `axiom`/`unsafe`/`partial` in code**, 3,089 `#print axioms`) = 227 zero-import modules (114,340 lines, 7,112 theorems) + 25 nested-package Paper XL modules (3,794 lines, 112 decls / 77 theorems, 27 imports); 42 Python verifiers (1,899 defs/classes), 50 JSON receipts, 8 certificates. Spot-check `lean` v4.37.1 RC=0 with `does not depend on any axioms` on 3 modules. Executed Paper XL verifiers: `verify_offdiagonal_quotient_matroid_filtrations.py` PASS (1,359,330 exact integer checks, 0 failures, 2.563 s) + `verify_offdiagonal_matroid_4kernel.py` PASS (18/18 thms, 24 leaves, 3,371 active LOC, max 223, `axioms=[]`, 5/5 faults, 25.879 s).
- **SHA-256 preregistration receipt (excavation report):** `scratch/sprint_dec24/portal_projectdxai_math/PROJECTDXAI_MATH_REPORT.md` = `{h_report}`. Full inventory `PORTAL_INVENTORY.md`; link DAG `PORTAL_LINK_DAG.md` (122 distinct public URLs); domain-stripped interpose text `domain_stripped_summary.txt`; `interpose_hits.json` (4/7 pillars: `pure_math_formal` 16, `optimization_quantization` 9, `architecture_silicon` 6, `verification_swarm` 2; bio/physical/historical 0 — Law-5 guard).
- **ID confirmation:** exact max `LPI-*` across `cartography/` + `verification/` before registration = `LPI-418`; `LPI-417` used in `UPSTREAM_PR_QUEUE.md` §F; next free = **`LPI-419`**. Registered across all 5 living files: `cartography/PI_IDEAS_LEDGER.md` (SHA-256 `{h_ledger}`), `cartography/PI_INBOX.jsonl` (`id=LPI-419`, `ACTIVE`, JSONL valid; SHA-256 `{h_inbox}`), `cartography/frontier_portals.md` (Portal H; SHA-256 `{h_frontier}`), `cartography/EXPERIMENTATION_QUEUE.md` (row 143 `EXP-Q-DEC29-PROJECTDXAI-MATH-EXCAVATE`, `IN_PROGRESS`; header WIP `23/25 -> 24/25 <= 25`, 22 K-09 open + 1 RUNNING + 1 reserved LPI-347 slot, no closure needed; SHA-256 `{h_queue}`), `verification/AUDIT_LOG.md` (this entry). Upstream candidates A/B recorded as `CANDIDATE` in `cartography/UPSTREAM_PR_QUEUE.md` §J (SHA-256 `{h_upstream}`); zero PR/issue/contact pending SOP-23 PI sign-off. Hygiene: CPU-only ledger edits, zero GPU usage, no secrets or internal IDs introduced.
"""
with audit.open('ab') as f:
    f.write(audit_entry.encode('utf-8'))
h_audit = sha256(audit)

print(json.dumps({'LPI': 'LPI-419', 'report': h_report,
                  'PI_IDEAS_LEDGER.md': h_ledger, 'PI_INBOX.jsonl': h_inbox,
                  'frontier_portals.md': h_frontier, 'EXPERIMENTATION_QUEUE.md': h_queue,
                  'AUDIT_LOG.md': h_audit, 'UPSTREAM_PR_QUEUE.md': h_upstream}, indent=1))

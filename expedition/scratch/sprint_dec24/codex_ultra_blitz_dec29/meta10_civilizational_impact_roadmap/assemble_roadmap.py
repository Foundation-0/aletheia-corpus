"""Render the two data sections in the authored report from a reviewed freeze."""
from collections import Counter
from fractions import Fraction
import csv
import hashlib
import json
from pathlib import Path
import re
import sys

home=Path(__file__).resolve().parent
target=home/'META10_CIVILIZATIONAL_IMPACT_ROADMAP_REPORT.md'
def table(name):
    with (home/name).open(newline='') as f:
        yield from csv.DictReader(f,delimiter='\t')
def sha(name):
    return hashlib.sha256((home/name).read_bytes()).hexdigest()
def require(condition,reason):
    if not condition:raise ValueError(reason)
def render():
    meta=json.loads((home/'inventory.json').read_bytes())
    ids=meta['complete']
    study={r['id']:r for r in table('studies.tsv')}
    tiers={r['id']:r for r in table('tiers.tsv')}
    c,t,d=meta['checks'],meta['totals'],meta['indexed']
    require(set(tiers)==set(ids) and sha('tiers.tsv')==c['tiers_sha256'],'review drift')
    for name,h in meta['tables'].items():require(sha(name)==h,name)
    split=c['tiers']
    by=Counter(i[0] for i in ids)
    m=c['manifest_only']
    exclusions=[]
    for state,note in [('empty','Zero-byte reports'),('partial','Retained summary without the requested payload'),('declined','Declined task'),('no-report','Directories without a primary report')]:
        exc=[s for s,r in study.items() if r['state']==state]
        if exc:exclusions.append(f"* {note} ({len(exc)}) — "+', '.join(exc)+'.')
    statuses=Counter(study[i]['state'] for i in ids)
    require(statuses=={'complete':len(ids)},'states')
    manifest_paths={r['path'] for r in table('sources.tsv') if r['kind']=='manifest'}
    missing=[i for i in ids if (i.startswith('M') or (i.startswith('D') and int(i[1:])>=76)) and study[i]['primary_file'].split('/')[0]+'/SHA256SUMS' not in manifest_paths]
    proviso=(' The following recent studies lacked a top-level seal when captured and remain provisional — '+', '.join(missing)+'.') if missing else ''
    labels=sum(int(r['tokens']) for r in table('obstructions.tsv') if r['id'] in ids)
    require(labels==t['OBSTRUCTION'],'tag totals')
    n1=sum(meta['all_studies'][i]['strict_N1'] for i in ('D39','D44','D49'))
    matches=sum(meta['all_studies'][i]['closed_N1'] for i in ('D39','D44','D49'))
    census=f"""### Census and verdict

**{len(ids)} substantive studies. Tier 1 · {split.get('1',0)}. Tier 2 · {split.get('2',0)}. Tier 3 · {split.get('3',0)}.** The disk supports {by['D']} Door studies, {by['U']} U reports, {by['M']} other meta studies and {by['C']} from the C wave. Inclusion requires a substantive report, independently of whether it passes its tests. “Complete” in [studies.tsv](studies.tsv) means a research report was present. It does not certify final publication status.{proviso}

| Measured object | Result at the pinned revision |
|---|---|
| Comparisons | **{t['strict_N1']:,} N1**, **{t['strict_N2']:,} N2** and **{t['strict_N2-candidate']:,} N2 candidates** across {c['upper_tag_rows']:,} strict metric rows. Another {t['gap_witnesses']} gap witnesses have categorical comparators. |
| Coding overlap | D39/D44/D49 have **{c['linear_distinct']:,}** disjoint (q,n,d) cuts including **{n1:,}** screened N1 rows and **{matches}** screened equalities. D51 reuses ten. D33/D42/D55 yield **{c['spherical_distinct']}** distinct (dimension, size) tick reductions. |
| Literal report tags | N0 {t['N0']:,} · N1 {t['N1']:,} · N2 {t['N2']:,} · OBSTRUCTION {t['OBSTRUCTION']:,} on {c['distinct_obstruction_lines']} lines. Of these, **{t['obstruction_blocks']}** blocks state or introduce a scoped claim. |
| Formal sources in the register | **{t['files']}** physical files · **{t['heads']:,}** explicit heads · **{t['thm']:,}** theorem heads. Fenced source adds **{t['embedded_theorem']}** [embedded theorem heads](embedded.tsv) outside that total. |
| Direct strict Lean 4.37.1 runs | **{t['lean_clean']}** original files clean with {c['lean_completed_clean_theorems']:,} theorem heads, **{t['lean_failed']}** nonzero exits including the D72 resource stop. The seven edited replays are separate. M08's core counts once. D29 has separate archived evidence. |
| Full workspace Lean census | {d['lean']:,} physical files · {c['lean_all_heads']:,} heads · {c['lean_all_theorems']:,} theorem heads. Collapsing byte-identical files leaves {c['lean_distinct_files']:,} files with {c['lean_unique_file_theorems']:,} theorem heads, including dependencies. |
| Negative tests | **{t['rejections']:,}** credited rejection events in {c['measured_suites']} studies. These are source-reported checks. The independent portfolio mutation suite is in [R4.txt](R4.txt). |
| Receipts and checksums | {c['exact_R4']} exact `R4.txt` names, {c['named_R4']} case-insensitive. Across {d['manifest']} `SHA256SUMS` files, **{m['OK']:,}** entries match, **{m['MISMATCH']}** disagree, **{m['MISSING']}** are absent. D29's separate eight `lean.sha256` lines match. |

**Exclusions.** D37 has no study directory in this wave. D58-alt is distinct from the delivered D58. Empty placeholders, launch briefs, process logs and copies in imported repositories receive no tier.

"""+'\n'.join(exclusions)+f"""

[Machine inventory](inventory.json) SHA-256 `{sha('inventory.json')}`. [Per-study scope](studies.tsv) includes every discovered study directory. The report and its evidence tables have independent hashes in [SHA256SUMS](SHA256SUMS)."""
    register=['| Study | Tier | Pillar | N1 | Theorems | Rejections | Decision and boundary |','|---|---:|:---:|---:|---:|---:|---|']
    def number(n):return f'{int(n):,}' if int(n) else '—'
    for i in sorted(ids,key=lambda i:('UDCM'.index(i[0]),ids.index(i))):
        r,s=tiers[i],study[i]
        register.append(f"| [{i}](../{s['primary_file']}#L{r['anchor']}) | {r['tier']} | {r['pillar']} | {number(s['strict_N1'])} | {number(s['thm'])} | {number(s['rejections'])} | {r['review']} |")
    text=target.read_text()
    for label,fragment in [('census',census),('register','\n'.join(register))]:
        start,end=f'<!-- {label} -->',f'<!-- end {label} -->'
        require(text.count(start)==text.count(end)==1,label)
        text=text.split(start)[0]+start+'\n'+fragment+'\n'+end+text.split(end)[1]
    braids=re.findall(r'(?m)^\| (\d+) · [^\n]*?\| \*\*([0-9/]+) · ([0-9/]+)\*\*',text)
    require([int(r[0]) for r in braids]==list(range(1,13)),'braids')
    for (idx,mult,risk),n in zip(braids,(4,3,3,3,3,3,3,2,3,2,2,3)):
        require(Fraction(mult)==Fraction(3*n,n+3) and Fraction(risk)==Fraction(3*(n-1),4*n),idx)
    scores=re.findall(r'(?m)^\| (\d+) \| [^\n]*?\| ([0-9/]+) × (\d+) / (\d+) = \*\*([0-9/]+)\*\*',text)
    require([int(r[0]) for r in scores]==list(range(1,9)),'investments')
    previous=None
    for idx,p,points,cap,score in scores:
        value=Fraction(p)*Fraction(int(points),int(cap))
        require(value==Fraction(score) and (previous is None or value<=previous),idx)
        previous=value
    for ref in re.findall(r'\]\(([^()]+)\)',text):
        path=ref.split('#')[0]
        if path and '://' not in path and path not in ('SHA256SUMS','R4.txt'):
            require((home/path).is_file(),path)
    return text

if __name__=='__main__':
    out=render()
    if sys.argv[1:]==['--check']:require(out==target.read_text(),'report stale')
    elif not sys.argv[1:]:target.write_text(out)
    else:raise SystemExit('use assemble_roadmap.py [--check]')

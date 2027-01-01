"""Assemble a receipt from the captured evidence. Run from the artifact root."""
import hashlib,json,re,sys
from pathlib import Path as P
base=P('t0_pr622')
pr=json.loads((base/'pr622.json').read_text())
head=json.loads((base/'head.json').read_text())
folder=base/'studies/pisot_clock_lefschetz_defect_and_metallic_rigidity'
ev=P('evidence')
def require(x):
    if not x:
        raise ValueError('missing or inconsistent evidence')
def digest(x):
    return hashlib.sha256(x.read_bytes()).hexdigest()
def block(x):
    return '\n```text\n'+x+('' if not x or x.endswith('\n') else '\n')+'```\n'
require(pr['headRefOid']==head['sha'] and len(pr['files'])==6 and not list(base.rglob('.git')))
lean=P('PisotClockLefschetzRigidity.lean').read_text()
require(lean.startswith('import Init\n') and not re.search(r'(?m)^import (?!Init$)|sorry|native_decide|^axiom |/home/|[–—]',lean))
a=(ev/'lean.out').read_text()
require(len(a.splitlines())==lean.count('#print axioms')==len(re.findall('(?m)^theorem ',lean))==58)
require(not re.search('warning|sorryAx|ofReduceBool',a))
require(all(set(ls.split(', ')) <= {'propext','Quot.sound','Classical.choice'} for ls in re.findall(r'\[(.*?)\]',a)))
report=f"""# Reproduction receipt for Foundation-0/math0 pull request 622

**PASS for the guarded Lean build and fresh replay, all isolated runs and the pinned checksums.** The mathematical scope and the negative answer to Section 9 Question 3 are detailed in the [audit](MATH0_622_TOMOGRAPHY_CONVERGENCE_WHYPEEL.md). The general classification uses explicit spectral and realization hypotheses. This receipt makes no claim of end-to-end formalization of the underlying real dynamics.

## Pinned input

[PR 622](https://github.com/Foundation-0/math0/pull/622) by {pr['author']['login']}, “{pr['title']}”. Branch `{head['headRefName']}`, head `{head['sha']}`. Six added files, +16234/−0. Zero conversation comments and zero review comments at harvest. Metadata including the complete body and comment list is in [pr622.json](t0_pr622/pr622.json). REST metadata and paginated reviews accompany it. No checkout or nested repository was created.

```sh
gh pr view 622 --repo Foundation-0/math0 --json headRefOid,body,comments,title,author,files
gh api -H 'Accept: application/vnd.github.raw+json' "repos/Foundation-0/math0/contents/$path?ref={head['sha']}"
```

The second command was run once per returned file path. The raw file SHA-256 values follow.
"""
report+=block(''.join(f"{digest(base/f['path'])}  {f['path']}\n" for f in pr['files']))
report+='\nUpstream `sha256sum -c SHA256SUMS.txt` from the study directory returned 0. Its own manifest covers the other five files.\n'
report+=block((ev/'upstream_checksums.txt').read_text())
report+="""
## Kernel runs

All runs used the artifact root with `export LEAN_PATH=.`. The compiler output is the complete axiom report, one line for every named theorem. The only dependencies printed are standard Lean foundations. A zero-byte stream is shown as an empty code block. Commands are recorded in [kernel.sh](evidence/kernel.sh).
"""
for stage in ('version','lean','checker'):
    cmd=next(l.split(' ',2)[2] for l in (ev/'kernel.sh').read_text().splitlines() if l.startswith('run_check '+stage+' '))
    rc=(ev/(stage+'.rc')).read_text().strip()
    require(rc=='0')
    report+='\n### '+stage+'\n'+block(cmd)+'\nRC='+rc+'\n'
    for ext,label in [('out','stdout'),('err','stderr')]:
        f=ev/(stage+'.'+ext)
        require((stage!='checker' and ext!='err') or f.stat().st_size==0)
        report+=f'\n{label} ({f.stat().st_size} bytes, SHA-256 `{digest(f)}`)\n'+block(f.read_text())
report+=f"""
## Isolated verification

Python {sys.version.split()[0]}. Each script ran from its own directory. [replay.py](evidence/replay.py) captures binary stdout and stderr separately and compares stdout byte for byte. The AST scan checks assertions, floating and complex literals, true division, float constructor names and absolute-path literals. All lists are empty. The raw streams are in `evidence/`. For each script the shared output appears once below. The supplementary table check uses integer enclosures. Its reference to the manuscript is line-specific.
"""
for name in ['verify_lefschetz_defect','independent_oracle','verify_pisot_lefschetz_audit','check_table']:
    info=(ev/(name+'.replay')).read_text()
    require(info.count('RC=0')==3 and info.count('identical=True')==3)
    f=ev/(name+'.base.out')
    for mode in ['base','opt','warn']:
        require((ev/(name+'.'+mode+'.out')).read_bytes()==f.read_bytes() and not (ev/(name+'.'+mode+'.err')).read_bytes())
    report+='\n### '+name+'.py\n'+block(info)+block(f.read_text())
report+="""
## Turn-zero interposition

```sh
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Foundation-0/math0#622 Lefschetz defect of greedy Pisot clocks and classification of exact clocks" --text "A one-sided piecewise affine shift has strict prefix barriers and a periodic endpoint. Count marked cyclic blocks by logarithmic derivative of a renewal series. Subtract the unsigned lattice fixed point determinant via alternating exterior power traces. Cancel the shared characteristic factor. Separate a positive pair product from all opposite signed higher products by contraction and finite shift annihilation of linear recurrences. Bound signed cancellation by the sum of nonnegative fibre excesses over a finite permutation. Saturating a quotient exposes the residual sequence. Compare divisibility grids, gcd, Smith invariants, coercivity and vanishing of a defect." --json > SOP19_MATH0_622.json
```

The preserved JSON is a retrieval record. Candidate matches require separate mathematical verification.

## Seal

From the artifact directory, run `sha256sum -c SHA256SUMS.txt`. The manifest covers the five requested files, pinned inputs, reproduction scripts and captured evidence. It excludes itself, the generated object file and the live workspace log. No external publication was performed.
"""
P('MATH0_622_RECEIPT.md').write_text(report)

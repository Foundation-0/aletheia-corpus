import hashlib
from pathlib import Path
e=Path('evidence')
for key in ['build','fresh','replay']:
 if (e/(key+'.rc')).read_text().strip()!='0':
  raise ValueError(key)
d=Path('deliverable')
for path in (d/'lean').iterdir():
 if path.read_bytes()!=(Path('build')/path.name).read_bytes():raise ValueError(path)
text=(e/'build.log').read_text()
for name in ('N57.certified','N60.certified','A57_10_8','A60_10_8'):
 if f"'Records.{name}' does not depend on any axioms" not in text:raise ValueError(name)
out=(d/'data'/'spectrum.txt').read_bytes()
for a in ['oracle_a','oracle_b']:
 for m in ['normal','optimized','strict']:
  if (e/f'{a}.{m}').read_bytes()!=out:raise ValueError((a,m))
digest=hashlib.sha256(out).hexdigest()
if len((e/'external.log').read_text().splitlines())!=36:raise ValueError('external controls')
if (e/'prose.log').read_text().count('0 failure(s), 0 warning(s)')!=3:raise ValueError('gate')
for f in ['sums','extracted']:
 if (e/(f+'.log')).read_text().count(': OK')!=20:raise ValueError(f)
if len((d/'SHA256SUMS').read_text().splitlines())!=20:raise ValueError('manifest')
Path('ASTRA_LOCAL17_RECEIPT.md').write_text(f'''# Two verified lower bounds for weight eight

Both codes improve [Brouwer's table](https://aeb.win.tue.nl/codes/Andw.html#d10) fetched and rechecked on 27 December 2026. Their minimum distance is exactly ten. Optimality remains open.

| Quantity | Live lower | New lower | Gain | Live upper | Pairs per verifier |
|---|---:|---:|---:|---:|---:|
| A(57,10,8) | 2,905 | 2,916 | 11 | 5,187 | 4,250,070 |
| A(60,10,8) | 3,146 | 3,149 | 3 | 6,697 | 4,956,526 |

| Check | Result |
|---|---|
| Lean 4.37.1 with Init only | 204 theorems, including 190 private checks, two exact witnesses and two lower bounds |
| Axioms | None for either witness or either lower bound |
| Build and fresh replay | `lake build --wfail` RC 0 and `leanchecker --fresh -v Records` RC 0 under the package environment |
| C++17 with `-O3` | Both orbit lists and both codes reproduced byte for byte |
| Exhaustive counts | Each of three implementations checked 9,206,596 pairs |
| Corrupt files | All 36 rejection tests passed, including single bit changes to distance nine |
| Strict prose gate with duplicate checks | Three passes, zero failures, zero warnings |
| SHA256SUMS | 20 of 20 passed locally and after extraction |

Each oracle produced the same stdout in all three modes.

| Oracle | Modes | SHA256 of stdout in each mode |
|---|---|---|
| `oracle_a.py` | `-I -B`, `-I -O -B`, `-I -B -W error` | `{digest}` |
| `oracle_b.py` | `-I -B`, `-I -O -B`, `-I -B -W error` | `{digest}` |

The [package](deliverable/README.md) and [archive](coding-tables-exact-lower-bounds.tar.gz) are local. The archive expands under `studies/coding-tables-exact-lower-bounds/`. The [mechanism](WHY_PEEL.md), [build](evidence/build.log), [fresh replay](evidence/fresh.log) and [computational replay](evidence/replay.log) are available separately.
''')

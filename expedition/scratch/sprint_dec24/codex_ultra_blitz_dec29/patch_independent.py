import sys

P = "[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_kg3_werner_ship/studies/grothendieck-kg3-werner-threshold/independent_kg3_recheck.py"
src = open(P).read()

def rep(old, new, count=1):
    global src
    n = src.count(old)
    if n != count:
        print("FAIL count=%d (expected %d): %r" % (n, count, old[:90]))
        sys.exit(1)
    src = src.replace(old, new)
    print("ok:", old[:60].replace("\n", "\\n"))

rep('''#!/usr/bin/env python3
"""Independent fixed-point proof for one specified input. Python stdlib only.

No reference results or verifier code are read. Stages can be run separately
for development. Use 'all' (default) to rebuild all intermediates from scratch.
"""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import sys
import json
import gzip
import hashlib
from pathlib import Path
from fractions import Fraction as Rat
from math import isqrt, comb, factorial
from functools import lru_cache
import multiprocessing as mp

FILE = Path.home()/'.cache/aletheia-snaps/kg3_werner_blinded_r1/kg3_certificate.json.gz'
N = 3401''',
'''#!/usr/bin/env python3
"""Independent fixed-point proof for the two-qubit Werner visibility certificate.

Python standard library only.  No reference results or verifier code are
read; every intermediate is recomputed from the gzipped certificate.

Usage:
    python3 -I -B independent_kg3_recheck.py [all|finish|geometry|bounds]
                                            [--cert PATH] [--work-dir DIR]

With no mode word (or 'all') the full proof is rebuilt from scratch.  All
intermediate files (node grid, accumulation partitions, counts, coefficient
table) are written inside a temporary directory that is removed on exit, so
the working tree stays clean; --work-dir DIR keeps them in DIR instead
(required for the 'finish' mode, which reuses a previous directory).
--cert PATH selects the certificate .json.gz (default: the file next to
this script).
"""
import os
os.environ["CUDA_VISIBLE_DEVICES"] = ""
import sys
import json
import gzip
import hashlib
import struct
import tempfile
from pathlib import Path
from fractions import Fraction as Rat
from math import isqrt, comb, factorial
from functools import lru_cache
import multiprocessing as mp

HERE = Path(__file__).resolve().parent
CERT = HERE / "kg3_certificate.json.gz"
WORK = None
MODE = "all"
N = 3401''')

rep("""def load_input():
    stream = FILE.read_bytes()""",
"""def load_input():
    stream = CERT.read_bytes()""")

rep("""    print('analytic alias upper',decimal(alias))
    Path('spots.json').write_text(json.dumps(samples))
    packed=json.dumps([alias.as_integer_ratio(),rows],separators=(',',':')).encode()
    print('90-bit grid sha256',hashlib.sha256(packed).hexdigest())
    if sys.argv[1:]==['finish']:
        check(packed==Path('grid.json').read_bytes(),'node stage mismatch')
    else:
        Path('grid.json').write_bytes(packed)
    return alias,rows""",
"""    print('analytic alias upper',decimal(alias))
    (WORK / 'spots.json').write_text(json.dumps(samples))
    packed=json.dumps([alias.as_integer_ratio(),rows],separators=(',',':')).encode()
    print('90-bit grid sha256',hashlib.sha256(packed).hexdigest())
    if MODE=='finish':
        check(packed==(WORK / 'grid.json').read_bytes(),'node stage mismatch')
    else:
        (WORK / 'grid.json').write_bytes(packed)
    return alias,rows""")

rep("""    check(mass_mid+mass_lo+mass_hi<16*D,'group mass')
    path=Path('partition%d.bin'%group)""",
"""    check(mass_mid+mass_lo+mass_hi<16*D,'group mass')
    path=WORK / ('partition%d.bin'%group)""")

rep("""def accumulate(cert,grid):
    global GRID, WEIGHTS, PROGRESS
    check(sys.byteorder=='little','native word order')
    GRID=grid
    WEIGHTS=[p[0] for p in cert['pairs']]
    with open('partitions.log','w') as PROGRESS:
        with mp.get_context('fork').Pool(PARTS) as pool:
            stats=pool.map(tally,range(PARTS))
    Path('counts.json').write_text(json.dumps(stats))
    return stats""",
"""def accumulate(cert,grid):
    global GRID, WEIGHTS, PROGRESS
    GRID=grid
    WEIGHTS=[p[0] for p in cert['pairs']]
    with open(WORK / 'partitions.log','w') as PROGRESS:
        with mp.get_context('fork').Pool(PARTS) as pool:
            stats=pool.map(tally,range(PARTS))
    (WORK / 'counts.json').write_text(json.dumps(stats))
    return stats""")

rep("""    for index,(_,a,b,d,digest) in enumerate(stats):
        buf=Path('partition%d.bin'%index).read_bytes()""",
"""    for index,(_,a,b,d,digest) in enumerate(stats):
        buf=(WORK / ('partition%d.bin'%index)).read_bytes()""")

rep("""    Path('independent_coefficients.tsv').write_text(''.join(""",
"""    (WORK / 'independent_coefficients.tsv').write_text(''.join(""")

rep("""def main():
    flags=sys.argv[1:]
    check(flags in ([],['all'],['finish'],['geometry'],['bounds']),'unknown mode')
    c=load_input()
    prelim(c)
    bounds=validate_cells(c)
    if flags==['bounds']:
        return
    alias,grid=store_grid(c)
    if flags==['geometry']:
        return
    if flags==['finish']:
        stats=json.loads(Path('counts.json').read_text())
    else:
        stats=accumulate(c,grid)
    for j,data in enumerate(stats):
        print('partition',j,*data)
    values=all_coefficients(c,stats)
    finalize(c,stats,alias,bounds,values)

if __name__=='__main__':
    main()""",
"""def run():
    c=load_input()
    prelim(c)
    bounds=validate_cells(c)
    if MODE=='bounds':
        return
    alias,grid=store_grid(c)
    if MODE=='geometry':
        return
    if MODE=='finish':
        stats=json.loads((WORK / 'counts.json').read_text())
    else:
        stats=accumulate(c,grid)
    for j,data in enumerate(stats):
        print('partition',j,*data)
    values=all_coefficients(c,stats)
    finalize(c,stats,alias,bounds,values)


def main():
    global CERT, WORK, MODE
    args=sys.argv[1:]
    flags=[]
    work_dir=None
    i=0
    while i<len(args):
        a=args[i]
        if a=='--cert':
            i+=1
            check(i<len(args),'--cert needs a path')
            CERT=Path(args[i])
        elif a=='--work-dir':
            i+=1
            check(i<len(args),'--work-dir needs a path')
            work_dir=Path(args[i])
        else:
            flags.append(a)
        i+=1
    check(flags in ([],['all'],['finish'],['geometry'],['bounds']),'unknown mode')
    MODE=flags[0] if flags else 'all'
    if MODE=='finish':
        check(work_dir is not None,'finish mode needs --work-dir')
    # Portability: the packed word arithmetic assumes a little-endian host
    # with fixed native type sizes; fail cleanly otherwise.
    check(sys.byteorder=='little','native word order')
    for code,size in (('q',8),('Q',8),('I',4),('H',2)):
        check(struct.calcsize(code)==size,'native type size of '+code)
    if work_dir is None:
        with tempfile.TemporaryDirectory(prefix='kg3_recheck_') as td:
            WORK=Path(td)
            run()
    else:
        WORK=work_dir
        WORK.mkdir(parents=True,exist_ok=True)
        run()


if __name__=='__main__':
    main()""")

open(P, "w").write(src)
print("ALL EDITS APPLIED")

import sys

P = "[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_kg3_werner_ship/studies/grothendieck-kg3-werner-threshold/audit_kg3_mutations.py"
src = open(P).read()

def rep(old, new, count=1):
    global src
    n = src.count(old)
    if n != count:
        print("FAIL count=%d (expected %d): %r" % (n, count, old[:80]))
        sys.exit(1)
    src = src.replace(old, new)
    print("ok:", old[:60].replace("\n", "\\n"))

rep('''"""Negative controls for verify_kg3_werner.py (standard library only).

A mutant is KILLED when the verifier's own functions raise ValueError.
Curve and weight mutants change the binned functional.  Their effect is
evaluated on the degrees n <= 21 only: the old pair contribution is replaced
by the new one, both computed from the verifier's nodes with every 8th node,
and the verifier's conclude() decides on the patched functional.
The baseline functional is read from kg3_analysis.json.gz (bound to the
certificate hash) or recomputed when that file is absent.
"""''',
'''"""Negative controls for verify_kg3_werner.py (standard library only).

A mutant is KILLED when the verifier's own functions raise ValueError.
Scope, stated honestly (see REPORT.md, Checks):

* The baseline functional is recomputed end-to-end by a full run of the
  verifier's own analyse() on every execution; no cached intermediate is
  read or written, so there is no cache whose provenance could be stale.
* Structure, root, degree, radii, cell, claim, enclosure, constant and
  purity mutants are decided by the verifier's own functions on the full
  certificate data (end-to-end decisions).
* Curve-validity mutants rerun curve_nodes() on the mutated curve and
  conclude() on the patched aliasing term (end-to-end decision).
* Curve-coefficient mutants are SUBSAMPLED controls, not end-to-end
  reruns: their effect is evaluated on the degrees n <= 21 only, with
  every 8th node, replacing the old pair contribution by the new one in
  the baseline functional, and the verifier's conclude() decides on the
  patched functional.  They test sensitivity of the low degrees, not
  full recomputation parity.
* The dynamic division check instruments every '/' site of the verifier
  source; path joins use Path.joinpath() in both files, so every
  remaining '/' site is a numerical division and must return a Fraction.
"""''')

rep('''HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import verify_kg3_werner as V

SRC = HERE / "verify_kg3_werner.py"
CACHE = HERE / "kg3_analysis.json.gz"
LOW = 21


def baseline():
    cert, sha = V.load(HERE / "kg3_certificate.json.gz")
    V.structure(cert)
    if not CACHE.exists():
        d = V.analyse(cert)
        f = lambda x: [x.numerator, x.denominator]
        o = dict(sha=sha, lam=d[0], alias=f(d[1]), mass=f(d[2]), m1=d[3], m2=d[4], cnt=d[5], worst=[f(x) for x in d[6]], rnd=f(d[7]))
        CACHE.write_bytes(gzip.compress(json.dumps(o, sort_keys=True).encode(), 9, mtime=0))
    o = json.loads(gzip.decompress(CACHE.read_bytes()))
    if o["sha"] != sha:
        raise ValueError("stale analysis file")
    return cert, [o["lam"], Q(*o["alias"]), Q(*o["mass"]), o["m1"], o["m2"], o["cnt"], [Q(*x) for x in o["worst"]], Q(*o["rnd"])]''',
'''HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import verify_kg3_werner as V

SRC = HERE.joinpath("verify_kg3_werner.py")
LOW = 21


def baseline():
    """Full end-to-end recomputation; no cache is read or written."""
    cert, _, _ = V.load(HERE.joinpath("kg3_certificate.json.gz"))
    V.structure(cert)
    return cert, V.analyse(cert)''')

rep('''import ast
import copy
import gzip
import json
import sys''',
'''import ast
import copy
import json
import sys''')

rep('    print("baseline accepted, v_c lower bound", V.dec(v0, 15))',
    '    print("baseline accepted, v_c lower bound", V.dec_down(v0, 15))')

rep('''        cert_mut("claim", "claim %s" % V.dec(x, 15), lambda c, x=x: c.update(v_cert=[x.numerator, x.denominator]), concl)''',
    '''        cert_mut("claim", "claim %s" % V.dec_down(x, 15), lambda c, x=x: c.update(v_cert=[x.numerator, x.denominator]), concl)''')

open(P, "w").write(src)
print("ALL EDITS APPLIED")

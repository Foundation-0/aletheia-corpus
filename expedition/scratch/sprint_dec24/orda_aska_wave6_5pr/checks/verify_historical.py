"""Reproduce the original interval and malformed-definition failures from pinned commits."""
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys
from types import ModuleType

ROOT = Path(__file__).resolve().parents[1]


def need(value, label):
    if not value:
        raise RuntimeError(label)


def old(name, checkout, pin, path):
    source = subprocess.check_output(["git", "-C", str(ROOT / checkout), "show", f"{pin}:{path}"])
    mod = ModuleType(name)
    sys.modules[name] = mod
    exec(compile(source, path, "exec"), mod.__dict__)
    return mod


specs = (
    ("zerorc", "wt_weft-loom_55", "29ec1af5", "studies/zerorc-abstract-interp-verifier/verifier.py"),
    ("weft", "wt_weft-loom_56", "2a85ff34", "studies/directed-replay-and-quant-cert/verify_quant_trigger_and_denoising.py"),
    ("silicon", "wt_silic0n_11", "aecbe3f0", "studies/eim1-bare-silicon-calculus/verify_silicon_calculus.py"),
)
for name, checkout, pin, path in specs:
    m = old(name, checkout, pin, path)
    p = m.qi_point(1)
    missing = (m.IRNode("x", "add", ("ghost","ghost")),)
    duplicate = (m.IRNode("x", "input", const=p), m.IRNode("x", "input", const=p))

    def check(nodes):
        if name == "silicon":
            return m.mode_check(m.SiliconCert(name, nodes, {"x": p}, ()))[0]
        return m.mode_check(m.ProofCertificate(name, nodes, {"x": p})).ok

    try:
        check(missing)
    except KeyError:
        pass
    else:
        raise RuntimeError(f"{name} did not raise on missing input")
    need(check(duplicate), f"{name} did not accept duplicate")
    if name == "zerorc":
        for raw, edges in (([(10,20),(0,5)], [(0,1,2)]), ([(0,10),(0,10)], [(0,1,-1),(1,0,-1)])):
            try:
                m.bounded_relax([m.QInterval(Q(a),Q(b)) for a,b in raw], edges, max_passes=20)
            except ValueError as err:
                need("Inverted QInterval" in str(err), str(err))
            else:
                raise RuntimeError("missing interval crash")
        need(m.ieee_round_exact(Q(65536), m.FP16, m.RoundMode.RD) is None, "historical overflow")
print("ORIGINAL_CERT_FAILURES=6/6 OLD_INTERVAL_CRASH=2/2 OLD_RD_OVERFLOW=REPRODUCED")

"""Local negative tests for the released certificate format and statement.
Run from OUT. With --patched, read a patched tree at OUT/patched.
A successful run means that the recorded outcomes were reproduced.
"""
import hashlib
import json
from fractions import Fraction
from math import comb
from pathlib import Path
import subprocess
import sys

OUT = Path(__file__).resolve().parent
SNAP = Path("[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/conjectures_hagihara_blinded_r1")
BASE = (SNAP.joinpath("cert/hagihara_certificate.json")).read_bytes()


def require(truth, message):
    if not truth:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(data):
    return (json.dumps(data, sort_keys=True, separators=(",", ":"))+"\n").encode("ascii")


def suite():
    tests = []
    source = json.loads(BASE)

    def add(label, data, kind="invalid"):
        require(data != BASE or kind == "cli", label)
        tests.append((label, kind, data))

    def replace(label, path, value, kind="invalid"):
        tree = json.loads(BASE)
        parent = tree
        for step in path[:-1]:
            parent = parent[step]
        parent[path[-1]] = value
        add(label, encode(tree), kind)

    def raw(label, old, new):
        require(old in BASE, label)
        add(label, BASE.replace(old, new, 1))

    # Bytes and decoded keys are checked independently.
    add("utf8-signature", b"\xef\xbb\xbf"+BASE)
    add("utf16le", BASE.decode("ascii").encode("utf-16le"))
    add("embedded-nul", BASE[:-1]+b"\0\n")
    add("crlf-terminator", BASE[:-1]+b"\r\n")
    add("double-linefeed", BASE+b"\n")
    add("second-document", BASE+b"{}\n")
    raw("escaped-key-collision", b'"terms":', b'"te\\u0072ms":[],"terms":')
    raw("witness-key-collision", b'"f_value":', b'"f_value":"0/1","f_value":')
    raw("nested-vars-collision", b'"vars":', b'"vars":["x"],"vars":')
    raw("escaped-schema-letter", b'pringsheim', b'pringshe\\u0069m')
    raw("escaped-slash", b'-5477/8', b'-5477\\/8')
    raw("minus-zero-exponent", b'[[0,', b'[[-0,')
    raw("decimal-exponent", b'[[0,', b'[[0.000,')
    raw("overflow-spelling", b'[[0,', b'[[1e9999,')
    raw("underflow-spelling", b'[[0,', b'[[-1E-9999,')
    raw("negative-infinity", b'[[0,', b'[[-Infinity,')
    raw("negative-zero-decimal", b'[[0,', b'[[-0.0,')
    raw("witness-exp-notation", b'"n_first_negative":8', b'"n_first_negative":8E+00')
    add("excess-nesting", b"["*1100+b"0"+b"]"*1100+b"\n", "invalid")
    # Probe equality with zero and one, Unicode, and anchored numeric forms.
    for code, value in [
            ("bool-zero", False), ("bool-one", True), ("null", None), ("array", [0]),
            ("string", "0"), ("object", {}), ("65", 65), ("nested-int", [[0]])]:
        replace("exponent-"+code, ["phi", "terms", 0, 0, 0], value)
    for code, value in [
            ("LF", "1\n"), ("CR", "1\r"), ("CRLF", "1\r\n"), ("tab", "1\t"),
            ("NUL", "1\0"), ("math-digit", "\U0001d7d9"), ("arabic-digit", "\u0661"),
            ("surrogate", "\ud800"), ("separator", "1\u2028"), ("explicit-plus", "+1"),
            ("underscore", "1_0"), ("minus-zero", "-0"), ("true", True)]:
        replace("coefficient-"+code, ["phi", "terms", 0, 1], value)
    for code, value in [
            ("LF", "-1/2\n"), ("CRLF", "-1/2\r\n"), ("tab", "-1/2\t"),
            ("NUL", "-1/2\0"), ("arabic", "-1/\u0662"), ("minus", "\u22121/2"),
            ("surrogate", "-1/2\udfff"), ("space", " -1/2"), ("zero", "-0/1"),
            ("negative-den", "1/-2"), ("plus-den", "-1/+2"), ("zero-pad-den", "-1/02"),
            ("zero-pad-num", "-01/2"), ("false", False), ("pair", [-1, 2])]:
        replace("rational-"+code, ["alpha_bracket", 0], value)
    replace("real-lo-LF", ["alpha_bracket", 0], source["alpha_bracket"][0]+"\n")
    replace("real-hi-CR", ["alpha_bracket", 1], source["alpha_bracket"][1]+"\r")
    replace("real-t-LF", ["witnesses", 0, "t"], "-1/2\n")
    replace("schema-lone-surrogate", ["schema"], "\ud800")
    replace("lone-surrogate-variable", ["g", "vars", 0], "\udfff")
    replace("index-bool", ["witnesses", 0, "n_first_negative"], True)
    replace("zero-as-bool", ["recurrence", 2, "terms", 0, 0, 0], False)
    replace("dimension-short", ["Pw", "terms", 0, 0], [1, 0])
    replace("dimension-long", ["chi", "terms", 0, 0], [0, 0, 0])
    replace("extra-term-slot", ["L", "terms", 0], [[0, 0], "1", 0])
    replace("vars-transpose", ["resultant_cofactor", "vars"], ["t", "y"])
    replace("repeat-monomial", ["g", "terms", 1], source["g"]["terms"][0])
    replace("adjacent-cancellation", ["phi", "terms", 1], [[0, 0], "-1"])
    replace("unbound-poly-metadata", ["M", "comment"], "same coefficients")
    replace("empty-polynomial", ["telescoper_Q", 1, "terms"], [])
    replace("excess-Q", ["telescoper_Q"], source["telescoper_Q"]*3)
    replace("Q-reversal", ["telescoper_Q"], source["telescoper_Q"][::-1])
    replace("recurrence-reversal", ["recurrence"], source["recurrence"][::-1])
    replace("interchange-root-polynomials", ["p"], source["chi"])
    replace("degenerate-interval", ["alpha_bracket"], [])
    replace("wide-true-interval", ["alpha_bracket"], ["-151/1000", "-3/20"])
    replace("quote-for-root", ["alpha_bracket", 1], source["hagihara_alpha_decimal_6"])
    replace("beta-lone-surrogate", ["beta_issue"], "\udabc")
    replace("false-endpoint-value", ["witnesses", 0, "f_value"], "-10954/1")
    replace("head-index-true-value-positive", ["witnesses", 0],
            dict(t="-1/2", n_first_negative=7, f_value="275/8"))
    v = sum(Fraction(-1, 2)**j*comb(9, j)*comb(18-j, 9+j) for j in range(5))
    replace("later-negative-no-duplicate", ["witnesses", 0],
            dict(t="-1/2", n_first_negative=9, f_value=str(v)))
    # Valid weaker statements, distinguished from erroneous mathematics.
    replace("sanity-only-to-12", ["sanity_N"], 12, "coverage")
    replace("sanity-only-to-35", ["sanity_N"], 35, "coverage")
    replace("omit-all-gap-witnesses", ["witnesses"], source["witnesses"][:1], "coverage")
    replace("omit-longest", ["witnesses"], source["witnesses"][:-1], "coverage")
    lo, hi = map(Fraction, source["alpha_bracket"])
    replace("true-but-coarser", ["alpha_bracket"], [str(2*lo-hi), str(hi)], "coverage")
    add("unused-second-path", BASE, "cli")
    add("missing-input-path", b"", "io")
    require(len({(sha(data), kind) for _, kind, data in tests}) == len(tests), "duplicate test")
    return tests


def main():
    require(sys.argv[1:] in ([], ["--patched"]), "arguments")
    patched = len(sys.argv) == 2
    tree = OUT.joinpath("patched") if patched else SNAP
    target = tree.joinpath("verify_conjectures_exact.py")
    require(sha(BASE) == "0755c3ea84824c8670425394169c1e904a5623430913913c12a32a5ac8c4ad64",
            "baseline certificate")
    tests = [("control", "baseline", BASE)] + suite()
    scratch = OUT.joinpath("tmp_attacks")
    scratch.mkdir()
    rows = []
    try:
        for label, kind, payload in tests:
            file = scratch.joinpath("trial.json")
            file.write_bytes(payload)
            if kind == "io":
                file.unlink()
            args = [sys.executable, "-I", "-B", "-W", "error"]
            if sys.flags.optimize:
                args.append("-O")
            args.extend([str(target), str(file)])
            if kind == "cli":
                args.append(str(scratch.joinpath("second.json")))
            result = subprocess.run(args, capture_output=True, check=False, cwd=OUT)
            lines = result.stdout.decode("utf-8").splitlines()
            require(not result.stderr and lines, label+" stderr or missing output")
            final = lines[-1]
            keys = {0: "ACCEPT", 1: "REJECT", 3: "CRASH"}
            outcome = keys[result.returncode]
            require(final.startswith(outcome+":"), label+" status")
            if kind == "baseline":
                require(outcome == "ACCEPT" and len(lines) == 15, "baseline")
                continue
            predicted = "REJECT"
            if not patched and kind in ("coverage", "cli"):
                predicted = "ACCEPT"
            if not patched and kind == "io":
                predicted = "CRASH"
            require(outcome == predicted, label+" unexpected "+final)
            if label == "later-negative-no-duplicate":
                require("term 8 not positive" in final, "first-negative guard not reached")
            rows.append(dict(label=label, category=kind, status=outcome, rc=result.returncode,
                             message=final[:150], input_sha256=sha(payload)))
    finally:
        (scratch.joinpath("trial.json")).unlink(missing_ok=True)
        scratch.rmdir()
    totals = {s: sum(row["status"] == s for row in rows) for s in ("ACCEPT", "CRASH", "REJECT")}
    require(len(rows) >= 40, "coverage")
    print(json.dumps(dict(total=len(rows), outcomes=totals, baseline="ACCEPT", patched=patched,
                          target_sha256=sha(target.read_bytes()), probes=rows), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()

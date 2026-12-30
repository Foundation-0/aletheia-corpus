#!/usr/bin/env python3
"""Adversarial probes against both candidate verifiers (and the blinded recheck).

The candidate scripts are loaded from a disposable copy of the snapshot inside
this working directory (never from, and never writing into, the snapshot).

Usage:
    python3 -B blinded_adversarial_probes.py [SNAPSHOT] [RELEASE_COPY_DIR] [RESULTS_JSON]

RELEASE_COPY_DIR defaults to work/probe_copy (rebuilt from SNAPSHOT); pass a
patched copy to re-run every probe against hardened checkers.

Outcome classes per checker: accepted / rejected (ValueError family, clean) /
crash (any other exception).  An ESCAPE is an input that must be rejected but
is accepted.  A FALSE_REJECT is a valid control that is rejected.
"""

import ast
import copy
import hashlib
import importlib.util
import json
import os
import shutil
import stat
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
SNAP = sys.argv[1] if len(sys.argv) > 1 else "[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/classical_terwilliger_blinded_r1"
COPY = sys.argv[2] if len(sys.argv) > 2 else os.path.join(HERE, "work", "probe_copy")
OUT = sys.argv[3] if len(sys.argv) > 3 else os.path.join(HERE, "blinded_adversarial_probes_results.json")
FRESH_COPY = len(sys.argv) <= 2
SCRATCH = os.path.join(HERE, "work", "probe_scratch")
ENV = dict(os.environ, CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1", LC_ALL="C",
           TMPDIR=os.path.join(HERE, "work", "tmp"))


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def fresh_release(dst):
    if os.path.exists(dst):
        for root, dirs, files in os.walk(dst):
            os.chmod(root, 0o755)
        shutil.rmtree(dst)
    shutil.copytree(SNAP, dst, symlinks=True)
    for root, dirs, files in os.walk(dst):
        os.chmod(root, 0o755)
        for f in files:
            os.chmod(os.path.join(root, f), 0o644)


if FRESH_COPY:
    fresh_release(COPY)
os.makedirs(SCRATCH, exist_ok=True)
os.makedirs(ENV["TMPDIR"], exist_ok=True)
ONE = load_module("cand_primary", os.path.join(COPY, "verify_classical_terwilliger.py"))
TWO = load_module("cand_second", os.path.join(COPY, "independent_recheck.py"))
R = load_module("blinded", os.path.join(HERE, "blinded_recheck_classical_terwilliger.py"))

def read_bytes(path):
    with open(path, "rb") as fh:
        return fh.read()


def write_bytes(path, data):
    with open(path, "wb") as fh:
        fh.write(data)


MANIFEST = json.loads(read_bytes(os.path.join(COPY, "manifest.json")))
INDEX = {r["statement"]["id"]: r for r in MANIFEST}


def raw_cert(cid):
    with open(os.path.join(COPY, "certificates", cid + ".json"), "rb") as fh:
        return fh.read()


def dump(obj):
    return json.dumps(obj, separators=(",", ":"), sort_keys=True).encode("ascii")


def outcome(fn):
    try:
        fn()
    except ValueError as exc:  # json.JSONDecodeError and UnicodeDecodeError included
        return "rejected", str(exc)[:120]
    except R.Reject as exc:
        return "rejected", str(exc)[:120]
    except Exception as exc:  # noqa: BLE001 - classify every other failure as a crash
        return "crash", type(exc).__name__ + ": " + str(exc)[:100]
    return "accepted", ""


RESULTS = []


def probe(category, name, data, meta, should_reject=True, parser_only=False):
    """Run all three checkers on bytes `data` bound to statement `meta`."""
    rec = dict(category=category, name=name, should_reject=should_reject)
    if parser_only:
        calls = dict(primary=lambda: ONE.parse(data), second=lambda: TWO.decode(data),
                     blinded=lambda: R.strict_json(data))
    else:
        calls = dict(primary=lambda: ONE.audit(ONE.parse(data), meta),
                     second=lambda: TWO.verify(TWO.decode(data), meta),
                     blinded=lambda: R.check_certificate(R.strict_json(data), meta))
    for tag, fn in calls.items():
        res, why = outcome(fn)
        rec[tag] = res
        rec[tag + "_reason"] = why
    rec["escape"] = [t for t in ("primary", "second", "blinded") if should_reject and rec[t] == "accepted"]
    rec["false_reject"] = [t for t in ("primary", "second", "blinded") if not should_reject and rec[t] != "accepted"]
    RESULTS.append(rec)


# ---------------------------------------------------------------------------
# Consistent forgery helper: recompute slacks + bound exactly (no PSD check)
# ---------------------------------------------------------------------------


def evaluate_without_psd(doc):
    st = doc["statement"]
    sp = R.space_for(tuple(st["params"]))
    f = {}

    def add(L, c):
        f[L] = f.get(L, 0) + c

    for row, mu in zip(sp.lp_rows(), doc["linear"]):
        for L, c in row.items():
            add(L, mu * c)
    for name, mu in doc["cuts"].items():
        for L, c in sp.cut_row(name, st["level"], st["upper"], set(), vacuous_ok=True).items():
            add(L, mu * c)
    for key, (rows, forms) in sp.blocks().items():
        Y = doc["matrices"][key]
        for u in range(len(rows)):
            for v in range(len(rows)):
                for L, c in forms[u][v].items():
                    add(L, Y[u][v] * c)
    den = doc["den"]
    slacks = {}
    for L in sp.free:
        if L in sp.pair_index:
            sl = Fraction(-f.get(L, 0), den * sp.v[sp.pair_index[L]]) - 1
        else:
            sl = Fraction(-f.get(L, 0), den)
        slacks[R.lab_str(L)] = str(sl)
    bound = 1 + Fraction(f.get(sp.zero, 0), den)
    return slacks, bound


def forge(doc, keep_upper=False):
    """Make every non-PSD field consistent with the (tampered) payload and return
    (bytes, statement) as an attacker who re-pins the manifest would."""
    slacks, bound = evaluate_without_psd(doc)
    doc["slacks"] = slacks
    st = doc["statement"]
    if bound >= 1:
        st["bound"] = str(bound)
        if not keep_upper:
            st["upper"] = bound.numerator // bound.denominator
    return dump(doc), copy.deepcopy(st)


def base_doc(cid):
    return json.loads(raw_cert(cid))


# ---------------------------------------------------------------------------
# 1. Parser / literal probes
# ---------------------------------------------------------------------------

LITERALS = [
    (b"-0", True), (b"-0 ", True), (b"1e0", True), (b"1.0", True), (b"1E-9", True), (b"-1.5e3", True),
    (b"NaN", True), (b"Infinity", True), (b"-Infinity", True), (b"true", True), (b"false", True),
    (b"null", True), (b"9" * 1001, True), (b"9" * 4301, True), (b'"\\udfff"', True), (b'"\\ud800"', True),
    (b'"\\ud83d\\ude00"', True), (b'"\\n"', True), (b'"\\u0000"', True), (b'"\\u007f"', True),
    (b'"\\u00e9"', True), ('"\u00e9"'.encode("utf-8"), True), (b'"\\uff15"', True), (b'{"n":0,"n":0}', True),
    (b'{"d":1,"\\u0064":2}', True), (b'{"\\ud800":4}', True), (b"[1]]", True), (b"\xef\xbb\xbf[1]", True),
    (b"0", False), (b"-7", False), (b'"5/3"', False), (b'"plain ascii ~"', False),
]


def parser_probes():
    for token, bad in LITERALS:
        blob = b'{"check":[' + token + b"]}"
        if token.startswith(b"\xef"):
            blob = token
        probe("parser", "literal " + repr(token[:24]), blob, None, should_reject=bad, parser_only=True)
    deep = b"[" * 100000 + b"]" * 100000
    probe("parser", "nesting depth 100000", deep, None, parser_only=True)
    deep3 = b"[" * 3000 + b"]" * 3000
    probe("parser", "nesting depth 3000 (arrays)", deep3, None, should_reject=False, parser_only=True)
    deep2 = b'{"a":' * 600 + b"1" + b"}" * 600
    probe("parser", "nesting depth 600 (objects)", deep2, None, should_reject=False, parser_only=True)


# ---------------------------------------------------------------------------
# 2. Statement / manifest binding probes
# ---------------------------------------------------------------------------


def set_path(doc, path, value):
    for k in path[:-1]:
        doc = doc[k]
    doc[path[-1]] = value


def binding_probes():
    for cid in ["H2-7-3", "H2-11-4-cut", "H2-17-6-odd", "J-11-4-4-cut", "H4-7-4-cut"]:
        good = base_doc(cid)
        meta = INDEX[cid]["statement"]
        probe("control", cid + " unmodified", dump(good), meta, should_reject=False)
        # regex / anchor probes on string fields
        for field, val in [("id", cid + "\n"), ("id", " " + cid), ("bound", meta["bound"] + "\n"),
                           ("bound", "-0"), ("bound", "+" + meta["bound"]), ("lp", meta["lp"] + " "),
                           ("tag", "N0\n"), ("tag", "N1"), ("level", "base\n")]:
            d = copy.deepcopy(good)
            d["statement"][field] = val
            probe("anchor", "%s statement.%s=%r (doc+manifest)" % (cid, field, val), dump(d), d["statement"])
        for i, val in [(0, "-0\n"), (0, "1/1"), (0, "07"), (0, "1\n"), (0, " 1")]:
            d = copy.deepcopy(good)
            d["lp_dual"][i] = val
            probe("anchor", "%s lp_dual[0]=%r" % (cid, val), dump(d), meta)
        # booleans / floats / strings as integers inside the payload
        for path, val in [(("den",), True), (("linear", 0), True), (("linear", 0), False),
                          (("statement", "upper"), True), (("den",), "1"), (("linear", 0), 1.0)]:
            d = copy.deepcopy(good)
            set_path(d, path, val)
            text = json.dumps(d, separators=(",", ":"), sort_keys=True)
            probe("type", "%s %s=%r" % (cid, ".".join(map(str, path)), val), text.encode("ascii"), meta)
        # statement swap with sibling / payload transplant
        sib = {"H2-11-4-cut": "H2-11-4", "H2-17-6-odd": "H2-17-6-cut", "J-11-4-4-cut": "J-11-4-4",
               "H4-7-4-cut": "H4-7-4", "H2-7-3": "H2-12-6"}[cid]
        other = INDEX[sib]["statement"]
        d = copy.deepcopy(good)
        d["statement"] = copy.deepcopy(other)
        probe("binding", "%s payload under %s statement" % (cid, sib), dump(d), other)
        probe("binding", "%s doc bound to %s manifest row" % (cid, sib), dump(good), other)
        for delta in (1, -1):
            d = copy.deepcopy(good)
            d["statement"]["upper"] = meta["upper"] + delta
            probe("binding", "%s upper%+d (doc+manifest)" % (cid, delta), dump(d), d["statement"])
        d = copy.deepcopy(good)
        b = Fraction(meta["bound"]) + Fraction(1, 7)
        d["statement"]["bound"] = str(b)
        d["statement"]["upper"] = b.numerator // b.denominator
        probe("binding", "%s weaker bound claim B+1/7 with unchanged valid dual" % cid, dump(d), d["statement"])
        d = copy.deepcopy(good)
        d["statement"]["lp"] = str(Fraction(meta["lp"]) + 1)
        probe("binding", "%s lp field inflated" % cid, dump(d), d["statement"])
        if meta["level"] != "base":
            d = copy.deepcopy(good)
            d["statement"]["level"] = "base"
            d["statement"]["id"] = cid.rsplit("-", 1)[0]
            probe("binding", "%s strengthened payload relabelled base" % cid, dump(d), d["statement"])
        d = copy.deepcopy(good)
        d["statement"]["witness"] = "" if meta["witness"] else "fake"
        probe("binding", "%s witness flag flipped" % cid, dump(d), d["statement"])
    # manifest/inventory level (primary exposes inventory(); second is exercised by file probes)
    raw = read_bytes(os.path.join(COPY, "manifest.json"))
    files = sorted(os.listdir(os.path.join(COPY, "certificates")))
    for name, fn, bad in [
        ("inventory control", lambda: ONE.inventory(raw, files, ONE.PIN), False),
        ("omit certificate file", lambda: ONE.inventory(raw, files[1:], ONE.PIN), True),
        ("extra certificate file", lambda: ONE.inventory(raw, files + ["zz.json"], ONE.PIN), True),
        ("manifest row removed", lambda: ONE.inventory(dump(MANIFEST[1:]), files[1:], ONE.PIN), True),
        ("manifest re-serialised (same content)", lambda: ONE.inventory(dump(MANIFEST), files, ONE.PIN), True),
    ]:
        res, why = outcome(fn)
        RESULTS.append(dict(category="manifest", name=name, should_reject=bad, primary=res, primary_reason=why,
                            second="n/a", blinded="n/a",
                            escape=["primary"] if bad and res == "accepted" else [],
                            false_reject=["primary"] if (not bad and res != "accepted") else []))


# ---------------------------------------------------------------------------
# 3. Mathematical forgeries (fully consistent except for the defect probed)
# ---------------------------------------------------------------------------


def first_block(doc, prefix="P."):
    return sorted(k for k in doc["matrices"] if k.startswith(prefix))[0]


def math_probes():
    targets = ["H2-7-3", "H2-11-4-cut", "H2-12-6", "H3-6-3", "H3-9-4-cut", "H4-6-4", "H4-7-4-cut",
               "H4-9-6-cut", "J-10-4-4", "J-11-4-4-cut", "H2-17-6-odd"]
    for cid in targets:
        good = base_doc(cid)
        meta = INDEX[cid]["statement"]
        key0 = first_block(good)  # P.0.0 / P.0.0 ; entry (0,0) carries the constant orbit

        # (a) lower the dual constant by breaking PSD at the origin entry, keep all else consistent
        d = copy.deepcopy(good)
        Y = d["matrices"][key0]
        Y[0][0] -= 10 ** 30
        data, st = forge(d)
        probe("psd", "%s origin entry lowered (non-PSD), bound/slacks re-forged" % cid, data, st)

        # (b) zero pivot with a nonzero row (diagonal zeroed, coupling kept)
        d = copy.deepcopy(good)
        Y = d["matrices"][key0]
        if len(Y) >= 2:
            Y[0][0] = 0
            if Y[0][1] == 0:
                Y[0][1] = Y[1][0] = 1
            data, st = forge(d)
            probe("psd", "%s zero pivot with coupled row, re-forged" % cid, data, st)

        # (c) nonzero Schur row only after an elimination step
        d = copy.deepcopy(good)
        nb = first_block(d, "N.")
        Y = d["matrices"][nb]
        if len(Y) >= 3:
            n = len(Y)
            Z = [[0] * n for _ in range(n)]
            for i, row in enumerate(((4, 2, 2), (2, 1, 0), (2, 0, 1))):
                Z[i][:3] = list(row)
            d["matrices"][nb] = Z
            data, st = forge(d)
            probe("psd", "%s Schur-hidden coupled zero pivot (4,2,2;2,1,0;2,0,1), re-forged" % cid, data, st)
            d = copy.deepcopy(good)
            Z = [[0] * n for _ in range(n)]
            for i, row in enumerate(((1, 1, 0), (1, 1, 1), (0, 1, 1))):
                Z[i][:3] = list(row)
            d["matrices"][nb] = Z
            data, st = forge(d)
            probe("psd", "%s Schur-hidden coupled zero pivot (1,1,0;1,1,1;0,1,1), re-forged" % cid, data, st)

        # (d) indefinite 2x2 with positive diagonal
        d = copy.deepcopy(good)
        Y = d["matrices"][key0]
        if len(Y) >= 2:
            Y[0][1] = Y[1][0] = abs(Y[0][0]) + abs(Y[1][1]) + 1
            data, st = forge(d)
            probe("psd", "%s indefinite 2x2 minor, re-forged" % cid, data, st)

        # (e) asymmetry
        d = copy.deepcopy(good)
        Y = d["matrices"][key0]
        if len(Y) >= 2:
            Y[0][1] += 1
            data, st = forge(d)
            probe("psd", "%s asymmetric block, re-forged" % cid, data, st)

        # (f) negative / boolean multipliers
        d = copy.deepcopy(good)
        d["linear"][0] = -1 - d["linear"][0]
        data, st = forge(d)
        probe("multiplier", "%s negative Delsarte multiplier, re-forged" % cid, data, st)
        if good["cuts"]:
            k = sorted(good["cuts"])[0]
            d = copy.deepcopy(good)
            d["cuts"][k] = -1
            data, st = forge(d)
            probe("multiplier", "%s negative cut multiplier %s, re-forged" % (cid, k), data, st)

        # (g) foreign / malformed cut names
        lvl = meta["level"]
        q, n, dd, w = meta["params"]
        names = ["T.0.0.0.0.0", "T.03.3.4.0.3", "Z.1", "S.1", "D.1", "O.1", "B.0.0.0.0.0", "B.1.0.0.0.1",
                 "B.2.2.1.0.0", "B.-1.0.0.0.0", "B.1.0.0.0.0.0", "T." + ".".join(["1"] * 5)]
        for nm in names:
            d = copy.deepcopy(good)
            d["cuts"][nm] = 1
            try:
                data, st = forge(d)
            except Exception:  # noqa: BLE001 - our own evaluator refuses; still send raw
                data, st = dump(d), meta
            probe("cut-name", "%s inject cut %s" % (cid, nm), data, st)

        # (h) slack inventory / advertised values
        k = sorted(good["slacks"])[0]
        d = copy.deepcopy(good)
        d["slacks"].pop(k)
        probe("slack", "%s drop orbit %s" % (cid, k), dump(d), meta)
        d = copy.deepcopy(good)
        d["slacks"]["999.999.999.999"] = "0"
        probe("slack", "%s extra orbit" % cid, dump(d), meta)
        d = copy.deepcopy(good)
        d["slacks"][k] = str(Fraction(good["slacks"][k]) + 1)
        probe("slack", "%s false advertised slack" % cid, dump(d), meta)

        # (i) consistent PSD-preserving tamper that pushes an orbit negative
        d = copy.deepcopy(good)
        Y = d["matrices"][key0]
        Y[-1][-1] += 10 ** 40
        data, st = forge(d)
        probe("slack", "%s PSD-preserving tamper, negative orbit slack, re-forged" % cid, data, st)

        # (j) valid controls: positive rescaling and a PSD-preserving zero-cost change
        d = copy.deepcopy(good)
        d["den"] *= 3
        for kk in d["matrices"]:
            d["matrices"][kk] = [[3 * x for x in row] for row in d["matrices"][kk]]
        d["linear"] = [3 * x for x in d["linear"]]
        d["cuts"] = {kk: 3 * v for kk, v in d["cuts"].items()}
        data, st = forge(d, keep_upper=True)
        probe("control", "%s all multipliers x3 (valid)" % cid, data, st, should_reject=False)

        # (k) LP forgeries
        d = copy.deepcopy(good)
        d["lp_primal"][0] = "-1"
        probe("lp", "%s negative primal LP entry" % cid, dump(d), meta)
        d = copy.deepcopy(good)
        d["lp_dual"][0] = "-1"
        probe("lp", "%s negative dual LP entry" % cid, dump(d), meta)
        d = copy.deepcopy(good)
        d["lp_dual"][-1] = str(Fraction(d["lp_dual"][-1]) + 1)
        d["statement"]["lp"] = str(Fraction(meta["lp"]) + 1)
        probe("lp", "%s dual LP raised with lp field (primal mismatch)" % cid, dump(d), d["statement"])

        # (l) witness forgeries
        if good["words"]:
            ws = good["words"]
            alt = "2" if q == 2 else str(q)
            for label, mut in [
                ("duplicate codeword", lambda x: x.__setitem__(1, x[0])),
                ("wrong alphabet symbol", lambda x: x.__setitem__(0, alt + x[0][1:])),
                ("symbol 9", lambda x: x.__setitem__(0, "9" + x[0][1:])),
                ("short word", lambda x: x.__setitem__(0, x[0][:-1])),
                ("long word", lambda x: x.__setitem__(0, x[0] + "0")),
                ("word with newline", lambda x: x.__setitem__(0, x[0][:-1] + "\n")),
                ("missing word", lambda x: x.pop()),
                ("extra word", lambda x: x.append(x[0])),
                ("distance violation", None),
            ]:
                d = copy.deepcopy(good)
                if mut is None:
                    u = list(ws[1])
                    v = list(ws[0])
                    # move word 1 to distance < d from word 0 while keeping weight/alphabet
                    if w:
                        ones = [i for i, c in enumerate(v) if c == "1"]
                        zeros = [i for i, c in enumerate(v) if c == "0"]
                        v[ones[0]], v[zeros[0]] = "0", "1"
                    else:
                        v[0] = "1" if v[0] == "0" else "0"
                    d["words"][1] = "".join(v)
                else:
                    mut(d["words"])
                probe("witness", "%s %s" % (cid, label), dump(d), meta)
            if w:
                d = copy.deepcopy(good)
                x = d["words"][0]
                d["words"][0] = ("1" if x[0] == "0" else "0") + x[1:]
                probe("witness", "%s constant-weight violation" % cid, dump(d), meta)

        # (m) odd-size hypothesis misuse
        if lvl == "odd":
            d = copy.deepcopy(good)
            d["statement"]["upper"] += 1
            probe("odd", "%s even hypothesis size" % cid, dump(d), d["statement"])
        else:
            d = copy.deepcopy(good)
            d["cuts"]["O.1"] = 1
            probe("odd", "%s O-cut outside odd level" % cid, dump(d), meta)

        # (n) structural
        d = copy.deepcopy(good)
        d["matrices"]["P.99.99"] = [[1]]
        probe("structure", "%s extra block key" % cid, dump(d), meta)
        d = copy.deepcopy(good)
        d["matrices"].pop(sorted(d["matrices"])[-1])
        probe("structure", "%s missing block" % cid, dump(d), meta)
        d = copy.deepcopy(good)
        d["matrices"][key0][0].append(0)
        probe("structure", "%s ragged row" % cid, dump(d), meta)
        d = copy.deepcopy(good)
        d["den"] = 0
        probe("structure", "%s zero denominator" % cid, dump(d), meta)
        d = copy.deepcopy(good)
        d["extra"] = 1
        probe("structure", "%s unknown top-level field" % cid, dump(d), meta)


# ---------------------------------------------------------------------------
# 4. File-level probes (subprocess runs on disposable release copies)
# ---------------------------------------------------------------------------


def make_variant(tag, mutate):
    dst = os.path.join(SCRATCH, tag)
    if os.path.exists(dst):
        for root, dirs, files in os.walk(dst):
            os.chmod(root, 0o755)
        shutil.rmtree(dst)
    shutil.copytree(COPY, dst, symlinks=True)
    for root, dirs, files in os.walk(dst):
        os.chmod(root, 0o755)
    mutate(dst)
    return dst


def run_script(directory, script, extra=(), args=()):
    p = subprocess.run([sys.executable, "-I", "-B", *extra, script, *args], cwd=directory, env=ENV,
                       capture_output=True, check=False)
    tail = p.stderr.decode("ascii", "replace").strip().splitlines()
    return dict(exit=p.returncode, stderr_bytes=len(p.stderr),
                stderr_tail=tail[-1][:160] if tail else "", stdout=p.stdout.decode("ascii", "replace").strip()[:160])


def file_probes():
    first = sorted(os.listdir(os.path.join(COPY, "certificates")))[0]

    def symlink_cert(dst):
        c = os.path.join(dst, "certificates", first)
        os.rename(c, os.path.join(dst, "real.json"))
        os.symlink(os.path.join(dst, "real.json"), c)

    def extra_file(dst):
        write_bytes(os.path.join(dst, "certificates", ".hidden.json"), b"")

    def missing_file(dst):
        os.remove(os.path.join(dst, "certificates", first))

    def manifest_symlink(dst):
        m = os.path.join(dst, "manifest.json")
        os.rename(m, os.path.join(dst, "manifest.real"))
        os.symlink(os.path.join(dst, "manifest.real"), m)

    def cert_dir_symlink(dst):
        c = os.path.join(dst, "certificates")
        os.rename(c, os.path.join(dst, "certs.real"))
        os.symlink(os.path.join(dst, "certs.real"), c)

    def tamper_byte(dst):
        c = os.path.join(dst, "certificates", first)
        data = bytearray(read_bytes(c))
        data[-2] = ord(" ") if data[-2] != ord(" ") else ord("\n")
        write_bytes(c, bytes(data))

    def subdir(dst):
        os.mkdir(os.path.join(dst, "certificates", "sub"))

    def read_only(dst):
        for root, dirs, files in os.walk(dst):
            for f in files:
                os.chmod(os.path.join(root, f), 0o444)
        for root, dirs, files in os.walk(dst, topdown=False):
            os.chmod(root, 0o555)

    variants = [("symlinked certificate", symlink_cert, True), ("extra hidden file", extra_file, True),
                ("missing certificate", missing_file, True), ("manifest symlink", manifest_symlink, True),
                ("certificate dir symlink", cert_dir_symlink, True), ("one-byte tamper", tamper_byte, True),
                ("subdirectory in certificates", subdir, True),
                ("read-only release, report path '-' (control)", read_only, False)]
    jobs = []
    with ThreadPoolExecutor(max_workers=6) as pool:
        for tag, fn, bad in variants:
            dst = make_variant("".join(ch if ch.isalnum() else "_" for ch in tag), fn)
            extra_args = ("-",) if "read-only" in tag else ()
            for script in ("verify_classical_terwilliger.py", "independent_recheck.py"):
                jobs.append((tag, bad, script, pool.submit(run_script, dst, script, (), extra_args)))
        dev = make_variant("dev_mode", lambda d: None)
        for script in ("verify_classical_terwilliger.py", "independent_recheck.py"):
            jobs.append(("-X dev -W error (ResourceWarning / unclosed handles)", False, script,
                         pool.submit(run_script, dev, script, ("-X", "dev", "-W", "error"))))
        rows = []
        for tag, bad, script, fut in jobs:
            r = fut.result()
            accepted = r["exit"] == 0
            rows.append(dict(category="file", name=tag, script=script, should_reject=bad, **r,
                             escape=bad and accepted, false_reject=(not bad) and not accepted))
    for root, dirs, files in os.walk(SCRATCH):
        os.chmod(root, 0o755)
    return rows


# ---------------------------------------------------------------------------
# 5. Three-way derivation agreement (candidate primary / candidate second / blinded)
# ---------------------------------------------------------------------------


def _clean(row):
    return {tuple(k): v for k, v in row.items() if v}


def derivation_agreement():
    combos = sorted({(tuple(r["statement"]["params"]), r["statement"]["level"], r["statement"]["upper"])
                     for r in MANIFEST})
    out = dict(model_instances=len(combos), block_keys=0, block_entries_primary=0, block_entries_second=0,
               cut_names=0, cut_rows_compared=0, lp_rows=0, orbits=0, mismatches=[])

    def bad(msg):
        if len(out["mismatches"]) < 50:
            out["mismatches"].append(msg)

    for params, level, upper in combos:
        tag = "%s/%s" % (params, level)
        enhanced = level != "base"
        m = ONE.Model(list(params), enhanced)
        S2 = TWO.Space(params, enhanced)
        if level == "odd":
            m.parity(upper + 1)
            for k, terms in enumerate(S2.spectral, 1):
                S2.rules["O." + str(k)] = {o: (upper + 1) * a - int(o == S2.edges[0]) for o, a in terms.items()}
        sp = R.space_for(params)
        # orbit inventories and multiplicities
        if not (set(m.mult) == set(S2.freq) == set(sp.K)):
            bad(tag + " orbit inventory")
        for L in sp.K:
            out["orbits"] += 1
            if not (m.mult[L] == S2.freq[L] == sp.K[L]):
                bad(tag + " orbit size " + str(L))
        # Delsarte rows
        for k, (r1, r2, r3) in enumerate(zip(m.lp, S2.spectral, sp.lp_rows()), 1):
            out["lp_rows"] += 1
            if not (_clean(r1) == _clean(r2) == _clean(r3)):
                bad(tag + " LP row " + str(k))
        # blocks: primary
        mine = sp.blocks()
        if set(m.blocks) != set(mine):
            bad(tag + " primary block keys")
        for key, (ix, rows) in m.blocks.items():
            myrows, forms = mine[key]
            out["block_keys"] += 1
            if list(ix) != myrows:
                bad(tag + " rows " + key)
                continue
            for u in range(len(ix)):
                for v in range(u, len(ix)):
                    out["block_entries_primary"] += 1
                    if _clean(rows.get((u, v), {})) != forms[u][v]:
                        bad(tag + " primary entry %s[%d][%d]" % (key, u, v))
        # blocks: second
        seen = set()
        for a, b, indices in S2.indices():
            for side in "PN":
                seen.add("%s.%d.%d" % (side, a, b))
            kP, kN = "P.%d.%d" % (a, b), "N.%d.%d" % (a, b)
            if kP not in mine:
                bad(tag + " second block key " + kP)
                continue
            for u, i in enumerate(indices):
                for v, j in enumerate(indices):
                    fp, fn = {}, {}
                    for x, edge, t, s in S2.types[i, j]:
                        c = S2.coefficient(i, j, t, s, a, b)
                        if x:
                            fp[x] = fp.get(x, 0) + c
                            fn[x] = fn.get(x, 0) - c
                        fn[edge] = fn.get(edge, 0) + c
                    out["block_entries_second"] += 2
                    if _clean(fp) != mine[kP][1][u][v] or _clean(fn) != mine[kN][1][u][v]:
                        bad(tag + " second entry %s[%d][%d]" % (kP, u, v))
        if seen != set(mine):
            bad(tag + " second block inventory")
        # cut inventories and rows
        q, n, d, w = params
        names1 = set(m.cuts)
        names2 = set(S2.rules)
        names3 = set()
        candidates = sp.all_cut_names(level)
        if level == "odd":
            candidates = candidates + ["O.%d" % k for k in range(1, n + 1)]
        for nm in candidates:
            try:
                sp.cut_row(nm, level, upper, set())
                names3.add(nm)
            except R.Reject:
                pass
        if enhanced and not w and q >= 3 and d in (4, 5, 6):
            for nm in candidates:
                if nm.startswith("B."):
                    try:
                        TWO.packing(nm, S2.edges, S2.freq, q, n, d)
                        names2.add(nm)
                    except ValueError:
                        pass
        if not (names1 == names2 == names3):
            bad(tag + " cut inventory sizes %d/%d/%d" % (len(names1), len(names2), len(names3)))
        out["cut_names"] += len(names1)
        for nm in sorted(names1 & names2 & names3):
            r1 = _clean(m.cuts[nm])
            r2 = _clean(TWO.packing(nm, S2.edges, S2.freq, q, n, d) if nm.startswith("B.") else S2.rules[nm])
            r3 = _clean(sp.cut_row(nm, level, upper, set()))
            out["cut_rows_compared"] += 1
            if not (r1 == r2 == r3):
                bad(tag + " cut row " + nm)
    return out


# ---------------------------------------------------------------------------
# 6. Static checks
# ---------------------------------------------------------------------------


def static_scan(path):
    src = read_bytes(path).decode("utf-8")
    tree = ast.parse(src)
    floats = sorted(n.lineno for n in ast.walk(tree) if isinstance(n, ast.Constant) and type(n.value) in (float, complex))
    names = sorted({n.id for n in ast.walk(tree) if isinstance(n, ast.Name)} & {"float", "complex"})
    attrs = sorted({n.attr for n in ast.walk(tree) if isinstance(n, ast.Attribute)} & {"sqrt", "fsum", "log", "exp"})
    imports = sorted({a.name.split(".")[0] for n in ast.walk(tree) if isinstance(n, ast.Import) for a in n.names}
                     | {(n.module or "").split(".")[0] for n in ast.walk(tree) if isinstance(n, ast.ImportFrom)})
    asserts = sorted(n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert))
    with_items = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.With):
            for it in n.items:
                with_items.add(id(it.context_expr))
    bare_open = sorted(n.lineno for n in ast.walk(tree) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
                       and n.func.id == "open" and id(n) not in with_items)
    return dict(file=os.path.basename(path), float_literals=floats, float_names=names, math_attrs=attrs,
                imports=imports, numpy_or_scipy=bool({"numpy", "scipy"} & set(imports)), bare_asserts=asserts,
                open_outside_with=bare_open, sha256=hashlib.sha256(src.encode("utf-8")).hexdigest())


def main():
    parser_probes()
    binding_probes()
    math_probes()
    frows = file_probes()
    agreement = derivation_agreement()
    static = [static_scan(os.path.join(COPY, f)) for f in
              ("verify_classical_terwilliger.py", "independent_recheck.py", "mutate_classical_terwilliger.py", "run_r4.py")]
    static.append(static_scan(os.path.join(HERE, "blinded_recheck_classical_terwilliger.py")))
    static.append(static_scan(os.path.abspath(__file__)))
    escapes = [r for r in RESULTS if r["escape"]] + [r for r in frows if r["escape"]]
    false_rejects = [r for r in RESULTS if r["false_reject"]] + [r for r in frows if r["false_reject"]]
    crashes = [dict(name=r["name"], **{t: r[t + "_reason"] for t in ("primary", "second", "blinded")
                                       if r.get(t) == "crash"})
               for r in RESULTS if "crash" in (r.get("primary"), r.get("second"), r.get("blinded"))]
    summary = dict(
        release_copy=os.path.relpath(COPY, HERE),
        in_process_probes=len(RESULTS),
        file_probes=len(frows),
        must_reject=sum(r["should_reject"] for r in RESULTS) + sum(r["should_reject"] for r in frows),
        controls=sum(not r["should_reject"] for r in RESULTS) + sum(not r["should_reject"] for r in frows),
        escapes=len(escapes),
        false_rejects=len(false_rejects),
        crash_rejections=len(crashes),
        per_checker={t: dict(accepted=sum(r.get(t) == "accepted" for r in RESULTS),
                             rejected=sum(r.get(t) == "rejected" for r in RESULTS),
                             crash=sum(r.get(t) == "crash" for r in RESULTS))
                     for t in ("primary", "second", "blinded")},
    )
    summary["derivation_mismatches"] = len(agreement["mismatches"])
    out = dict(summary=summary, derivation_agreement=agreement, escapes=escapes, false_rejects=false_rejects, crashes=crashes,
               static_scan=static, file_probes=frows, probes=RESULTS)
    with open(OUT, "w", encoding="ascii") as fh:
        fh.write(json.dumps(out, indent=1, sort_keys=True) + "\n")
    print(json.dumps(summary, indent=1, sort_keys=True))
    print("derivation agreement:", json.dumps({k: v for k, v in agreement.items() if k != "mismatches"},
                                              sort_keys=True))
    for msg in agreement["mismatches"]:
        print("DERIVATION MISMATCH:", msg)
    for r in escapes:
        print("ESCAPE:", r.get("name"), r.get("script", ""), r.get("escape"))
    for r in false_rejects:
        print("FALSE REJECT:", r.get("name"), r.get("script", ""), r.get("false_reject"),
              r.get("stderr_tail", ""))
    for c in crashes:
        print("CRASH-REJECT:", json.dumps(c, sort_keys=True))


if __name__ == "__main__":
    main()

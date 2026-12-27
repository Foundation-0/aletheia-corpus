"""Black-box adversarial replay. Only the documented CLI and JSON are used."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
CHECKER = ROOT / "check_dose_certificate.py"
SOURCE = ROOT / "certificates"
MATH, SCHEMA, BIND = "MATH_REJECT", "SCHEMA_REJECT", "BINDING_MISMATCH"
EXIT = {"ACCEPT": 0, MATH: 1, SCHEMA: 2, BIND: 3, "EXEC_ERROR": 4}
PERIOD, RUN = "phenytoin_periodic", "phenytoin_escalation"
SAFE, NOM, LOW = "renal_safe", "renal_nominal", "renal_low"
REDUCED, STANDARD = "cyp_reduced", "cyp_standard"
BARRIER, ESCAPE = "glucose_safe", "glucose_excess"
SUITE = {PERIOD, RUN, SAFE, NOM, LOW, REDUCED, STANDARD, BARRIER, ESCAPE}


def invoke(flags, args, expected):
    command = [sys.executable, *flags, str(CHECKER), *args, "--json"]
    proc = subprocess.run(command, capture_output=True, timeout=30)
    if proc.stderr or proc.returncode != EXIT[expected]:
        raise ValueError((expected, proc.returncode, proc.stderr[:300], proc.stdout[:300]))
    result = json.loads(proc.stdout)
    if result["status"] != expected:
        raise ValueError((expected, result))
    return proc.stdout


def modes():
    outputs = []
    for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
        raw = invoke(flags, ["--all"], "ACCEPT")
        cases = json.loads(raw)["cases"]
        if set(cases) != SUITE or any(v["status"] != "ACCEPT" or v["case"] != n
                                      for n, v in cases.items()):
            raise ValueError("valid suite mismatch")
        outputs.append(raw)
    if len(set(outputs)) != 1:
        raise ValueError("output byte mismatch")
    return hashlib.sha256(outputs[0]).hexdigest()


def encode(doc):
    return json.dumps(doc, separators=(",", ":"), sort_keys=True).encode("ascii")


def sample(name):
    return json.loads((SOURCE / (name+".json")).read_bytes())


def changed(name, path, value, rehash=False):
    doc = sample(name)
    target = doc
    for key in path[:-1]:
        target = target[key]
    if value is None:
        del target[path[-1]]
    else:
        target[path[-1]] = value
    if rehash:
        doc["statement_sha256"] = hashlib.sha256(encode(doc["statement"])).hexdigest()
    return encode(doc)


def attacks():
    for label, case, path, replacement in [
        ("widen renal box", SAFE, ["parameters", "k10"], ["2/25", "17/100"]),
        ("shrink renal box", SAFE, ["parameters", "k10"], ["7/50", "4/25"]),
        ("raise toxicity ceiling", RUN, ["bounds", "C", 1], "21"),
        ("fake phase trap", PERIOD, ["initial", 0], ["14", "16"]),
        ("omit timing jitter", PERIOD, ["schedule", "jitter"], None),
        ("omit bolus", PERIOD, ["schedule", "bolus"], "0"),
        ("delete second infusion", SAFE, ["schedule", "segments", 2], None),
        ("change AUC units", NOM, ["units", "auc24"], "mg*min/L"),
        ("flip toxic outcome", STANDARD, ["claim"], "co_safe"),
        ("erase inhibitor", REDUCED, ["schedule", "segments", 0, 1, 1], "0"),
        ("replace meal", ESCAPE, ["schedule", "segments", 0, 1, 0], ["80", "90"]),
        ("reduce overdose", ESCAPE, ["schedule", "bolus"], ["1", "11/10"]),
        ("weaken glucose barrier", BARRIER, ["bounds", "minimum"], "50"),
        ("change model", RUN, ["model"], "linear"),
        ("change time step", PERIOD, ["step"], "1/2"),
    ]:
        # Even attackers able to recompute the internal digest cannot change the pin.
        yield label, case, BIND, changed(case, ["statement", *path], replacement, True)
    yield "swap digest", RUN, BIND, changed(RUN, ["statement_sha256"], sample(PERIOD)["statement_sha256"])
    yield "substitute whole case", LOW, BIND, encode(sample(NOM))
    yield "stale digest", RUN, BIND, changed(RUN, ["statement", "parameters", "Vmax"], "1/2")
    for label, case, path, replacement in [
        ("forged Picard box", NOM, ["tubes", 0, 0, 0], ["15", "15"]),
        ("second compartment forgery", SAFE, ["tubes", 0, 1, 1], ["0", "1"]),
        ("missing final step", RUN, ["tubes", 0, -1], None),
        ("missing late path", PERIOD, ["tubes", 1], None),
        ("ignore jump in tube", PERIOD, ["tubes", 0, 44], sample(PERIOD)["proof"]["tubes"][0][43]),
        ("reverse jitter branches", PERIOD, ["tubes"], sample(PERIOD)["proof"]["tubes"][::-1]),
        ("wrong renal flow", LOW, ["tubes"], sample(NOM)["proof"]["tubes"]),
        ("wrong impulse response", ESCAPE, ["tubes"], sample(BARRIER)["proof"]["tubes"]),
        ("tamper AUC lower", SAFE, ["results", "auc24", 0], "450"),
        ("hide AUC breach", LOW, ["results", "auc24"], ["500", "599"]),
        ("invent peak", NOM, ["results", "peak"], ["21", "25"]),
        ("invent trough", NOM, ["results", "trough"], ["11", "12"]),
        ("understate MM breach", RUN, ["results", "end", 0], ["19", "20"]),
        ("fake crossing", RUN, ["results", "crossing"], "119"),
        ("fake linear comparison", RUN, ["results", "linear"], "17"),
        ("fake prior endpoint", RUN, ["results", "before"], ["12", "13"]),
        ("tighten invariant image", PERIOD, ["results", "end", 0], ["14", "16"]),
        ("hide C1 escape", STANDARD, ["results", "end", 0], ["18", "19"]),
        ("hide glucose escape", ESCAPE, ["results", "at"], ["71", "72"]),
        ("invent glucose minimum", BARRIER, ["results", "range", 0, 0], "98"),
    ]:
        yield label, case, MATH, changed(case, ["proof", *path], replacement)
    for label, replacement in [
        ("zero denominator", "1/0"), ("unreduced", "6/4"), ("decimal string", "1.5"),
        ("leading zero", "01"), ("signed zero", "-0"), ("oversized rational", "1"*65),
        ("boolean", True), ("unexpected object", {}), ("integer token", 1)
    ]:
        yield label, RUN, SCHEMA, changed(RUN, ["proof", "tubes", 0, 0, 0, 0], replacement)
    base = encode(sample(RUN))
    for token in [b"1.5", b"2e1", b"NaN", b"Infinity", b"-Infinity", b"null"]:
        yield token.decode("ascii"), RUN, SCHEMA, base.replace(b'"16"', token, 1)
    yield "duplicate nested key", RUN, SCHEMA, base.replace(b'"linear":', b'"linear":"16","linear":', 1)
    yield "unknown member", RUN, SCHEMA, base.replace(b'{"proof":', b'{"approved":"yes","proof":', 1)
    yield "reversed interval", RUN, SCHEMA, changed(RUN, ["proof", "tubes", 0, 0, 0], ["2", "1"])
    yield "extra dimension", RUN, SCHEMA, changed(RUN, ["proof", "tubes", 0, 0], [["1","2"]]*2)
    yield "truncated file", RUN, SCHEMA, base[:-1]


def main():
    digest = modes()
    labels = {}
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "test.json"
        # A missing file must remain distinguishable from mathematical rejection.
        invoke(["-I", "-B"], [str(f)], "EXEC_ERROR")
        for label, case, verdict, raw in attacks():
            if label in labels or raw == encode(sample(case)) or verdict not in (MATH, SCHEMA, BIND):
                raise ValueError("invalid mutation "+label)
            f.write_bytes(raw)
            try:
                invoke(["-I", "-B"], [str(f), "--case", case], verdict)
            except Exception as exc:
                raise ValueError("mutation failed: "+label) from exc
            labels[label] = verdict
    if len(labels) < 16:
        raise ValueError("insufficient coverage")
    print(json.dumps(dict(valid=len(SUITE), accepted=len(SUITE), mutations=len(labels),
                          killed=len(labels), false_accepts=0, crashes=0, modes=3,
                          r4_sha256=digest, verdicts=labels), sort_keys=True))


if __name__ == "__main__":
    main()

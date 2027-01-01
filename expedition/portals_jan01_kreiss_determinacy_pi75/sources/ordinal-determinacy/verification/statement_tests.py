#!/usr/bin/env python3
"""Run after lake build with lake env python3 -B verification/statement_tests.py.

Check the manuscript signatures against the built modules. Recreate 44 historical
rejections, then test two ways of adding an unproved clause to the conclusion.
All examples are sent to Lean on standard input. No files are written.
"""
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
V3 = ROOT / "evidence/v3"
A, B = V3 / "v3a", V3 / "v3b"
COMMAND = ["lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true", "--stdin"]


def read(path):
    return path.read_text(encoding="utf-8")


def compare(log, path):
    if log != read(path):
        raise SystemExit(f"Output differs from {path.relative_to(ROOT)}")


def check(code, expected=0, *, binder=False):
    """Reject parser, import or other unexpected failures even on negative tests."""
    proc = subprocess.run(COMMAND, cwd=ROOT, input=code, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    out = proc.stdout
    errors = re.findall(r"^<stdin>:\d+:\d+: error: (.*)$", out, flags=re.MULTILINE)
    kinds = ("changed last clause or moved parameters at 38, 5",) if binder else (
        "Type mismatch", "Application type mismatch: The argument")
    if (proc.returncode != int(expected > 0) or len(errors) != expected
            or out.count("error:") != expected or any(e not in kinds for e in errors)
            or "warning:" in out):
        raise SystemExit(f"Expected {expected} specific Lean errors, got {errors!r}\n{out[:1800]}")
    return out


def replace(text, old, new):
    if old == new or old not in text:
        raise SystemExit(f"Cannot find statement fragment {old!r}")
    return text.replace(old, new, 1)


def original():
    main = read(A / "MainTypes.lean")
    inv = read(A / "InvariantTypes.lean")
    guard = read(A / "CheckTuple.lean")
    source = read(ROOT / "lean/V3Main/Paper.lean")
    signature = source[source.index("namespace V3Main"):source.index(" := by")]
    paper = ("import V3Main.Paper\n" + replace(signature, "theorem paper", "example")
             + " := V3Main.paper v\nend\nend V3Main\n")
    for code in [main, inv, paper]:
        check(code)
    compare(check(guard), A / "proof-only.txt")
    tests = [
        (paper, "Applications D W", "Applications W D"),
        (paper, "Applications D W", "Applications D K"),
        (paper, "Applications D W",
         "Applications D W ∧ ∀ M, ¬ ∃ α, Cutoffs.Measurable (V3Invariant.I M ∅) α"),
        (paper, "¬ OrdinalUA W", "OrdinalUA W"),
        (main, "A ∉ J", "A ∈ J"),
        (main, "¬ ∃ L ∈ D", "∃ L ∈ D"),
        (main, "CH C ∧ J = JI C", "CH C ∧ J = D"),
        (main, "Captured D W ∧", "Captured W D ∧"),
        (inv, "I X ∅ ⊂ Ghod X", "Ghod X ⊂ I X ∅"),
        (inv, "V3Invariant.Interprets X A Y B → IsPayoff",
         "V3Invariant.Interprets X B Y A → IsPayoff"),
        (inv, "∀ α < δ, ¬Cutoffs.Measurable", "∀ α ≤ δ, ¬Cutoffs.Measurable"),
        (guard, "(mkBVar 4) (mkBVar 2)", "(mkBVar 4) (mkBVar 3)"),
    ]
    logs = []
    for i, (code, old, new) in enumerate(tests, 1):
        result = check(replace(code, old, new), 1, binder=(code == guard))
        logs.append(f"REJECTION {i}: {old} => {new}\n" + result)
    compare("\n".join(logs), A / "signatures-negative.txt")
    print("Original signatures passed and 12 mutations failed as recorded.", flush=True)


def omissions():
    intro = ("import V3Main.Paper\nimport V3Reflection.Types\nopen UniversalDet ZFSet V3Main\n"
             "variable {D W : Z} {Ω : Cardinal.{0}}\n")
    tests = [
        ("ModelsZF D → Boundary.AD D → ¬ Boundary.Wellorderable D (Boundary.Cantor D)",
         "@V3Main.no_real_order D", ["ModelsZF D → ", "Boundary.AD D → "]),
        ("ModelsZFC W → UniversalOD W → Reflection W", "@V3Main.reflect_all W",
         ["ModelsZFC W → ", "UniversalOD W → "]),
        ("ModelsZFC W → (W : Set Z).Countable → UnboundedExtendibles W → "
         "∃ C, V3Transfer.Chosen W C ∧ V3Transfer.PairProperties W C ∧ "
         "V3Transfer.SameOrders (Foundations.Berkeley.N W).carrier W C",
         "@V3Transfer.same_orders W",
         ["ModelsZFC W → ", "(W : Set Z).Countable → ", "UnboundedExtendibles W → "]),
    ]
    good = "".join(f"example : {t} := {pr}\n" for t, pr, _ in tests)
    bad = "".join(f"example : {replace(t, premise, '')} := {pr}\n"
                  for t, pr, premises in tests for premise in premises)
    check(intro + good)
    compare(intro + good + "\nEXPECTED FAILURES\n" + bad + check(intro + bad, 7),
            A / "omissions.txt")
    print("The three applications passed and all seven premise omissions failed.", flush=True)


def supplement():
    groups = [
        ("SupplementTypes", [
            ("major D I F R ∈ U ↔", "major D I F R ∈ T ↔"),
            ("Size M (Binary.conditions M omegaZ ε.toZFSet) ε",
             "Size M (Binary.conditions M omegaZ ε.toZFSet) Ω₀"),
            ("∀ κ < δ,", "∀ κ ≤ δ,"),
            ("BeckerLowerBound → ∀", "∀"),
            ("Applications D W ∧", "Applications W D ∧"),
            ("NoMeasures W ↔ LowerBound W", "NoMeasures W ∧ LowerBound W"),
        ]),
        ("DirectTypes", [
            ("x (2*n) =", "x (2*n+1) ="),
            ("Fixed M z₀ ⊆ Fixed M x", "Fixed M x ⊆ Fixed M z₀"),
            ("M Ω₀ β → α ≤ β", "M Ω₀ β → β ≤ α"),
            ("DefinableReals M z₀", "DefinableReals M ∅"),
        ]),
    ]
    logs = []
    for name, changes in groups:
        code = read(B / (name + ".lean"))
        logs.append(code + "\n" + check(code))
        header, *examples = code.split("\nexample ")
        tests = []
        for old, new in changes:
            block = next(ex for ex in examples if old in ex).split("\nend ")[0]
            tests.append(replace(block, old, new))
        bad = (header + "\nexample " + "\nexample ".join(tests)
               + "\nend " + code.split("\nend ", 1)[1])
        logs.append(bad + "\n" + check(bad, len(tests)))
    compare("\n".join(logs), B / "supplement-rejection.txt")
    print("Supplement signatures passed and ten mutations failed as recorded.", flush=True)


def final():
    code = read(V3 / "ReviewTypes.lean")
    output = check(code)
    header, block = code.rsplit("\nend", 1)[0].split("\nexample ")
    changes = [
        ("Joint Ω D K W", "Joint Ω W K D"),
        ("Further D W", "Further W D"),
        ("powers D omegaZ", "powers W omegaZ"),
        ("¬ Wellorderable D", "Wellorderable D"),
        ("Weak.Universal (V3Invariant.J B)", "Weak.Universal B"),
        ("¬ UniversalOD C", "UniversalOD C"),
        ("¬ WinnerIn B", "WinnerIn B"),
        ("¬ WinnerIn C", "WinnerIn C"),
        ("A ∉ V3Invariant.J B", "A ∈ V3Invariant.J B"),
        ("t ∩ κ.toZFSet", "t ∩ ν.toZFSet"),
        ("L = H", "L ≠ H"),
        ("HOD D ⊆ D", "D ⊆ HOD D"),
        ("V3Invariant.I X ∅", "V3Invariant.I X K"),
        ("⊂ V3Invariant.Ghod W", "⊆ V3Invariant.Ghod W"),
        ("IsRamsey (V3Invariant.I W ∅)", "IsRamsey W"),
    ]
    bad = header + "".join("\nexample " + replace(block, a, b) for a, b in changes) + "\nend\n"
    compare("\n".join([code, output, bad, check(bad, len(changes))]), V3 / "negative-types.txt")
    print("The full signature passed and 15 mutations failed as recorded.", flush=True)

    # Neither the statement for the original W nor its extension-wide version
    # follows by applying the checked proof term to the stronger signature.
    compare(check(read(ROOT / "checks/v3/Corollary243.lean")), ROOT / "verification/Corollary243.txt")
    strict = "V3Invariant.I W ∅ ⊂ V3Invariant.Ghod W ∧"
    check(replace(code, strict, strict + " (¬ ∃ α, Cutoffs.Measurable (V3Invariant.I W ∅) α) ∧"), 1)
    check(replace(code, "Further D W ∧", "Further D W ∧ NoMeasures W ∧"), 1)
    print("Corollary 24.3 passed. Both attempts to insert the removed claim failed.", flush=True)


if __name__ == "__main__":
    start = time.monotonic()
    original()
    omissions()
    supplement()
    final()
    print(f"All 46 rejection tests passed in {time.monotonic() - start:.1f} seconds.")

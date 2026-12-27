#!/usr/bin/env python3
"""Run binder and checker as separate processes: valid certificates, adversarial mutants, crash controls.

Structured semantic mutations are resealed. Separate probes exercise parsing, pins and checksum validation.
A mutant counts as killed only on its expected status AND reason code. EXEC_ERROR is never a kill.
"""
import argparse
import ast
import copy
import hashlib
import json
import runpy
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
FLAGS = ["-I", "-B"] + (["-O"] if sys.flags.optimize else []) + (["-W", "error"] if "error" in sys.warnoptions else [])


def tool(name, *args):
    run = subprocess.run([sys.executable, *FLAGS, str(HERE / name), *map(str, args)], capture_output=True, text=True, timeout=600)
    return run.returncode, run.stdout, run.stderr


def digest(data):
    return hashlib.sha256(data).hexdigest()


def reseal(cert):
    body = {k: v for k, v in cert.items() if k != "body_sha256"}
    cert["body_sha256"] = digest(json.dumps(body, sort_keys=True, separators=(",", ":")).encode())
    return cert


def claim(cert, name):
    return next(a for a in cert["assertions"] if a["hypothesis"] == name)


# ---------- mutations of the clinical certificate ----------

def drop_rare_subgroup(c):
    u = c["universes"][0]
    u["subgroups"] = [g for g in u["subgroups"] if g["id"] != "rare_variant"]
    u["universe"] = sum(g["n"] for g in u["subgroups"])


def rare_subgroup_marked_estimable(c):
    c["universes"][0]["subgroups"][2]["estimable"] = True


def shrink_denominator(c):
    c["universes"][0]["subgroups"][0]["n"] -= 50


def drop_abstained_hypothesis(c):
    c["assertions"] = [a for a in c["assertions"] if not a["abstain"]]
    c["e_bh"]["family_size"] = len(c["assertions"])
    c["e_bh"]["abstained"] = []


def inverse_e_as_p(c):
    # E^-1 of H6's mean is about 0.0346. Rounded up to 7/200 it is printed where the valid bound belongs.
    claim(c, "H6")["p_any_dependence"] = "7/200"


def weight_sum_inflated(c):
    claim(c, "H1")["looks"][0]["weight"] = "3/4"


def weights_moved_after_looking(c):
    a = claim(c, "H6")
    a["looks"][0]["weight"], a["looks"][1]["weight"] = "1", "0"
    a["e_lower"], a["e_upper"] = a["looks"][0]["e_lower"], a["looks"][0]["e_upper"]


def span_hash_swapped(c):
    a, b = claim(c, "H1"), claim(c, "H2")
    a["span_sha256"], b["span_sha256"] = b["span_sha256"], a["span_sha256"]


def display_text_strengthened(c):
    a = claim(c, "H4")
    a["display_text"] = a["markup"] = "Headache was not more frequent on drug A"
    a["span_sha256"] = digest(a["display_text"].encode())


def span_moved(c):
    a = claim(c, "H1")
    a["span"] = [a["span"][0], a["span"][1] + 1]


def unsupported_look_padded_neutral(c):
    a = claim(c, "H3")
    a["looks"][0].update(p="1", e_lower="1/2", e_upper="1/2")
    a.update(e_lower="1/2", e_upper="1/2", abstain=[], status="NOT_CERTIFIED")
    c["e_bh"]["abstained"].remove("H3")


def abstention_hidden(c):
    claim(c, "H8")["status"] = "NOT_CERTIFIED"


def losing_look_dropped(c):
    a = claim(c, "H6")
    a["looks"] = a["looks"][:1]
    a["looks"][0]["weight"] = "1"
    a["e_lower"], a["e_upper"] = a["looks"][0]["e_lower"], a["looks"][0]["e_upper"]


def post_selection_look_added(c):
    a = claim(c, "H4")
    a["looks"].append({"id": "post_hoc", "subgroup": "age_65_plus", "weight": "0", "p": "1/1000",
                       "e_lower": "1", "e_upper": "1"})


def ebh_count_inflated(c):
    c["e_bh"]["rejected"] = sorted(c["e_bh"]["rejected"] + ["H6"])
    c["e_bh"]["rejections"] += 1


def ebh_family_shrunk(c):
    c["e_bh"]["family_size"] -= 1


def e_lower_raised(c):
    a = claim(c, "H1")
    a["looks"][1]["e_lower"] = a["looks"][1]["e_upper"]


def e_enclosure_vacuous(c):
    claim(c, "H1")["looks"][1]["e_lower"] = "0"


def p_value_shaved(c):
    claim(c, "H4")["looks"][1]["p"] = "1/100000"


def check_mark_without_certificate(c):
    a = claim(c, "H6")
    a["markup"] = f'<verified-text id="H6" label="Checked">{a["display_text"]}</verified-text>'


def label_claims_whole_universe(c):
    a = claim(c, "H2")
    a["markup"] = a["markup"].replace("analysed n=360 of 1167 (age_65_plus)", "analysed n=1167 of 1167 (all subgroups)")


def alpha_relaxed(c):
    c["alpha"] = "1/10"


def negative_weight(c):
    claim(c, "H1")["looks"][0]["weight"] = "-1/2"


def unreduced_rational(c):
    claim(c, "H1")["looks"][0]["weight"] = "2/4"


def float_value(c):
    claim(c, "H1")["looks"][0]["weight"] = 0.5


def nan_value(c):
    claim(c, "H3")["looks"][0]["p"] = float("nan")


def boolean_count(c):
    c["e_bh"]["rejections"] = True


def extra_field(c):
    claim(c, "H1")["note"] = "clinically verified"


STRUCTURED = [
    (drop_rare_subgroup, "SCOPE_OMISSION_REJECT", "SUBGROUP_OMITTED"),
    (rare_subgroup_marked_estimable, "SCOPE_OMISSION_REJECT", "ESTIMABILITY_FLAG"),
    (shrink_denominator, "SCOPE_OMISSION_REJECT", "SUBGROUP_DENOMINATOR"),
    (drop_abstained_hypothesis, "SCOPE_OMISSION_REJECT", "HYPOTHESIS_FAMILY"),
    (alpha_relaxed, "SCOPE_OMISSION_REJECT", "ALPHA_NOT_REGISTERED"),
    (span_hash_swapped, "SCOPE_OMISSION_REJECT", "SPAN_HASH"),
    (span_moved, "SCOPE_OMISSION_REJECT", "SPAN_LOCATION"),
    (display_text_strengthened, "SCOPE_OMISSION_REJECT", "SPAN_HASH"),
    (losing_look_dropped, "SCOPE_OMISSION_REJECT", "LOOK_NOT_PRESPECIFIED"),
    (post_selection_look_added, "SCOPE_OMISSION_REJECT", "LOOK_NOT_PRESPECIFIED"),
    (inverse_e_as_p, "MATH_REJECT", "P_IS_NOT_MARKOV_BOUND"),
    (weight_sum_inflated, "MATH_REJECT", "WEIGHT_SUM"),
    (weights_moved_after_looking, "MATH_REJECT", "WEIGHT_CHANGED"),
    (unsupported_look_padded_neutral, "MATH_REJECT", "UNSUPPORTED_LOOK_FILLED"),
    (abstention_hidden, "MATH_REJECT", "STATUS"),
    (ebh_count_inflated, "MATH_REJECT", "E_BH_COUNT"),
    (ebh_family_shrunk, "MATH_REJECT", "FAMILY_SIZE"),
    (e_lower_raised, "MATH_REJECT", "E_NOT_ENCLOSED"),
    (e_enclosure_vacuous, "MATH_REJECT", "E_ENCLOSURE_VACUOUS"),
    (p_value_shaved, "MATH_REJECT", "P_VALUE"),
    (check_mark_without_certificate, "MATH_REJECT", "MARKUP"),
    (label_claims_whole_universe, "MATH_REJECT", "MARKUP"),
    (negative_weight, "SCHEMA_REJECT", "FIELD_TYPE"),
    (unreduced_rational, "SCHEMA_REJECT", "FIELD_TYPE"),
    (float_value, "SCHEMA_REJECT", "FLOAT_TOKEN"),
    (nan_value, "SCHEMA_REJECT", "FLOAT_TOKEN"),
    (boolean_count, "SCHEMA_REJECT", "FIELD_TYPE"),
    (extra_field, "SCHEMA_REJECT", "FIELD_SET"),
]


# ---------- static audit ----------

def static_audit():
    """Imports, bare asserts, and function bodies common to binder and checker."""
    trees = {p.name: ast.parse(p.read_text(encoding="utf-8")) for p in sorted([*HERE.glob("*.py"), HERE.parent / "certified_knn" / "certified_knn_oracle.py", HERE.parent / "run_r4.py"])}
    imports = {n: sorted({m.split(".")[0] for node in ast.walk(t) for m in
                          ([a.name for a in node.names] if isinstance(node, ast.Import) else
                           [node.module or "."] if isinstance(node, ast.ImportFrom) else [])}) for n, t in trees.items()}

    def bodies(name):
        return {ast.dump(ast.Module(f.body, [])) for f in ast.walk(trees[name]) if isinstance(f, ast.FunctionDef)}
    source = (HERE / "check_evidence_cert.py").read_text(encoding="utf-8")
    dynamic = sorted({n.id for n in ast.walk(trees["check_evidence_cert.py"]) if isinstance(n, ast.Name)
                      and n.id in ("__import__", "exec", "eval", "compile")})
    verifiers = ["check_evidence_cert.py", "verify_sharp_inflation.py", "certified_knn_oracle.py"]
    proposers = ["evidence_binder.py", "sharp_search.py"]
    shared = {v: sum(len(bodies(v) & bodies(p)) for p in proposers) for v in verifiers}
    return {
        "shared_function_bodies": shared,
        "verifier_imports": {v: imports[v] for v in verifiers},
        "bare_asserts": sum(isinstance(n, ast.Assert) for t in trees.values() for n in ast.walk(t)),
        "non_stdlib_imports": sorted({m for v in imports.values() for m in v if m not in sys.stdlib_module_names}),
        "checker_imports": imports["check_evidence_cert.py"],
        "checker_names_binder": "evidence_binder" in source, "checker_dynamic_code": dynamic,
        "function_bodies_shared_with_binder": len(bodies("check_evidence_cert.py") & bodies("evidence_binder.py")),
    }


def differential_checks():
    """Only this test harness loads both sides. None of the three verifiers imports a proposer."""
    binder, checker, sharp = [runpy.run_path(str(HERE / (name + ".py"))) for name in
                              ("evidence_binder", "check_evidence_cert", "verify_sharp_inflation")]
    points = [Q(a, b) for b in (7, 100, 997, 10**6) for a in (1, 2, 3, 5, b//3, b//2, b-1)]
    points += [Q(1), Q(1, 10**40)]
    for p in points:
        lo, hi = binder["e_bounds"](p)
        for x, y in (checker["e_range"](p), sharp["E"](p)):
            if not lo <= x <= y <= hi:
                raise ValueError("independent enclosures do not nest")
    tables = 0
    for nt in range(1, 9):
        for nc in range(1, 9):
            for a in range(nt+1):
                for c in range(nc+1):
                    args = (a, nt, c, nc)
                    if binder["fisher_greater"](*args) != checker["hypergeometric_tail"](*args):
                        raise ValueError("Fisher tail disagreement")
                    tables += 1
    # The lower tail needs relative slack, and at the other end p may round to one.
    for p in (Q(1, 10**200), 1 - Q(1, 10**200)):
        lo, hi = binder["e_bounds"](p)
        x, y = checker["e_range"](p)
        if not lo <= x <= y <= hi or hi-lo > checker["WIDTH"]*hi:
            raise ValueError("extreme p-value replay")
    return {"three_way_enclosures": len(points), "extreme_p_values": 2, "fisher_tables": tables}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--out")
    args = ap.parse_args(argv)
    result = {"differential": differential_checks(), "valid": [], "mutants": [], "controls": []}
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)

        def check(cert_path, bundle_path, pin):
            code, out, err = tool("check_evidence_cert.py", "--cert", cert_path, "--bundle", bundle_path, "--bundle-sha256", pin)
            try:
                verdict = json.loads(out)
            except ValueError:
                verdict = {"status": "EXEC_ERROR", "code": "NO_VERDICT", "where": err[-200:]}
            return {**verdict, "exit": code}

        files = sorted((HERE / "fixtures").glob("*.bundle.json"))
        if {p.stem for p in files} != {"clinical.bundle", "one_loose.bundle", "one_null.bundle", "one_strict.bundle"}:
            raise RuntimeError("incorrect fixture inventory")
        for bundle_path in files:
            name = bundle_path.name.split(".")[0]
            cert_path = tmp / f"{name}.cert.json"
            code, out, err = tool("evidence_binder.py", "--bundle", bundle_path, "--out", cert_path)
            if code:
                raise RuntimeError(f"binder failed on {name}: {err[-400:]}")
            got = check(cert_path, bundle_path, digest(bundle_path.read_bytes()))
            shipped = HERE / "fixtures" / f"{name}.cert.json"
            result["valid"].append({"bundle": name, "body_sha256": out.strip(), "exit": got["exit"], "status": got["status"], "code": got["code"],
                                    "summary": got.get("summary"), "matches_shipped": shipped.is_file() and shipped.read_bytes() == cert_path.read_bytes()})

        bundle_path = HERE / "fixtures" / "clinical.bundle.json"
        pin = digest(bundle_path.read_bytes())
        base_raw = (tmp / "clinical.cert.json").read_text(encoding="ascii")
        base = json.loads(base_raw)
        texts = []
        for mutate, status, reason in STRUCTURED:
            c = copy.deepcopy(base)
            mutate(c)
            if c == base:
                raise RuntimeError(f"{mutate.__name__} changed nothing")
            texts.append((mutate.__name__, json.dumps(reseal(c), sort_keys=True, indent=1), status, reason))
        texts += [
            ("duplicate_key", base_raw.replace('"alpha": "1/20"', '"alpha": "1/2", "alpha": "1/20"', 1), "SCHEMA_REJECT", "DUPLICATE_KEY"),
            ("exponent_token", base_raw.replace('"family_size": 8', '"family_size": 8e0', 1), "SCHEMA_REJECT", "FLOAT_TOKEN"),
            ("truncated_file", base_raw[:-40], "SCHEMA_REJECT", "NOT_JSON"),
            ("body_hash_stale", base_raw.replace(base["body_sha256"], "0" * 64), "MATH_REJECT", "BODY_HASH"),
        ]
        for name, token, reason in [
            ("positive_inf", "Infinity", "FLOAT_TOKEN"), ("negative_inf", "-Infinity", "FLOAT_TOKEN"),
            ("huge_integer", "9"*5000, "INTEGER_LIMIT"), ("huge_exponent", "1e999999999", "FLOAT_TOKEN"),
            ("nested_duplicate", '3, "rejections": 3', "DUPLICATE_KEY"),
        ]:
            texts.append((name, base_raw.replace('"rejections": 3', '"rejections": ' + token, 1), "SCHEMA_REJECT", reason))
        for name, value in [("underscore", "1_1/2"), ("space", "1/ 2"), ("rational_exponent", "1e999999999"),
                            ("decimal_string", "0.5"), ("zero_denominator", "1/0"), ("boolean_weight", True)]:
            c = copy.deepcopy(base)
            claim(c, "H1")["looks"][0]["weight"] = value
            texts.append((name, json.dumps(reseal(c)), "SCHEMA_REJECT", "FIELD_TYPE"))
        for name, text, status, reason in texts:
            if text == base_raw:
                raise RuntimeError(f"{name} changed nothing")
            path = tmp / "mutant.json"
            path.write_text(text, encoding="ascii")
            got = check(path, bundle_path, pin)
            result["mutants"].append({"mutant": name, "expected": [status, reason], "observed": [got["status"], got["code"]], "exit": got["exit"],
                                      "killed": [got["status"], got["code"]] == [status, reason] and got["exit"] == {"MATH_REJECT": 10, "SCHEMA_REJECT": 11, "SCOPE_OMISSION_REJECT": 12}[status]})
        # Give the checker a *matching* pin and resealed certificate even for bad registrations.
        original = json.loads(bundle_path.read_bytes())
        corrupted = []
        for label, keys, value, reason in [
            ("repeated_hypothesis", ("hypotheses", 1, "id"), "H1", "DUPLICATE_ID"),
            ("repeated_group", ("studies", 0, "subgroups", 1, "id"), "age_18_64", "DUPLICATE_ID"),
            ("reserved_group", ("studies", 0, "subgroups", 1, "id"), "ALL", "RESERVED_ID"),
            ("repeated_document", ("documents", 1, "id"), "TRIAL-A", "DUPLICATE_ID"),
            ("repeated_look", ("hypotheses", 0, "looks", 1, "id"), "primary", "DUPLICATE_ID"),
            ("registered_boolean", ("hypotheses", 0, "looks", 1, "exceed"), False, "FIELD_TYPE"),
            ("registered_bad_weight", ("hypotheses", 0, "looks", 0, "weight"), "1/ 2", "FIELD_TYPE"),
            ("registered_rank", ("hypotheses", 0, "looks", 1, "exceed"), 100000, "RANK_RANGE"),
            ("registered_span", ("hypotheses", 0, "span", 1), 10000, "SPAN_RANGE"),
            ("registered_count", ("studies", 0, "subgroups", 0, "treated", 0), 401, "FIELD_TYPE"),
            ("registered_alpha", ("alpha",), "0", "PARAMETERS"),
            ("registered_surrogate", ("documents", 0, "text"), "\ud800", "INVALID_UNICODE"),
            ("registered_exponent", ("alpha",), "1e999999999", "FIELD_TYPE"),
            ("registered_underscore", ("alpha",), "1_1/2", "FIELD_TYPE"),
        ]:
            bad = copy.deepcopy(original)
            node = bad
            for key in keys[:-1]:
                node = node[key]
            node[keys[-1]] = value
            corrupted.append((label, json.dumps(bad), reason))
        raw = json.dumps(original)
        corrupted += [
            ("registered_duplicate", raw.replace('"exceed": 0', '"exceed": 9, "exceed": 0', 1), "DUPLICATE_KEY"),
            ("registered_float", raw.replace('"exceed": 0', '"exceed": 0.0', 1), "FLOAT_TOKEN"),
            ("registered_huge", raw.replace('"exceed": 0', '"exceed": 1e999999999', 1), "FLOAT_TOKEN"),
        ]
        for label, text, reason in corrupted:
            bad_path = tmp / "bad.bundle.json"
            bad_path.write_bytes(text.encode())
            bad_pin = digest(bad_path.read_bytes())
            altered = reseal(dict(base, bundle_sha256=bad_pin))
            path.write_text(json.dumps(altered), encoding="ascii")
            got = check(path, bad_path, bad_pin)
            result["mutants"].append({"mutant": label, "expected": ["SCHEMA_REJECT", reason],
                                      "observed": [got["status"], got["code"]], "exit": got["exit"],
                                      "killed": got["status"] == "SCHEMA_REJECT" and got["code"] == reason and got["exit"] == 11})

        # Run the witness CLI with a private, complete snapshot. A traceback is never a kill.
        sharp = tmp / "verify_sharp_inflation.py"
        shutil.copyfile(HERE / sharp.name, sharp)
        folder = tmp / "witnesses"
        shutil.copytree(HERE / "witnesses", folder)
        plan = folder / "plan.json"
        witness = folder / "inverse_e_m3_alpha20_n100.json"
        w = witness.read_text()
        plan_text = plan.read_text()
        dropped = json.loads(plan_text)
        dropped["inverse_e"].pop()
        reordered = json.loads(w)
        for col in reordered["columns"]:
            col.sort()
        trials = [
            (plan, "missing_case", json.dumps(dropped), "plan length"),
            (plan, "duplicate_nested_key", plan_text.replace('"m":3', '"m":3,"m":3', 1), "duplicate key"),
            (plan, "unknown_mean", plan_text.replace('"kind":"harmonic"', '"kind":"unknown"', 1), "mean identity"),
            (witness, "wrong_worlds", w.replace('"n":100', '"n":99'), "witness identity"),
            (witness, "bad_permutation", w.replace('[1,', '[0,', 1) if '[1,' in w else w.replace(',1,', ',0,', 1), "invalid permutation"),
            (witness, "boolean_rank", w.replace(',1,', ',true,', 1), "invalid permutation"),
            (witness, "decimal", w.replace('"K":11', '"K":11.0'), "unsigned integer required"),
            (witness, "exponent", w.replace('"K":11', '"K":1e999999999'), "unsigned integer required"),
            (witness, "NaN", w.replace('"K":11', '"K":NaN'), "unsigned integer required"),
            (witness, "infinity", w.replace('"K":11', '"K":Infinity'), "unsigned integer required"),
            (witness, "nonrejecting_row", json.dumps(reordered), "witness row does not reject"),
        ]
        trials.extend((witness, name, w.replace('"1/20"', json.dumps(x)), "rational syntax")
                      for name,x in (("underscore", "1_1/2"), ("space", "1/ 2"), ("huge_string", "1e999999999")))
        for target, name, text, reason in trials:
            saved = target.read_bytes()
            if saved == text.encode():
                raise RuntimeError("ineffective witness mutant " + name)
            target.write_bytes(text.encode())
            code, stdout, stderr = tool(sharp)
            target.write_bytes(saved)
            got = json.loads(stdout or "{}")
            expected = ["REJECT", "verification failed: " + reason]
            observed = [got.get("status", "EXEC_ERROR"), got.get("reason")]
            result["mutants"].append({"mutant": "witness_" + name, "exit": code, "expected": expected,
                                      "observed": observed, "killed": observed == expected and code == 1 and not stderr})

        # A forged registration together with a certificate that is internally perfect for it.
        forged = json.loads(bundle_path.read_text(encoding="ascii"))
        forged["studies"][0]["subgroups"].pop()
        forged["studies"][0]["universe"] -= 7
        forged["hypotheses"] = [h for h in forged["hypotheses"] if h["id"] != "H3"]
        forged_path, forged_cert = tmp / "forged.bundle.json", tmp / "forged.cert.json"
        forged_path.write_text(json.dumps(forged), encoding="ascii")
        code, _, err = tool("evidence_binder.py", "--bundle", forged_path, "--out", forged_cert)
        if code:
            raise RuntimeError(err[-400:])
        got = check(forged_cert, forged_path, pin)
        result["mutants"].append({"mutant": "registration_forged", "expected": ["SCOPE_OMISSION_REJECT", "BUNDLE_PIN"],
                                  "observed": [got["status"], got["code"]], "exit": got["exit"],
                                  "killed": got["exit"] == 12 and [got["status"], got["code"]] == ["SCOPE_OMISSION_REJECT", "BUNDLE_PIN"]})
        # Limits and crash controls.
        got = check(forged_cert, forged_path, digest(forged_path.read_bytes()))
        result["controls"].append({"control": "forged registration, pin also replaced (documented trust boundary)", "status": got["status"], "code": got["code"]})
        got = check(tmp / "absent.json", bundle_path, pin)
        result["controls"].append({"control": "certificate file missing", "status": got["status"], "code": got["code"]})

    killed = sum(m["killed"] for m in result["mutants"])
    crashes = sum(m["observed"][0] == "EXEC_ERROR" for m in result["mutants"])
    accepted = sum(v["exit"] == 0 and v["status"] == "ACCEPT" and v["matches_shipped"] for v in result["valid"])
    audit = static_audit()
    passed = (accepted == len(result["valid"]) >= 4 and not any(audit["shared_function_bodies"].values()) and killed == len(result["mutants"]) and crashes == 0
              and [c["status"] for c in result["controls"]] == ["ACCEPT", "EXEC_ERROR"] and audit["bare_asserts"] == 0
              and not audit["non_stdlib_imports"] and not audit["checker_names_binder"] and not audit["checker_dynamic_code"]
              and audit["function_bodies_shared_with_binder"] == 0)
    false_accepts = sum(m["observed"][0] in ("ACCEPT", "VERIFIED") for m in result["mutants"])
    result.update(static_audit=audit, summary={"false_accepts": false_accepts, "valid_accepted": f"{accepted}/{len(result['valid'])}", "mutants_killed": f"{killed}/{len(result['mutants'])}",
                                               "crashes_counted_as_kills": 0, "crashes": crashes, "pass": passed})
    text = json.dumps(result, indent=1, sort_keys=True) + "\n"
    if args.out:
        Path(args.out).write_text(text, encoding="ascii")
    else:
        sys.stdout.write(text)
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())

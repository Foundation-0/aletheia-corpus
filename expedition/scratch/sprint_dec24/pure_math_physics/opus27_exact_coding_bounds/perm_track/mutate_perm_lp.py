"""Mutation suite for verify_perm_lp.py: every mutant certificate must be rejected."""

import copy
import json
import os
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CHECKER = os.path.join(HERE, "verify_perm_lp.py")
CERTS = os.path.join(HERE, "certificates")


def frac(o):
    return Fraction(int(o["num"]), int(o["den"]))


def enc(f):
    return {"num": str(f.numerator), "den": str(f.denominator)}


def mutants(c):
    out = []
    b = frac(c["claimed_bound"])
    for eps_den in (10 ** 6, 10 ** 12):
        m = copy.deepcopy(c); m["claimed_bound"] = enc(b - Fraction(1, eps_den)); out.append(("tighten_bound_1e-%d" % len(str(eps_den - 1)), m))
    nontriv = [i for i, e in enumerate(c["multipliers"]) if e["partition"] != [c["n"]] and frac(e["value"]) != 0]
    zero = [i for i, e in enumerate(c["multipliers"]) if frac(e["value"]) == 0]
    if nontriv:
        i = nontriv[0]
        m = copy.deepcopy(c); m["multipliers"][i]["value"] = enc(frac(c["multipliers"][i]["value"]) + Fraction(1, 10 ** 6)); out.append(("perturb_multiplier", m))
        m = copy.deepcopy(c); m["multipliers"][i]["value"] = enc(-frac(c["multipliers"][i]["value"])); out.append(("flip_sign_multiplier", m))
        m = copy.deepcopy(c); m["multipliers"][i]["value"] = enc(Fraction(0)); m["claimed_bound"] = c["claimed_bound"]; out.append(("zero_multiplier", m))
    if zero:
        m = copy.deepcopy(c); m["multipliers"][zero[0]]["value"] = enc(Fraction(-1, 10 ** 9)); out.append(("negative_tiny_multiplier", m))
    m = copy.deepcopy(c); del m["multipliers"][-1]; out.append(("drop_partition", m))
    m = copy.deepcopy(c); m["multipliers"].append(copy.deepcopy(c["multipliers"][0])); out.append(("duplicate_partition", m))
    m = copy.deepcopy(c)
    for e in m["multipliers"]:
        if e["partition"] == [c["n"]]:
            e["value"] = enc(Fraction(2))
    out.append(("trivial_multiplier_not_one", m))
    m = copy.deepcopy(c); m["multipliers"][0]["partition"] = m["multipliers"][0]["partition"] + [1]; out.append(("bad_partition", m))
    m = copy.deepcopy(c); m["n"] = str(c["n"]); out.append(("type_n_string", m))
    m = copy.deepcopy(c); m["claimed_bound"] = {"num": int(c["claimed_bound"]["num"]), "den": c["claimed_bound"]["den"]}; out.append(("type_num_int", m))
    m = copy.deepcopy(c); m["claimed_bound"]["den"] = "0"; out.append(("zero_denominator", m))
    m = copy.deepcopy(c); m["status"] = "N1"; out.append(("forge_N1", m))
    m = copy.deepcopy(c); m["scheme"] = "other"; out.append(("wrong_scheme", m))
    m = copy.deepcopy(c); del m["multipliers"]; out.append(("missing_field", m))
    if c["status"] == "N0-reference":
        m = copy.deepcopy(c); m["known_upper_bound"] = (b.numerator // b.denominator) + 1; out.append(("hide_improvement_mislabel", m))
    if "lower_bound_code" in c:
        m = copy.deepcopy(c); m["lower_bound_code"] = c["lower_bound_code"][:-1]; out.append(("drop_codeword", m))
        m = copy.deepcopy(c); m["lower_bound_code"][1] = list(c["lower_bound_code"][0]); out.append(("duplicate_codeword", m))
        w = list(c["lower_bound_code"][0]); w[0], w[1] = w[1], w[0]
        m = copy.deepcopy(c); m["lower_bound_code"][-1] = w; out.append(("violate_distance", m))
        w = list(c["lower_bound_code"][0]); w[0] = w[1]
        m = copy.deepcopy(c); m["lower_bound_code"][-1] = w; out.append(("non_permutation", m))
        m = copy.deepcopy(c); del m["lower_bound_code"]; out.append(("drop_code_tight", m))
    return out


def run(dirpath):
    r = subprocess.run([sys.executable, "-I", "-B", CHECKER, dirpath], capture_output=True, text=True)
    return r.returncode


def main():
    names = sorted(f for f in os.listdir(CERTS) if f.endswith(".json"))
    total = killed = 0
    survivors = []
    with tempfile.TemporaryDirectory() as tmp:
        base = os.path.join(tmp, "c")
        if run(CERTS) != 0:
            print("baseline FAILS; aborting")
            return 1
        for name in names:
            with open(os.path.join(CERTS, name)) as fh:
                c = json.load(fh)
            muts = mutants(c)
            raw_muts = [("float_in_json", None), ("broken_json", None)]
            for label, m in muts + raw_muts:
                shutil.rmtree(base, ignore_errors=True)
                shutil.copytree(CERTS, base)
                target = os.path.join(base, name)
                if label == "float_in_json":
                    with open(target) as fh:
                        txt = fh.read()
                    txt = txt.replace('"d": %d' % c["d"], '"d": %d.0' % c["d"], 1)
                    with open(target, "w") as fh:
                        fh.write(txt)
                elif label == "broken_json":
                    with open(target, "w") as fh:
                        fh.write("{\"id\": ")
                else:
                    with open(target, "w") as fh:
                        json.dump(m, fh)
                total += 1
                if run(base) != 0:
                    killed += 1
                else:
                    survivors.append(name + ":" + label)
    print("mutants=%d killed=%d survivors=%d" % (total, killed, len(survivors)))
    for s in survivors:
        print("SURVIVOR " + s)
    return 0 if not survivors else 1


if __name__ == "__main__":
    sys.exit(main())

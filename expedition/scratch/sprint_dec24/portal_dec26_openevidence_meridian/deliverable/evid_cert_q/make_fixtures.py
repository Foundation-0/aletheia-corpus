#!/usr/bin/env python3
"""Write the synthetic registered bundles used by the tests. No patient data: every count is invented."""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent


def look(name, kind="fisher_greater", subgroup="ALL", weight="1/2", **extra):
    return {"id": name, "kind": kind, "subgroup": subgroup, "weight": weight, **extra}


def rank(name, exceed, draws, weight="1/2", subgroup="ALL"):
    return look(name, "permutation_rank", subgroup, weight, exceed=exceed, draws=draws)


def group(name, treated, control):
    return {"id": name, "treated": list(treated), "control": list(control)}


def study(name, groups):
    return {"id": name, "universe": sum(g["treated"][1] + g["control"][1] for g in groups), "subgroups": groups}


def bundle(alpha, min_support, documents, studies, claims):
    """claims: (id, document, study, sentence shown to the reader, looks)."""
    out = []
    for name, doc, st, words, looks in claims:
        start = documents[doc].index(words)
        out.append({"id": name, "document": doc, "study": st, "span": [start, start + len(words)], "looks": looks})
    return {"schema": "evidcertq.bundle/1", "alpha": alpha, "min_support": min_support,
            "documents": [{"id": k, "text": v} for k, v in documents.items()], "studies": studies, "hypotheses": out}


def clinical():
    documents = {
        "TRIAL-A": "SYNTHETIC. Response was higher with drug A than with placebo. Adults over 65 responded more often on drug A. "
                   "Carriers of the rare variant responded to drug A. Headache was more frequent on drug A.",
        "SCREEN-B": "SYNTHETIC. Knockdown of gene G1 raised the reporter. Knockdown of gene G2 raised the reporter. "
                    "Gene G3 shifted in \"state\" & abundance. Gene G4 changed under stress.",
    }
    studies = [
        study("A", [group("age_18_64", (150, 400), (70, 400)), group("age_65_plus", (60, 180), (25, 180)),
                    group("rare_variant", (3, 4), (1, 3))]),
        study("A_harm", [group("age_18_64", (41, 400), (36, 400)), group("age_65_plus", (18, 180), (16, 180)),
                         group("rare_variant", (0, 4), (0, 3))]),
        study("B", [group("batch_1", (0, 30), (0, 30)), group("batch_2", (0, 30), (0, 30))]),
    ]
    claims = [
        ("H1", "TRIAL-A", "A", "Response was higher with drug A than with placebo", [look("primary"), rank("rerandomized", 0, 99999)]),
        ("H2", "TRIAL-A", "A", "Adults over 65 responded more often on drug A", [look("primary", subgroup="age_65_plus", weight="1")]),
        ("H3", "TRIAL-A", "A", "Carriers of the rare variant responded to drug A", [look("primary", subgroup="rare_variant", weight="1")]),
        ("H4", "TRIAL-A", "A_harm", "Headache was more frequent on drug A", [look("primary"), rank("rerandomized", 27113, 99999)]),
        ("H5", "SCREEN-B", "B", "Knockdown of gene G1 raised the reporter",
         [rank("thin_1", 0, 99999, "1/4"), rank("thin_2", 2, 99999, "1/4"), rank("thin_3", 0, 99999, "1/4"), rank("thin_4", 11, 99999, "1/4")]),
        # Inverting E on the mean would print p < 0.05 here. The any-dependence bound does not.
        ("H6", "SCREEN-B", "B", "Knockdown of gene G2 raised the reporter", [rank("thin_1", 1, 99), rank("thin_2", 7, 99)]),
        ("H7", "SCREEN-B", "B", 'Gene G3 shifted in "state" & abundance', [rank("thin_1", 99, 99), rank("thin_2", 40, 99)]),
        ("H8", "SCREEN-B", "B", "Gene G4 changed under stress", [look("primary"), rank("thin_1", 0, 99999)]),
    ]
    return bundle("1/20", 20, documents, studies, claims)


def small(alpha, exceed, draws):
    doc = {"D": "SYNTHETIC. Marker M rose \u2265 2\u00d7 in cohort \u03b2 <pilot>."}
    st = [study("S", [group("site_1", (9, 20), (1, 20)), group("site_2", (8, 20), (2, 20))])]
    return bundle(alpha, 5, doc, st, [("H1", "D", "S", "Marker M rose \u2265 2\u00d7 in cohort \u03b2 <pilot>",
                                       [look("primary", weight="2/3"), rank("perm", exceed, draws, "1/3")])])


BUNDLES = {"clinical": clinical, "one_strict": lambda: small("1/100", 0, 9999), "one_null": lambda: small("1/20", 9999, 9999),
           "one_loose": lambda: small("1/2", 3, 999)}


def main():
    out = HERE / "fixtures"
    out.mkdir(exist_ok=True)
    for name, make in BUNDLES.items():
        (out / f"{name}.bundle.json").write_text(json.dumps(make(), indent=1, sort_keys=True) + "\n", encoding="ascii")
    return 0


if __name__ == "__main__":
    sys.exit(main())

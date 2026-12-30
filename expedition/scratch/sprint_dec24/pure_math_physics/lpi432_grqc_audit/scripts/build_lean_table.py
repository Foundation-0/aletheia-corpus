#!/usr/bin/env python3
"""Assemble LEAN_AUDIT_TABLE.json from the audit artefacts (all produced in this audit):
  lean_scan_raw.json              mechanical scan (scripts/scan_lean.py)
  meta/lean_delta_886c_to_c49d.json, meta/lean_delta_diffstat.json   Dec-5 -> Dec-30 delta
  lean_build/AXIOMS_PER_THEOREM.tsv, lean_build/BUILD_RECEIPT.json   compile + kernel axiom audit
  meta/glennie_lean_classification.json                            lead classification (Glennie file)
  agent_reports/paper6_nonglennie_lean_audit.json                  per-decl classes (other 06 files)
  agent_reports/old_files_delta_audit.json                         per-decl classes (changed decls)
Usage: python3 -I -B scripts/build_lean_table.py <audit_dir>
"""
import collections
import json
import os
import sys

D = sys.argv[1]


def J(p):
    with open(os.path.join(D, p), encoding="utf-8") as fh:
        return json.load(fh)


scan = J("lean_scan_raw.json")
delta = J("meta/lean_delta_886c_to_c49d.json")
diffstat = J("meta/lean_delta_diffstat.json")
receipt = J("lean_build/BUILD_RECEIPT.json")
glennie = J("meta/glennie_lean_classification.json")
p6 = J("agent_reports/paper6_nonglennie_lean_audit.json")
old = J("agent_reports/old_files_delta_audit.json")

ax_by_mod = collections.defaultdict(collections.Counter)
with open(os.path.join(D, "lean_build/AXIOMS_PER_THEOREM.tsv"), encoding="utf-8") as fh:
    for line in fh:
        mod, kind, name, axs = line.rstrip("\n").split("|")
        ax_by_mod[mod][axs or "(none)"] += 1

ds_by_new = {r["new"]: r for r in diffstat}
p6_by_file = collections.defaultdict(collections.Counter)
for r in p6:
    p6_by_file[r["file"]][r["class"]] += 1
old_by_file = collections.defaultdict(list)
for r in old:
    old_by_file[r["file"]].append(r)

rows = []
for f in scan["files"]:
    path = f["path"]
    # module name from path
    rel = path.split("/lean/", 1)[1][:-5]
    mod = rel.replace("/", ".")
    status = "added_new_paper_VI" if path.startswith("06_") else (
        "content_modified" if path in delta["changed"] else (
            "renamed" if path in ds_by_new else ("unchanged" if path in delta["unchanged"] else "renamed_or_new")))
    ds = ds_by_new.get(path)
    if ds and status == "renamed" and (ds["namespace_normalised_added"] > 0 or ds["namespace_normalised_removed"] > 0):
        status = "renamed_and_modified"
    if path in delta["changed"]:
        dsc = next((r for r in diffstat if r["new"] == path), None)
        ds = dsc or ds
    is_umbrella = f["lines"] <= 15 and not f["decl_counts"]
    axc = dict(ax_by_mod.get(mod, {}))
    kw = {k: v for k, v in f["keyword_counts_code_only"].items() if v}
    row = {
        "path": path, "module": mod, "paper": f["paper"], "umbrella_import_only": is_umbrella,
        "git_blob_sha1": f["git_blob_sha1_actual"], "sha_verified": f["sha_match"],
        "lines": f["lines"], "decl_counts": f["decl_counts"],
        "trust_keywords_code_only": kw,
        "axiom_sorry_admit_opaque_native_decide_unsafe": sum(f["keyword_counts_code_only"][k] for k in ("axiom", "sorry", "admit", "opaque", "native_decide", "unsafe")),
        "delta_vs_dec05_886c8872": status,
        "delta_namespace_normalised_added_removed": [ds["namespace_normalised_added"], ds["namespace_normalised_removed"]] if ds else None,
        "compiled_lean_4_36_0_mathlib_fc4f59e5": True,
        "kernel_axiom_footprints_public_theorems": axc if not is_umbrella else "n/a (umbrella)",
        "heuristic_vacuity_flags": {"True_conclusion": f["vacuous_True_conclusion"],
                                    "hypothesis_restated_as_conclusion": f["hypothesis_restated_as_conclusion"]},
    }
    base = os.path.basename(path)
    blobname = path.replace("/", "_")
    if path.endswith("GlennieQutritProtocol.lean"):
        row["semantic_classification"] = {"source": "lead", "theorem_classes": glennie["counts"],
                                          "per_theorem": [{k: t[k] for k in ("decl", "line", "class", "gap")} for t in glennie["theorems"]]}
    elif blobname in p6_by_file:
        row["semantic_classification"] = {"source": "subagent (paper6_nonglennie_lean_audit.json)",
                                          "decl_classes_G_A_C_T": dict(p6_by_file[blobname])}
    elif path in old_by_file:
        row["semantic_classification"] = {"source": "subagent (old_files_delta_audit.json), changed decls only",
                                          "changed_decl_classes": dict(collections.Counter(r["class"] for r in old_by_file[path])),
                                          "changed_decls": [{k: r.get(k) for k in ("decl_name", "line_new", "change", "class", "gap")} for r in old_by_file[path]]}
    elif not is_umbrella:
        dd = row["delta_namespace_normalised_added_removed"]
        row["semantic_classification"] = {"source": "not re-classified (per brief): delta vs Dec-5 limited to namespace/path rename and/or docstring-level edits"
                                          + ("" if not dd else " (namespace-normalised +%d/-%d lines)" % tuple(dd))}
    rows.append(row)

summary = {
    "repo": "lukehutch/gr-qc", "commit": "c49d9242af046267a0103ba405f46582332a1f7e", "license": None,
    "baseline": "886c8872a49253cd9d1da36baed13f50fabeaf40 (Dec 5, 34 .lean)",
    "n_files": len(rows), "n_sha_verified": sum(r["sha_verified"] for r in rows),
    "n_umbrella": sum(r["umbrella_import_only"] for r in rows),
    "total_lines": sum(r["lines"] for r in rows),
    "delta_status_counts": dict(collections.Counter(r["delta_vs_dec05_886c8872"] for r in rows)),
    "trust_keyword_totals_code_only": scan["summary"]["keyword_totals_code_only"],
    "decl_totals": scan["summary"]["decl_totals"],
    "compile": {k: v["build_completed_successfully"] for k, v in receipt["packages"].items()},
    "kernel_axiom_audit": {k: receipt["axiom_audit"][k] for k in ("n_public_theorems", "n_modules", "axiom_footprints", "any_sorryAx", "any_ofReduceBool", "any_nonstandard_axiom")},
    "semantic_class_legend": {"G": "genuine nontrivial maths proved from Mathlib/core", "A": "true arithmetic/algebra; physics only in name/docstring",
                              "C": "conditional: substantive claim enters as hypothesis/structure field", "T": "tautological/definitional/near-vacuous"},
}
with open(os.path.join(D, "LEAN_AUDIT_TABLE.json"), "w", encoding="utf-8") as fh:
    json.dump({"summary": summary, "files": rows}, fh, indent=1, ensure_ascii=False)
print(json.dumps(summary, indent=1))

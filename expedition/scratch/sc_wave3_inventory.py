#!/usr/bin/env python3
"""Read-only inventory of 1337isnot1337/solved-conjectures Wave 3 delta since Portal 597."""
import json
import os
import re
import subprocess
from collections import defaultdict

REPO = "[REDACTED_SECRET:unix_home_path]/Projects/portal-solved-conjectures"
BASE_MAIN = "91afc9d1"
HEAD_MAIN = "origin/main"
BASE_RES = "49aeaa03"
HEAD_RES = "origin/research"


def git(*args):
    res = subprocess.run(
        ["git", "-C", REPO, *args],
        capture_output=True,
        text=True,
        check=True,
    )
    return res.stdout


def git_show(ref_path):
    res = subprocess.run(
        ["git", "-C", REPO, "show", ref_path],
        capture_output=True,
        text=True,
        errors="replace",
    )
    if res.returncode != 0:
        return ""
    return res.stdout


def main():
    diff_raw = git("diff", "--name-status", f"{BASE_MAIN}..{HEAD_MAIN}")
    old_dirs = set(git("ls-tree", "--name-only", BASE_MAIN, "results/").splitlines())
    new_dirs = set(git("ls-tree", "--name-only", HEAD_MAIN, "results/").splitlines())
    brand_new_dirs = sorted(new_dirs - old_dirs)

    by_pkg = defaultdict(list)
    lean_files = []
    docs_research = defaultdict(list)

    for line in diff_raw.splitlines():
        if not line.strip():
            continue
        parts = line.split("\t")
        status = parts[0]
        path = parts[-1]
        if path.startswith("results/"):
            pkg = "/".join(path.split("/")[:2])
            by_pkg[pkg].append((status, path))
        elif path.startswith("docs/research-results/"):
            sp = path.split("/")
            pkg = "/".join(sp[:3]) if len(sp) >= 3 else "docs/research-results"
            docs_research[pkg].append((status, path))
        if path.endswith(".lean"):
            lean_files.append((status, path))

    # Classify modified existing results: substantive vs credit-only
    substantive_existing = {}
    credit_only_existing = []
    for pkg, files in sorted(by_pkg.items()):
        if pkg in brand_new_dirs:
            continue
        # Check if any file was Added or has >10 changed lines
        added = [p for st, p in files if st == "A"]
        numstat = git("diff", "--numstat", f"{BASE_MAIN}..{HEAD_MAIN}", "--", pkg)
        tot_add, tot_del = 0, 0
        for nl in numstat.splitlines():
            p = nl.split("\t")
            if p[0].isdigit():
                tot_add += int(p[0])
            if p[1].isdigit():
                tot_del += int(p[1])
        if added or tot_add > 25:
            substantive_existing[pkg] = {
                "files": len(files),
                "added": len(added),
                "lines_add": tot_add,
                "lines_del": tot_del,
                "paths": [p for _, p in files],
            }
        else:
            credit_only_existing.append((pkg, len(files), tot_add, tot_del))

    # Extract summary of each brand-new result dir + substantive existing + docs/research-results
    def inspect_pkg(pkg, file_list, is_new):
        readme_candidates = [
            f"{pkg}/README.md",
            f"{pkg}/RESULT.md",
            f"{pkg}/PROOF.md",
        ]
        readme = ""
        readme_path = ""
        for cand in readme_candidates:
            txt = git_show(f"{HEAD_MAIN}:{cand}")
            if txt:
                readme = txt
                readme_path = cand
                break
        if not readme:
            # pick first .md
            mds = [p for _, p in file_list if p.endswith(".md")]
            if mds:
                readme_path = mds[0]
                readme = git_show(f"{HEAD_MAIN}:{readme_path}")

        lines = [l.strip() for l in readme.splitlines() if l.strip()]
        title = lines[0] if lines else ""
        # grab first 4 non-heading, non-table summary lines
        excerpt = []
        for l in lines[1:35]:
            if l.startswith("|") or l.startswith("---"):
                continue
            excerpt.append(l)
            if len(" ".join(excerpt)) > 360:
                break

        exts = defaultdict(int)
        py_files = []
        c_files = []
        md_files = []
        lean_in_pkg = []
        bare_asserts = []
        for st, p in file_list:
            ext = os.path.splitext(p)[1].lower()
            exts[ext] += 1
            if ext == ".py":
                py_files.append(p)
                code = git_show(f"{HEAD_MAIN}:{p}")
                acnt = len(re.findall(r"(?m)^\s*assert\b", code))
                if acnt:
                    bare_asserts.append((p, acnt))
            elif ext in (".c", ".cpp", ".cc", ".rs"):
                c_files.append(p)
            elif ext == ".md":
                md_files.append(p)
            elif ext == ".lean":
                lean_in_pkg.append(p)

        return {
            "pkg": pkg,
            "is_new": is_new,
            "file_count": len(file_list),
            "exts": dict(exts),
            "title": title[:160],
            "excerpt": " ".join(excerpt)[:420],
            "py_files": py_files,
            "c_files": c_files,
            "lean_files": lean_in_pkg,
            "bare_asserts": bare_asserts,
            "md_files": [os.path.basename(m) for m in md_files[:10]],
        }

    new_records = [inspect_pkg(pkg, by_pkg[pkg], True) for pkg in brand_new_dirs]
    sub_records = []
    for pkg, info in sorted(substantive_existing.items()):
        rec = inspect_pkg(pkg, by_pkg[pkg], False)
        rec["lines_add"] = info["lines_add"]
        rec["lines_del"] = info["lines_del"]
        rec["added_count"] = info["added"]
        sub_records.append(rec)

    doc_records = []
    for pkg, files in sorted(docs_research.items()):
        if pkg == "docs/research-results":
            continue
        doc_records.append(inspect_pkg(pkg, files, False))

    # Audit all new/modified Lean files on main
    lean_audit = []
    for st, path in sorted(lean_files):
        txt = git_show(f"{HEAD_MAIN}:{path}")
        sorries = len(re.findall(r"\bsorry\b", txt))
        axioms = re.findall(r"(?m)^\s*axiom\s+(\S+)", txt)
        native_dec = len(re.findall(r"\bnative_decide\b", txt))
        unsafe_cnt = len(re.findall(r"\bunsafe\b|\bimplemented_by\b|\bpartial\s+def\b", txt))
        thms = len(re.findall(r"(?m)^\s*(?:private\s+)?(?:theorem|lemma)\s+", txt))
        imports = re.findall(r"(?m)^\s*import\s+(\S+)", txt)
        lean_audit.append({
            "status": st,
            "path": path,
            "lines": len(txt.splitlines()),
            "theorems_lemmas": thms,
            "sorry_tokens": sorries,
            "axioms": axioms,
            "native_decide": native_dec,
            "unsafe_or_partial": unsafe_cnt,
            "imports_sample": imports[:6],
        })

    # Audit open review/* branches
    branches = [
        b.strip()
        for b in git("branch", "-r", "--format=%(refname:short)").splitlines()
        if b.strip().startswith("origin/review/")
    ]
    open_branch_records = []
    for br in sorted(branches):
        stat = git("diff", "--name-status", f"{HEAD_MAIN}...{br}").splitlines()
        files = [l.split("\t")[-1] for l in stat if l.strip()]
        log_subj = git("log", "-n", "1", "--format=%h %ad %s", "--date=short", br).strip()
        # grab first added md file excerpt
        added_mds = [l.split("\t")[-1] for l in stat if l.startswith("A\t") and l.endswith(".md")]
        excerpt = ""
        if added_mds:
            txt = git_show(f"{br}:{added_mds[0]}")
            lines = [x.strip() for x in txt.splitlines() if x.strip()][:12]
            excerpt = " | ".join(lines)[:320]
        open_branch_records.append({
            "branch": br,
            "head": log_subj,
            "changed_files": len(files),
            "sample_files": files[:6],
            "excerpt": excerpt,
        })

    out = {
        "base_main": BASE_MAIN,
        "head_main": git("rev-parse", HEAD_MAIN).strip(),
        "base_research": BASE_RES,
        "head_research": git("rev-parse", HEAD_RES).strip(),
        "counts": {
            "brand_new_results": len(new_records),
            "substantive_existing_results": len(sub_records),
            "credit_only_existing_results": len(credit_only_existing),
            "docs_research_results": len(doc_records),
            "lean_files_touched": len(lean_audit),
            "open_review_branches": len(open_branch_records),
        },
        "brand_new_results": new_records,
        "substantive_existing_results": sub_records,
        "docs_research_results": doc_records,
        "lean_audit": lean_audit,
        "open_review_branches": open_branch_records,
    }
    out_path = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sc_wave3_manifest.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print(f"Wrote {out_path}")
    print("COUNTS:", json.dumps(out["counts"]))
    print("\n=== LEAN AUDIT SUMMARY ===")
    for la in lean_audit:
        if la["sorry_tokens"] or la["axioms"] or la["native_decide"] or la["unsafe_or_partial"]:
            print("FLAG:", la)
    print(f"Total Lean files audited: {len(lean_audit)}, total thms/lemmas: {sum(x['theorems_lemmas'] for x in lean_audit)}")
    print("\n=== BARE ASSERTS IN NEW/MOD PY VERIFIERS ===")
    ba_tot = 0
    for rec in new_records + sub_records + doc_records:
        for p, cnt in rec["bare_asserts"]:
            ba_tot += cnt
            print(f"  {cnt:3d} asserts: {p}")
    print(f"Total bare asserts across new/mod .py: {ba_tot}")


if __name__ == "__main__":
    main()

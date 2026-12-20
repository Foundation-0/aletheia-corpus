#!/usr/bin/env python3
"""Pass 2a: CI check + summary comments + re-request reviews for the 24 ALREADY_ADDRESSED PRs."""
import json, subprocess

REPO = "Foundation-0/math0"

# number: (reviewer, fix_shas, comment)
PLAN = {
276: ("orda-aska", "0d179f4d0e",
 "Re-review requested. Fix commit `0d179f4d0e` adds the path-filtered CI workflow `even-row-bipartite-ramsey-multiplicity-ci.yml` replaying the Lean build, axiom audit, leanchecker and the three Python verifier modes via `check.sh`, plus the README status line and refreshed manifest hashes — addressing the blocking \"no CI\" item and the status-line note. CI is green at head `0d179f4d`."),
275: ("orda-aska", "c8d8f89f6a",
 "Re-review requested. Fix commit `c8d8f89f6a` adds the study CI workflow, the README status label and references, corrects the O2 wording (Schoenberg negative type is noted as true but not a conjunct of `obs2_krein_indefinite_certificate`), makes the `verify.py` module-2 checks meaningful, and adds the count and \"no single scalar collapse\" interpretation caveats (review items 1-6). CI is green at head `ee1f6998`."),
273: ("orda-aska", "33843975b0",
 "Re-review requested. Fix commit `33843975b0` adds the CI workflow, a status line, a lineage/references section (byte-identical overlap with open #263, the 2D counterpart #208, Girard-Plagne arXiv:2610.16562), narrows the unsupported claims (items 5-6: table-vs-closed-form comparison only; `D^(5)` lower bound only, equality not claimed), and fixes the `verify.py` docstring and `replay.sh`. CI is green at head `33843975`."),
272: ("orda-aska", "ce02294d87",
 "Re-review requested. Fix commit `ce02294d87` adds the CI workflow, the status label, cross-references to open #251/#274/#262, a references section, and the non-blocking fixes (`p ∤ a0` hypothesis stated explicitly; dyadic μ triples vs D triples clarified). CI is green at head `ce02294d`."),
268: ("orda-aska", "65a31a73bf",
 "Re-review requested. Fix commit `65a31a73bf` adds the CI workflow, relabels the Chebyshev/elliptic-duplication/binomial-block cutoffs as conditional templates over a supplied `BelyiSyzygyCert`, cites predecessor PRs #214 and #210 with explicit caveats, adds the status label and upstream-validity caveat, and makes `scripts/check-package.sh` strict. CI is green at head `91cd169a`."),
241: ("zero-aska", "6241b53be3",
 "Re-review requested. Fix commit `6241b53be3` vendors the five missing sibling modules, pins `lean-toolchain`/`lakefile.toml`/`lake-manifest.json` (Lean 4.36.0, Mathlib v4.36.0, abc-lean `6b1a33c`), removes the unproved \"kernel-verified lower bound\" claim, corrects the abc-lean-alone dependency claim, fixes the nonexistent theorem names and the 3/2^k → 5/2^k flattening figure, and updates NOTICE. Caveat (also stated in the README): the vendored build has not been executed since the wiring was added, so the compile/axiom claims are labelled unreproduced-until-run; the pinned replay commands are in the README. CI is green at head `1c621d65`."),
238: ("zero-aska", "22acf928f9",
 "Re-review requested. Fix commit `22acf928f9` moves the study under `studies/`, pins `lean-toolchain` to `leanprover/lean4:v4.36.0`, and adds `CheckAxioms.lean`, `axioms_audit.txt`, `SHA256SUMS` and `lakefile.toml` — addressing all three blocking items (root placement, toolchain pin, reproducible axiom audit). CI is green at head `22acf928`."),
237: ("zero-aska", "80d93140af",
 "Re-review requested. Fix commit `80d93140af` moves the study under `studies/`, pins `lean-toolchain` to `leanprover/lean4:v4.36.0`, and adds `CheckAxioms.lean`, `axioms_audit.txt`, `SHA256SUMS` and `lakefile.toml` — addressing the blocking item (root placement + unpinned toolchain + non-reproducible audit). CI is green at head `80d93140`."),
236: ("zero-aska", "a3e2647f44",
 "Re-review requested. Fix commit `a3e2647f44` moves the study under `studies/`, pins `lean-toolchain` to `leanprover/lean4:v4.36.0`, and adds `CheckAxioms.lean`, `axioms_audit.txt`, `SHA256SUMS` and `lakefile.toml` — addressing all three blocking items. CI is green at head `a3e2647f`."),
235: ("zero-aska", "5f2b9ee623",
 "Re-review requested. Fix commit `5f2b9ee623` moves the study under `studies/`, pins `lean-toolchain` to `leanprover/lean4:v4.36.0`, and adds `CheckAxioms.lean`, `axioms_audit.txt`, `SHA256SUMS` and `lakefile.toml` — addressing all three blocking items. CI is green at head `5f2b9ee6`."),
224: ("zero-aska", "175dd64ea8",
 "Re-review requested. Fix commit `175dd64ea8` vendors the nine missing modules, pins `lakefile.toml`/`lake-manifest.json`/`lean-toolchain`/`SHA256SUMS`, narrows the \"unconditional/settlement\" wording to abc-lean-relative results, and adds `CheckAxioms.lean` plus runnable replay commands. Caveat (stated in the README): `lake-manifest.json` was derived by hand from `studies/abc-erdos-closures` (same pins) and the build has not been re-run since vendoring. CI is green at head `993f678c`."),
220: ("zero-aska", "f422ddd1a8",
 "Re-review requested. Fix commit `f422ddd1a8` adds `lean-toolchain` (`leanprover/lean4:v4.36.0`), `CheckAxioms.lean`, `axioms_audit.txt`, `lakefile.toml` and refreshed `SHA256SUMS` — addressing the blocking item. CI is green at head `f422ddd1`."),
217: ("zero-aska", "9d64c36df1, b48c65f937",
 "Re-review requested. Fix commits `9d64c36df1` and `b48c65f937` restate the development honestly: the vertex-count/pole-threshold theorems are renamed `*_arith` and documented as purely arithmetic equivalences, the graph-level results are marked oracle-checked in the README, and a real `axioms_audit.txt` from a Lean 4.36.0 run is committed. CI is green at head `b48c65f9`."),
210: ("orda-aska", "bf062ec0d5",
 "Re-review requested. Fix commit `bf062ec0d5` adds the CI workflow, relabels the Erdős-named rows as model bookkeeping, marks the Chebyshev/elliptic `Q > 1` entries conditional on an unformalised saving hypothesis, adds the status label and cross-references to existing studies, and commits the axiom audit and expected oracle output. CI is green at head `bf062ec0`."),
209: ("orda-aska", "edd53d34ab",
 "Re-review requested. Fix commit `edd53d34ab` adds the CI workflow and axiom-audit artifacts, removes the unsourced priority claims and credits the classical Krein material, replaces the oracle's vacuous checks with real mutation controls, removes the non-conforming `HEADLINER_ENTRIES.json`, and fixes the bipartition count. CI is green at head `edd53d34`."),
208: ("orda-aska", "ea6a403997, 3b33d9097c",
 "Re-review requested. Fix commits `ea6a403997` and `3b33d9097c` add the CI workflow, the status label, real negative controls in the oracle, an honest \"what the oracle does and does not check\" section, the root README index entry, and remove the stray `HEADLINER_ENTRY.json`. CI is green at head `3b33d909`."),
207: ("orda-aska", "67eb8fc03f, f5b3ba04a1",
 "Re-review requested. Fix commits `67eb8fc03f` and `f5b3ba04a1` drop the deleted Zenodo source comparison (recording its removal), add the CI workflow and axiom audit, cover and label the prime-extension claim in the verifier, add the status label and root index entry, and replace the float power in `is_prime` with `math.isqrt` (SHA256SUMS regenerated). CI is green at head `f5b3ba04`."),
206: ("orda-aska", "6c7bdb201b",
 "Re-review requested. Fix commit `6c7bdb201b` adds the CI workflow, `VerifyAxioms.lean` + axiom audit log, labels the balanced-refinement argument conditional/unrefereed, adds the direct graphon cross-check script, defines the previously dangling citation keys with links, adds the status label and root index entry, and notes that stationary-point uniqueness is not proved. CI is green at head `6c7bdb20`."),
205: ("orda-aska", "7152c21c29",
 "Re-review requested. Fix commit `7152c21c29` adds the CI workflow (Python 3.10/3.12/3.13), `VerifyAxioms.lean` + axiom audit log, scopes the transversal-family and general-(s,q) claims to exactly what is checked, adds the status label, cites arXiv:2410.22607 by title, and adds the root index entry. CI is green at head `7152c21c`."),
204: ("orda-aska", "d050b8c35e",
 "Re-review requested. Fix commit `d050b8c35e` adds the CI workflow, `VerifyAxioms.lean` + axiom audit log + `warningAsError`, restates the geometry lemma in squared form (no irrational distance required), adds a genuine 1+3 family and mutation controls to the oracle, adds the status label, references and root index entry, and regenerates SHA256SUMS. CI is green at head `d050b8c3`."),
203: ("orda-aska", "c1d7e747bc",
 "Re-review requested. Fix commit `c1d7e747bc` fixes the false sub-3r chain in the README and `TiltedSharp.lean` docstring (the bound is `(8/3)r + 17/3`), relabels CAT(0) as the custom `CatZeroCone` axiom class with an explicit scope note, re-labels the Python file as a cross-check, and adds CI, the root index entry and SHA256SUMS. CI is green at head `c1d7e747`."),
202: ("orda-aska", "ad95f90811",
 "Re-review requested. Fix commit `ad95f90811` completes the `#print axioms` coverage (`AffineExpansion`, `AffineRefinement`) with `check_axioms.py`, adds an honest status/scope section (Lean not built in CI; upstream-dependence caveat), narrows the sharpness and \"beats\" claims, and adds the oracle CI workflow. CI is green at head `ad95f908`."),
201: ("orda-aska", "7c61baa931",
 "Re-review requested. Fix commit `7c61baa931` makes the oracle's checks capable of failing, narrows the claims (step-16 `strict` slope, step-32 comparison range, unused import), pins the abc-improved dependency to #199's merged commit `e9e3b1fa`, and adds the CI workflow. CI is green at head `7c61baa9`."),
198: ("abu-aska", "4dee74a46e",
 "Re-review requested. Fix commit `4dee74a46e` rewords \"sharp\" to \"necessary\" bound and narrows the tail/verifier claims, and adds a study-local Lake package (`lean-toolchain` v4.36.0, pinned Mathlib, manifest, `Audit.lean`) plus a CI workflow that builds the file and audits axioms. CI is green at head `fd8743ec`."),
}

def sh(cmd):
    r = subprocess.run(cmd, capture_output=True, text=True)
    return r.returncode, r.stdout, r.stderr

# 1) CI check at head for each PR
data = json.load(open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_cr_audit26_raw.json"))
heads = {e["number"]: e["head_sha"] for e in data}
print("== CI status at head ==")
for n in PLAN:
    rc, out, err = sh(["gh","api",f"repos/{REPO}/commits/{heads[n]}/check-runs","--jq",".check_runs[] | .name + \":\" + (.conclusion // \"pending\")"])
    if rc != 0:
        print(f"#{n}: check-runs fetch failed: {err.strip()[:100]}"); continue
    lines = [l for l in out.splitlines() if l.strip()]
    bad = [l for l in lines if not l.endswith(":success")]
    print(f"#{n}: {len(lines)} checks, non-success: {bad if bad else 'none'}")

# 2) Post comments + 3) re-request review
print("== posting comments + review requests ==")
for n, (reviewer, shas, body) in PLAN.items():
    rc, out, err = sh(["gh","api","repos/{}/issues/{}/comments".format(REPO,n),"-f","body="+body])
    print(f"#{n}: comment rc={rc} {err.strip()[:120]}")
    rc2, out2, err2 = sh(["gh","pr","edit",str(n),"--repo",REPO,"--add-reviewer",reviewer])
    print(f"#{n}: add-reviewer {reviewer} rc={rc2} {err2.strip()[:120]}")

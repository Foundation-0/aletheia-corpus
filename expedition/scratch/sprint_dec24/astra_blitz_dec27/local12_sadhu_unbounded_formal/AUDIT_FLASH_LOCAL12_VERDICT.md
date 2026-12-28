# Blinded Pre-PR Adversarial Verification Audit — Verdict Report

- **Deliverable audited (read-only source):** `.../local12_sadhu_unbounded_formal/deliverable/`
- **Audit working copy:** `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local12_sadhu_defect/` (created for the audit, removed completely afterwards)
- **Target PR:** `Foundation-0/math0`, `studies/zarankiewicz-quadratic-defect-classification/`
- **Auditor role:** independent adversarial verifier; no deliverable file was modified. Source `SHA256SUMS` re-verified untouched after all checks (35/35 OK).

## Check 1 — Integrity & Hygiene: PASS

- `sha256sum -c SHA256SUMS`: **35/35 OK** on the source and on the working copy (byte-identical copy confirmed by the same check).
- 0 `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` artifacts in the deliverable.
- 0 `/home/` host paths, 0 secrets/credential patterns, 0 internal tracking tags (`LPI-`, `SOP-`, `LOCAL12`, `sprint_dec24`, `aletheia`), 0 AI model/vendor/CLI names (scanned for claude/anthropic/openai/gpt/chatgpt/mistral/vibe/cursor/copilot/codex/gemini/llama).

## Check 2 — Lean 4.37.1 Fresh Build + Kernel Check: PASS

- Fresh `lake build --wfail` in the copy (`.lake` removed first): **exit 0**, 23 jobs, no warnings.
- Import audit: only `import Init` (Core.lean) plus local `Defect.*` modules; `lake-manifest.json` has zero packages. **0** `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`Mathlib` occurrences.
- `#print axioms` on all **91** named theorems/lemma: every one depends only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`); none on custom axioms.
- `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v Defect` (exact safe invocation, under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`): **exit 0**. No bare `leanchecker` invocation was ever made.

## Check 3 — 3-Mode Python Determinism & AST Audit: PASS

- Both `verify/subsets.py` and `verify/intersections.py` run under `-I -B`, `-I -O -B`, `-I -B -W error`: all exit 0, and stdout is **byte-identical across all 3 modes** for each script (md5-verified).
- The two oracles print different summary lines by design (they check different directions); their substantive claims (216 cases, 202/13/1 tally, 792 five-sets, 42504 octad tests, mutation rejections) were independently reproduced in Check 4, so the oracles agree on the underlying facts.
- AST audit: stdlib-only imports (`collections`, `itertools`, `math`, `pathlib`, `re`); **0** bare `assert`; **0** float literals in both scripts.

## Check 4 — Independent Mathematical & Witness Spot-Check: PASS

A from-scratch verifier was written (zero code reused from `verify/*.py`; own subset-tally matrix model, opposite counting direction). Results:

- **`z(10,25;3,2) = 100`:** witness `early.txt` independently verified (25 columns, 100 ones, every 3-subset of rows in ≤ 1 column). The exclusion (≤ 100) was **independently re-derived** from the report's proof structure: all four branches (large column k≥6; size-5 pivot without disjoint 4/5-column; size-5 pivot with disjoint b∈{4,5} column; all columns ≤4) were re-checked from first principles — every finite (i,j)-inequality on its full domain, my own summation bounds (50/20/10 and 4·C(b,2)+5b(5−b)), and the n=25 endpoint arithmetic — each branch yields E ≤ 100 and the case split is exhaustive. Additionally, a validated-from-scratch hill-climb starting at the 100-one witness (every accepted state re-checked) could not reach 101 in 3000 trials.
- **Infinite family `z(10, 64+36j; 3, 6+3j) = 311+180j`:** witnesses independently verified at **j = 0, 1, 2** (`secondSeed` + j copies of `pent`: column counts 64/100/136, ones 311/491/671, every triple in ≤ 5+3j columns). Hill-climb from the 311-one witness could not reach 312. (The upper-bound side of the family rests on the kernel-verified `secondFamily`/`secondUpper` theorems; see scope note below.)
- **`grid.tsv` tally:** independently rebuilt from `bases.txt` (23) + `lower.txt` (14) + quad/pent closure: **216 rows = 202 exact + 13 failure + 1 open**; every exact row's witness attains prediction = lower = upper; every failure/open row's witness attains its lower bound; the single open row is **(λ=2, c=29)** with lower 141, upper 142, prediction 142; all 23 bases are consumed; no duplicate or missing (λ,q) keys.
- **Witt `S(5,6,12)`:** `witt.txt` independently verified — 132 hexads, all 792 five-subsets covered exactly once (no duplicates), plus the intersection distribution from a fixed hexad matches design theory exactly (N₀=1, N₂=45, N₃=40, N₄=45, derived independently from λᵢ). Stated gap bounds verified arithmetically: predictions 354/326/298/270, Lean bounds 6n+28 = 352/322/292/262 (defects 2/4/6/8), stronger report bounds 6n+19 = 343/313/283/253 giving **minimum defects 11, 13, 15, 17**; the finite inequality `35(k−6) ≤ C(k,4)·⌊(k−4)/3⌋` verified for k = 0..399, and the complement-packing caps (pair ≤ 3, point ≤ 8, ≤ 19 complements) re-derived.
- **Tamper rejection:** altering 1 witness entry (bit-flip in `early.txt`) fails verification in **my** verifier, and both deliverable scripts exit 1 on the tampered copy; truncation, out-of-range masks, duplicated hexads, and tampered base witnesses are all rejected.
- Bonus independent verifications: `octads` (759 octads cover all 42504 five-subsets of 24 points once), `derived` = S(4,5,11) and equals the point-deleted Witt hexads, `sqs8`/`sqs16`/`quad`/`pent`/`three` (three disjoint S(3,4,10)s)/`biplane` (pairwise intersection exactly 2) all verified as exact-index designs; seed family `z(10,52+30i+36j;3,5+i+3j)=252+120i+180j` spot-checked at (i,j) ∈ {(0,0),(1,0),(0,1),(2,1)}.

*Auditor note:* during the audit, an early version of my own search script reported a spurious "counterexample" due to a bug in my incremental count updates; after rewriting the search to re-validate every state from scratch, no counterexample exists. This is recorded here because it is exactly the failure mode this audit exists to catch — in the auditor's own tooling, not in the deliverable.

## Check 5 — Claim-to-Theorem & Scope Honesty Audit: PASS

- Every theorem cited as Lean-proved exists in `lean/` with a matching statement: `earliest`/`first` (z(10,25;3,2)=100), `initialCase` (28→112), `tenUpper`, `envelope`, `exclusion`, `classification`, `family`, `secondUpper`/`secondStart`/`secondFamily`, `quadratic`/`growth`/`atSixteen`/`atSixtyFour`, `wittDesign`/`hexadBound`/`wittCases`, `sqsEight`/`sqsTen`/`sqsSixteen`, `layerFour`/`layerFive`/`start`/`atEnd`.
- **All 216 grid upper bounds are implied by formalized theorems** (computationally verified): 203 rows by `tenUpper` (upper = prediction), 4 λ=1 failures by `envelope`, 6 failures by `exclusion` (n=12λ+1, 3∤λ), 3 failures by `secondUpper` (n=12λ+4, λ≡2 mod 3). The FINDINGS failure table (λ=1: 5,8,11,14,17; λ=2: 32,35 + open 29; λ=4: 71; λ=5: 86,89; λ=7: 125; λ=8: 140,143) matches grid.tsv exactly.
- **Scope boundary is stated honestly:** the sharp `Δ/m² → 2/105` matching construction explicitly cites **Keevash's decomposition theorem (Theorem 1.4) as external input** and states "This argument is outside the Lean development" (REPORT §3); FINDINGS says "The matching construction for sufficiently large r uses Keevash's theorem. Its proof is in the report." The stronger Witt minimum gaps **11, 13, 15, 17** appear only in a separate "Stronger upper bound" column labeled "proved in the report" — distinct from the "Lean upper bound" column (defects 2, 4, 6, 8, formalized in `wittCases`). The higher-strength polynomial bounds likewise state "This argument uses the existence theorem in ordinary mathematics. The general rounding step is formalized." Lean-proved claims are exactly: the original quadratic bound (`quadratic`, r ≥ 2), the Witt bounds (`wittCases`), the exact families (`family`, `secondFamily`, `classification`), and `z(10,25;3,2)=100` (`earliest`). No overclaim found.

## Check 6 — External Prose Gate (apros): PASS

`python3 -I -B .../scripts/verify_apros_gate.py <file> --dupes --strict` on the working copy:

- `README.md`: exit 0 — PASS, 0 failures, 0 warnings
- `FINDINGS.md`: exit 0 — PASS, 0 failures, 0 warnings
- `REPORT.md`: exit 0 — PASS, 0 failures, 0 warnings

## Check 7 — Target PR Repo Readiness: PASS

- Permissions clean: all 36 files mode 644, all directories 755; no executables, no world-writable paths.
- Exact file count: **35 entries in `SHA256SUMS` + `SHA256SUMS` itself = 36 files**; the listed set matches the actual file set exactly (diff empty).
- No collision: `studies/zarankiewicz-quadratic-defect-classification/` does not exist in any of the six local `Foundation-0/math0` clones (working trees and `git log --all` history), returns 404 on the GitHub default branch, and a blob-filtered clone of the remote shows **no commit on any branch** touching that path.
- *Advisory note (not a collision):* the remote already contains three topically related but differently-named studies — `zarankiewicz-13x15-farkas-duals`, `zarankiewicz-sadhu-conj91-disproof`, `zarankiewicz-table4-improvements`. The PR author may want to cross-reference the Sadhu Conjecture 9.1 discussion in `zarankiewicz-sadhu-conj91-disproof` for consistency of narrative.

## Post-audit hygiene

- Source `SHA256SUMS` re-verified after all checks: **35/35 OK, untouched**.
- `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local12_sadhu_defect/` **removed completely**; temporary clone and tamper-test copies also removed.

## Scope of independent verification (honest disclosure)

Witnesses, data tallies, designs, gap arithmetic, the z(10,25;3,2) ≤ 100 exclusion proof structure, and all finite inequality components were verified **independently from scratch**. The general-parameter upper bounds (tenUpper, exclusion, secondUpper, quadratic/growth, wittCases) rest on the Lean proofs, which were independently re-verified at the kernel level via `leanchecker --fresh` (exit 0) plus a full `#print axioms` audit; I did not re-prove those general theorems line-by-line in a second proof assistant. Randomized adversarial searches (validated from scratch) found no counterexample to any claimed exact value.

**VERDICT: PASS (7/7)**

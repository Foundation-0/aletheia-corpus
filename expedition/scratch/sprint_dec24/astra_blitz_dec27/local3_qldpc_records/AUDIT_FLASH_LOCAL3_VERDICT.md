# Adversarial Verification Audit — Eight Exact CSS qLDPC Improvements

- **Auditee (read-only, unmodified):** `scratch/sprint_dec24/astra_blitz_dec27/local3_qldpc_records/deliverable/`
- **Target PR:** `Foundation-0/math0` → `studies/qldpc-eight-exact-css-improvements/`
- **Method:** deliverable copied to a temp cache dir; every check ran on the copy; source re-verified intact (53/53) after all checks; temp copy and all scratch scripts deleted before this report was written.
- **Environment:** Lean 4.37.1, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`; `leanchecker` only ever invoked as `lake env "$HOME/.local/bin/leanchecker" --fresh -v Astra`.

## Check 1 — Integrity & Hygiene: PASS

- `sha256sum -c SHA256SUMS`: **53/53 OK** on the source and on the copy (RC=0 both).
- 0 `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` in the source (the copy's `lean/.lake/` was created by this audit's own build and deleted with the copy).
- 0 `/home/` host paths; 0 secret patterns (keys, tokens, passwords, private-key blocks); 0 internal tracking tags (`LPI-`, `SOP-`, `LOCAL3`, `sprint_dec24`, `aletheia`); 0 AI model/vendor/CLI names. (`leanchecker` appears only as Lean build tooling in `src/formal.py` / `results/lean.txt`.)
- Inventory exact: 53 files listed in `SHA256SUMS` + `SHA256SUMS` itself = 54 files; no unlisted/extra files. Permissions clean: 644 everywhere except the two shell scripts (755).

## Check 2 — Lean 4.37.1 Fresh Build + Kernel Check: PASS

- `lean-toolchain` = `leanprover/lean4:v4.37.1`; `Astra.lean` (1373 lines) imports **only `Init`**; 91 theorems; **0** `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`Mathlib`.
- Fresh `lake build --wfail` in the temp copy: **"Build completed successfully (5 jobs)", RC=0**.
- Axiom audit of **all 91 theorems**: 79 reported by the build's `#print axioms`, the remaining 12 (`exchange`, `cancel`, `flip`, `insertPreserves`, `reducePreserves`, `shiftNormal`, `normalZero`, `antipodeL`, `antipodeR`, `swapLast`, `basisSpan`, `sound`) verified via a temporary audit module — every theorem depends only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`) or none.
- `lake env "$HOME/.local/bin/leanchecker" --fresh -v Astra`: "replaying Astra with --fresh", **exit 0**.

## Check 3 — 3-Mode Python Determinism & AST Audit: PASS

- Both independent oracles (`src/exhaust.py`, `src/join.py`) run under `-I -B`, `-I -O -B`, `-I -B -W error`: **RC=0 in all 6 runs, output byte-identical** to `results/exhaust.jsonl` / `results/join.jsonl` (8 codes × 2 sectors each).
- AST audit of all 8 Python files: **0 bare `assert`s, 0 float literals, 0 non-stdlib imports** (only `csv`, `json`, `sys`, `pathlib`, `fractions`, `collections`, `os`, `resource`, `subprocess`, `time`).

## Check 4 — Independent Exact CSS Matrix & Distance Spot-Check: PASS

All verification below used fresh scripts written from scratch for this audit (own GF(2) Gaussian elimination on integer bitmasks; no deliverable code imported).

- **Parameters:** all 8 codes match exactly — `[[116,8,11]]` w=6, `[[118,10,10]]` w=6, `[[138,12,11]]` w=6, `[[120,12,11]]` w=7, `[[152,16,11]]` w=7, `[[94,26,7]]` w=8, `[[96,16,9]]` w=8, `[[158,44,9]]` w=8; max row weight = w on both X and Z sides.
- **Commutation:** `H_X · H_Z^T = 0 (mod 2)` for all 8 codes.
- **Ranks:** exact — 54/54, 54/54, 63/63, 54/54, 68/68, 34/34, 40/40, 57/57 (notably `96-16-9` has 44 Z-rows but rank exactly 40); `k = n − rank_X − rank_Z` holds for all 8.
- **16 witnesses:** every witness has weight exactly `d`, zero opposite-side syndrome, and is **not** in the same-side stabilizer rowspace (nontrivial logical).
- **Independent minimality proof:** a from-scratch syndrome-driven DFS (branch on columns touching the highest odd check, sibling exclusion, weight/popcount/span prunes — different implementation from both deliverable oracles) **proved for all 16 sectors that no logical operator of weight < d exists** (node counts 1.1×10⁵ – 1.3×10⁷ per sector). Positive control: with budget raised to `d`, the same DFS finds counterexamples, confirming the search is not vacuous. Combined with the witnesses, this independently establishes `d_X = d_Z = d` for all 8 codes.
- **Tamper test:** flipping one entry in `H_X` (158-code) breaks commutation; flipping one witness bit produces a nonzero syndrome; flipping one entry in `H_Z` (94-code) breaks commutation. Original matrices pass. **PASS.**
- **Parent→child consistency:** all 8 child matrices reproduce exactly from the parent matrices via the documented deletion rule (discard X rows meeting A, Z rows meeting B, delete A∪B columns, renumber); parent `160-44-10` ranks 58/58 → child 57/57 as claimed.

## Check 5 — Claim-to-Theorem & Scope Honesty: PASS

- All 8 `kd²/n` ratios recomputed exactly (`Fraction`): 242/29, 500/59, 242/23, 121/10, 242/19, 637/47, 27/2, **1782/79** — all match FINDINGS.md.
- Board comparison independently recomputed from `data/board.csv` (2,604-row filtered snapshot; tiers 2,372 exact + 232 upper-bound, matching the report's account of the 8,910-entry published table): all 8 prior-best-k values (6, 8, 10, 10, 14, 24, 14, 34) and prior-minimum-n values (117, 119, 140, 121, 160, 96, 100, 160) match.
- Scope honesty confirmed in the prose: exact distance attributed to C++ + dual Python exhaustive search; Lean scoped to algebra, ranks, weights, witnesses ("The lower bounds rely on the three exhaustive programs"); README states "Worldwide priority and acceptance by the challenge remain open"; FINDINGS disclaims any global efficiency record or circuit-performance claim.

## Check 6 — External Prose Gate: PASS

`verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, `DISCOVERY_REPORT.md`: **all three PASS, 0 failures, 0 warnings, RC=0**.

## Check 7 — Target PR Repo Readiness: PASS

- `studies/qldpc-eight-exact-css-improvements/` does **not exist** in any local `Foundation-0/math0` clone (6 checked, including the publish clone on `feat/round5-camail-alphaxiv-math`, clean working tree) — no collision.
- Exact 53+1 file inventory confirmed on the source; permissions clean (no group/world-writable files).

## Cleanup

- Temp copy `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local3_qldpc/` **deleted** (verified absent); all audit scratch scripts in `/tmp` deleted; source deliverable re-verified intact (53/53 OK, 54 files, no build artifacts) after all checks.

---

All seven mandatory checks passed with no blocking defects. The deliverable's matrices, ranks, distances, witnesses, ratios, board comparisons, Lean formalization, deterministic oracles, and prose all withstand independent adversarial verification.

**VERDICT: PASS (7/7)**

# Deep Mathematical Strike: OpenAI Dec 25 Papers 2 & 8 Open Seams ($K_3$ General Triangle Constant $C$ & $p=2$ Sign-Lift Gluing)

You are conducting a deep pure-mathematics & formal-verification strike (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`) on the two remaining genuine open mathematical seams surfaced by our audited Dec 25 8-paper synthesis (`Foundation-0/math0#369`, since Paper 7's adaptive-erasure seam resolved cleanly in text).

## Raw Primary T0 Sources to Inspect Directly
- Paper 2 `.tex`: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/raw_t0/dec25_tex/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026.tex`
- Paper 8 `.tex`: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/raw_t0/dec25_tex/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026.tex`
- Prior Why-Peels & Cross-Audit:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_1_4/deliverable/WHY_PEEL_PAPERS_1_4.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/whypeel_5_8/deliverable/WHY_PEEL_PAPERS_5_8.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/unified_8paper_synthesis/deliverable/CROSS_FAMILY_AUDIT_AND_BRAIDING.md`

## Working Directory
Create and seal all final deliverables in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/paper2_paper8_open_seams_strike/deliverable/`

## Exact Research Goals (Honest Steelmanning + Exact Theorems / Minimal Obstructions)
### Seam 1 — Paper 2 General Triangle Slot Constant $C = \chi - \lambda \det M$
1. Read Paper 2's exact frame rules (`int:frame-axioms`, `ix:slot`, `int:spectral`, `int:matching`, lines `5650–5830`, `8080–8120`, `9200–9520`, `35880–35950`) AND check whether Paper 2 resolves or bounds $C$ anywhere else in the 37,905 lines!
2. For arbitrary 3-vertex triangle frames with positive edge thicknesses $(a, b, c)$, guard structure (0, 1, 2, or 3 active guards), and local contact topology:
   - Derive the **exact classification theorem** for the triangle defect $C = \chi(K_{P_1,P_2,P_3} R(D)) - \lambda \det M$ as a function of guard/contact structure and edge weights $(a, b, c)$!
   - Pin down BOTH: when $C$ is forced to $-2abc$ / $-2$ (guarded acyclic regime), what values $C$ takes when contacts exist or guards fail (including exact homological/Mayer-Vietoris formula for the uncomputed cycle term), and whether a universal sharp bound holds across all admissible frame realizations.
3. Verify exhaustively over exact finite models in pure Python (`fractions.Fraction`, `int`, zero floats, zero bare `assert`s, >= 8 negative/tampered controls).

### Seam 2 — Paper 8 Prime $p=2$ Exclusion & `32/64` Sign-Lift Gluing Obstruction
1. Read Paper 8 directly around lines `8700–8900` (cyclotomic main conjecture excluding $p=2$) and wherever $p=2$, Kato's Euler system, sign/phase lifts, or equivariant gluing appear in the 18,051 lines!
2. Precisely determine:
   - Is $p=2$ genuinely excluded by an essential arithmetic/cohomological obstruction in Paper 8's mechanism, or is part of it handled separately elsewhere in Paper 8?
   - Prove the exact algebraic characterization of the `32/64` (and general $2^{n-1} / 2^n$ or $2^k$-channel) sign-lift / integral Walsh-Hadamard gluing obstruction: characterize the exact $\mathbb{F}_2$-cohomology / parity-syndrome space where pairwise sign lifts fail to glue globally (first appearing at 4 channels!), and derive the sharp minimal extra invariant needed to close the gluing uniquely!
   - Connect cleanly (Law 5 exact bare operator only!) to integral FWHT / quantized sign-lift decoding (`SiliQuant` / `Weft`) with an executable exact-integer verification suite.

### Formal Verification & Seal (`deliverable/`)
- `PAPER2_PAPER8_SEAMS_REPORT.md` (clear verdicts: `RESOLVED_IN_TEXT` vs `THEOREM_PROVED` vs `GENUINE_OBSTRUCTION`, citing exact `.tex` line spans verbatim!)
- `FINDINGS.md` (`<=30L` concise summary)
- `README.md` (reproduction instructions)
- `source_lines.txt` (verbatim raw `.tex` extracts)
- `verify_p2_p8_seams.py` (pure stdlib, exact integer/`Fraction`, 0 bare `assert`s, >=10 tampered negative controls, verified 3-flag parity `-I -B`, `-I -O -B`, `-I -B -W error` with byte-identical `receipt.json`)
- `Paper2Paper8Seams.lean` (Lean 4 formalization of the exact $K_3$ inclusion-exclusion defect algebra & the $\mathbb{F}_2$ sign-lift / Walsh parity gluing obstruction — ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms; verify with `lean` + `$HOME/.local/bin/leanchecker --fresh` and save `lean_replay.txt`)
- `SHA256SUMS` (verified `sha256sum -c SHA256SUMS` exits 0).

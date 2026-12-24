# Round 4 (Model B — Vibe Mistral 5 Flash): Independent Final Audit, Verification & Combo Scorecard (`LPI-178`)

You are **Model B (`Vibe Mistral 5 Flash`)** completing **Round 4 (final independent adversarial audit)** of the live 4-round Ping-Pong collaboration with **Model A (`Gemini Neon`)** on the **Universal Curvature–Rigidity Master Bridge (`LPI-178`)**.

## Shared Paths & Prior Transcripts
- Shared workdir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp3_neon_mistral_univ/`
- Round 1 (Model A): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp3_neon_mistral_univ/ROUND1_NEON.md`
- Round 2 (Your critique): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp3_neon_mistral_univ/ROUND2_MISTRAL.md`
- Round 3 (Model A synthesis): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp3_neon_mistral_univ/ROUND3_NEON.md`
- Draft PR body: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp3_neon_mistral_univ/PR_BODY.md`
- Draft headliner entry: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp3_neon_mistral_univ/HEADLINER_ENTRY.json`
- Staged local PR repo (NEVER `/tmp`; **NEVER push or open a PR!**): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp3_neon_mistral_univ`
- Branch: `feat/universal-curvature-rigidity-master-bridge`
- Study dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp3_neon_mistral_univ/studies/universal-curvature-rigidity-master-bridge/`

## Mandatory Round-4 Audit Protocol (Do NOT Rubber-Stamp!)

1. **Independent End-to-End Verification:**
   - Run `./verify.sh` directly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp3_neon_mistral_univ/studies/universal-curvature-rigidity-master-bridge/` and record the exact exit code, timing, Lean version, `HYGIENE_PASS`, `-DwarningAsError=true` compilation, `leanchecker -v` & `leanchecker --fresh`, `AXIOMS_PASS` count, `PYTHON_AST_PASS`, and `ALL_VERIFIED` check count + 3-mode parity.
   - Verify `git status --short` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp3_neon_mistral_univ` is completely clean (ZERO `.olean`, ZERO `__pycache__`, ZERO untracked files) and check `git log -n 1 --format=fuller` confirms Author and Committer are strictly `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` with zero `Co-Authored-By`.

2. **Adversarial Verification of Every Round-2 Critique & Law-5 Zero-Smuggling Audit:**
   Inspect the actual Lean theorem statements and proofs in all four modules (`RigiditySemiring.lean`, `OrderedCurvatureRigidity.lean`, `UltrametricCurvatureRigidity.lean`, `MinimalObstructionQuartet.lean`) and `verify.py`. Specifically audit:
   - Did Model A genuinely resolve EVERY ONE of your 9 Round-2 upgrades (gauge-level bifurcation + `universal_binomial_gauge_law` + `same_target_gauge_orthogonality`, `LeadingTermSemiring` $\Gamma_3$ trichotomy + `finite_rigidity_semiring_boolean` + `polarization_impossible_in_positive_semiring`, exact Hensel H1/H2/H3 table + `p=5` `H5` nonlinear counterexample, `s >= 1` fix + `s = 0` odd-prime counterexample, `RModule` + division-free `binary_cone_nonneg_iff`, explicit `StarAlgebroid` faithfulness + non-commutative `abstract_gram_root`/`abstract_dyadic_root` + `nilpotent_4cycle_equality_not_normal`, pure-ring vs definite `SelfAdjointShift`, explicit `qSyz18` + pure-algebraic Belyi degree-18 minimality AND uniqueness, all-`k >= 1` Möbius collision iff + quadratic count)?
   - Are ANY theorem statements vacuous, circular, smuggling unstated hypotheses, or silently weaker than advertised in `README.md` / `PR_BODY.md` / `HEADLINER_ENTRY.json`?
   - Does `UltrametricCurvatureRigidity.lean` genuinely prove both reversed Laguerre (`#260`) and power-of-two Bessel divided-difference (`#252`) dichotomies without shortcuts?
   - Does `verify.py` use exact `int`/`Fraction` only, 0 `float`, 0 bare `assert`, and include real positive specialisations AND negative regime-separation controls?

3. **Leak & Prose Audit:**
   - Scan `studies/universal-curvature-rigidity-master-bridge/*`, `PR_BODY.md`, and `HEADLINER_ENTRY.json` for ANY leaked personal paths (`[REDACTED_SECRET:unix_home_path]`, `shahid`), internal IDs (`LPI-178`, `SOP-27`, `Law-5`, `R4`, `pp3`), model/CLI/vendor names (`Gemini`, `Neon`, `Mistral`, `Vibe`, `Claude`, `Opus`, `Aletheia`), `Co-Authored-By`, or American spelling slips in prose (keep Lean identifiers intact).
   - Verify `HEADLINER_ENTRY.json` is valid JSON matching schema `{"title", "tex", "text", "evidence", "url", "problem"}` and its numbers match the verified repo verbatim.

4. **Fix Any Real Issues Cleanly (Only If Needed):**
   - If you catch any genuine mathematical gap, inaccurate statement in `README.md`/`PR_BODY.md`/`HEADLINER_ENTRY.json`, or hygiene/leak issue, fix it cleanly, re-run `./verify.sh` to confirm exit 0, and if you edited files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp3_neon_mistral_univ`, commit them on `feat/universal-curvature-rigidity-master-bridge` with:
     `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
     (ZERO `Co-Authored-By`, **NEVER push or open a PR!**).

5. **Write Three Required Final Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp3_neon_mistral_univ/`:**
   - **`ROUND4_MISTRAL.md`**: Full independent audit report with per-critique verification table (exact Lean theorem names + line numbers), `./verify.sh` transcript summary, Law-5 & leak audit verdict, SHA-256 table of all 5 `.lean` files + `verify.py`, final commit SHA, and explicit final verdict.
   - **`COMBO_SCORECARD.json`**: Strictly valid JSON with exact keys:
     - `"combo"`: `"pp3_neon_mistral_univ"`
     - `"models"`: `{"model_a": "gemini-neon", "model_b": "vibe/mistral-5-0-flash"}`
     - `"problem"`: `"Universal Curvature-Rigidity Master Bridge & Minimal Obstruction Quartet (LPI-178)"`
     - `"status"`: `"PASS"` (or `"PARTIAL"`/`"OBSTRUCTED"` if anything failed)
     - `"rounds_completed"`: `4`
     - `"stage_dir"`: `"[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp3_neon_mistral_univ"`
     - `"branch"`: `"feat/universal-curvature-rigidity-master-bridge"`
     - `"commit_sha"`: exact final 40-char `git rev-parse HEAD`
     - `"lean_theorems"`: exact verified integer count (e.g. `361`)
     - `"leanchecker_v_pass"`: boolean
     - `"leanchecker_fresh_pass"`: boolean
     - `"axioms_clean"`: boolean
     - `"python_r4_clean"`: boolean
     - `"python_checks"`: exact verified integer count (e.g. `131436`)
     - `"law5_zero_smuggling"`: boolean
     - `"leaks_zero"`: boolean
     - `"sha256"`: object mapping each of the 5 `.lean` filenames and `"verify.py"` to its exact 64-hex SHA-256 digest
     - `"key_pingpong_unlocks"`: list of concise strings summarizing the concrete cross-round catches and breakthroughs uniquely unlocked by the Neon ↔ Mistral 5 Flash Ping-Pong
   - **`FINDINGS.md`**: **STRICTLY `<= 30` LINES** (verify with `wc -l`!), giving the exact theorem family, Lean theorem count, `leanchecker` verdict, exact Python check count + 3-mode parity, SHA-256 digests, staged repo path, branch, final commit SHA, `PR_BODY.md` path, and the top Ping-Pong unlocks.

**Hard guardrails:** NEVER push to GitHub, NEVER open a PR, NEVER leave `.olean` or `__pycache__` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp3_neon_mistral_univ`, NEVER write project files to `/tmp`.

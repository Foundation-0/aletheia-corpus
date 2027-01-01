You are a PR Packaging & Publication Worker (`rote_packaging` — Aletheia SOP-11b/14/24).
Task: Open a clean, folder-first public PR on `Foundation-0/math0` shipping the verified standalone Lean 4.37.1 formalisation and audit of Roy D. Herbert's Zenodo 25838980 benchmark (*Continuity and the Birch-Swinnerton-Dyer Problem*, 31 December 2026) for the congruent-number elliptic curve `E_5: y^2 = x^3 - 25x`.

Source artifacts (DO NOT modify these originals):
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/
    - HerbertBSDBenchmarkE5.lean (213 explicit theorem declarations, 15 axiom-free, rest only propext/Classical.choice/Quot.sound, standalone `import Init`)
    - verify_herbert_bsd_e5.py (independent exact Python verifier, R4 3-mode byte-identical)
    - LEAN_FORMALIZATION_RECEIPT.md (reference for exact theorem inventory & line-by-line TeX audit, including corrections at TeX lines 185-190, 139, 398-400, and C++ NDEBUG assert hygiene)
    - CONVERGENCE_WHYPEEL_RECEIPT.md (reference for structural obstructions: prime-diagonal S_1/S_2 impossibility, two-sided A(t) >= 0 killing odd rank, CM-by-Z[i] note on E_5, and Tier 1-3 formalisation roadmap)
    - ZENODO_AUDIT_HARVEST_RECEIPT.md (reference for 5/5 C++20 audit byte-identical reproduction)

CRITICAL TOOLING SAFETY RULE:
- NEVER run `leanchecker --help`! In Lean 4.37.1, `leanchecker --help` has a runaway memory allocation bug that consumes 18+ GiB RAM and can OOM the host.
- Always invoke `lean -o` and `leanchecker --fresh <Module>` directly, wrapped with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- ...`

MANDATORY HYGIENE & WRITING GATES (SOP-11b / SOP-24 `apros`):
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST and follow it strictly on ALL prose (`README.md`, `ANALYSIS_AND_ROADMAP.md`, PR title, PR body).
2. SCRUB ZERO-LEAK POLICY on EVERY staged file (`.lean`, `.py`, `.md`, PR body, commit message):
   - ZERO `[REDACTED_SECRET:unix_home_path]` or local user paths
   - ZERO internal IDs (`Strike *`, `Scout *`, `LPI-*`, `SOP-*`, `CS-*`, `K-06`, `K-11`, `K-12`, `EXP-Q*`, `Track S*`, `AUDIT-*`, `PR A/B/C/D/E`, `herbert-bsd-peel`, `herbert_7a/7b/7c`)
   - ZERO AI model/vendor/CLI names (`Gemini`, `Carbon`, `Neon`, `Claude`, `Opus`, `Codex`, `Astra`, `Mistral`, `Vibe`, `Devin`, `Qwen`, `Anthropic`, `OpenAI`, `Google`)
   - ZERO em-dashes (`—`), en-dashes (`–`), or curly quotes/apostrophes (`’`, `“`, `”`) in prose (use ASCII `-`, `--`, `'`, `"` only); British spelling (`normalised`, `formalisation`, `characterisation`, `generalisation`, `behaviour`); unique URLs only (never repeat any URL); include the standard automated-posting blockquote from `apros/SKILL.md` at the top of the PR body.
   - IMPORTANT: Inspect `HerbertBSDBenchmarkE5.lean` and `verify_herbert_bsd_e5.py` with `rg -n` for ANY local path (`/home/`), internal ID, model name, or relative reference to `Continuity_and_the_BSD_Problem.tex`!
     - Check whether `verify_herbert_bsd_e5.py` requires any external file (e.g. `.tex` or archive) at runtime! If it reads a local path or expects the `.tex` file next to it, keep the core standalone verification self-contained (or gracefully skip optional archive checks when the external Zenodo tarball is absent) while preserving 100% of the exact mathematical checks, and test it standalone in `/tmp/pr_stage_math0_herbert_bsd/<folder>` in ALL 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`)!
     - If `HerbertBSDBenchmarkE5.lean` is modified at all (e.g. scrubbing a comment), re-verify with `[REDACTED_SECRET:unix_home_path]/.elan/bin/lean -o /tmp/pr_d_check/HerbertBSDBenchmarkE5.olean HerbertBSDBenchmarkE5.lean` AND `LEAN_PATH=/tmp/pr_d_check [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh HerbertBSDBenchmarkE5` (both wrapped with `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 --`), confirm `RC=0` with 0 warnings/errors, then delete `/tmp/pr_d_check`.
   - Honest scope (`Foundation-0/f0#74`): state clearly that the Lean 4.37.1 module verifies exact algebra, finite saturation computations (3 candidate abscissae `{-4, 25/4, -5/9}`, `M_3` 53-digit exclusion), rational bounds, and conditional implications in Lean's kernel, while rank, classical Sha finiteness (Gross-Zagier-Kolyvagin / Cassels-Tate), and the strong BSD coefficient identity remain explicit named hypotheses, and the global arithmetic operator / continuity-first derivation remain open (with proved obstructions against prime-diagonal `S_1`/`S_2` blocks and two-sided nonnegative `A(t) >= 0` crossings at odd rank).

EXACT EXECUTION STEPS:
1. Clone `Foundation-0/math0` cleanly into `/tmp/pr_stage_math0_herbert_bsd` (`gh repo clone Foundation-0/math0 /tmp/pr_stage_math0_herbert_bsd -- --depth 1`), inspect top-level folder conventions via `ls` and `gh pr list --repo Foundation-0/math0 --limit 5`.
2. Create branch `feat/herbert-bsd-e5-lean-benchmark` off `main`.
3. Stage clean files in an idiomatic new folder (e.g. `herbert_bsd_e5/` or matching existing repo layout):
   - `HerbertBSDBenchmarkE5.lean`
   - `verify_herbert_bsd_e5.py`
   - `ANALYSIS_AND_ROADMAP.md` (clean, `apros`-verified synthesis covering: exact scope & Table 2 coverage, 5/5 C++20 Zenodo audit reproduction, the line-numbered TeX tightenings at line 139, lines 185-190 [`p = 3 mod 8` subfamily rank bound], lines 398-400 [integer cutoff `P >= 2` counterexample `P = 29/10`], C++ `-DNDEBUG` assert note, structural obstructions [prime-diagonal `S_1`/`S_2` failure, two-sided `A(t) >= 0` killing odd rank, `E_5` CM by `Z[i]`], and the Tier 1 / Tier 2 / Tier 3 formalisation roadmap)
   - `README.md` (crisp, `apros`-verified overview + exact reproduction commands, referencing `https://zenodo.org/records/25838980` once cleanly)
   - `SHA256SUMS.txt` (for all staged files in the folder)
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `ANALYSIS_AND_ROADMAP.md`, and `/tmp/pr_stage_math0_herbert_bsd/PR_BODY.md` — MUST return `0 errors, 0 warnings` on every file!
5. Run final grep hygiene check across all staged files for `/home/`, `Strike`, `Scout`, `LPI-`, `SOP-`, `K-06`, `Gemini`, `Carbon`, `Neon`, `Opus`, `Astra`, `Codex`, `Mistral`, `Vibe`, `Claude` -> MUST be 0 hits!
6. Run staged `verify_herbert_bsd_e5.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) from the staged folder -> MUST return `RC=0` byte-identically! Confirm `HerbertBSDBenchmarkE5.lean` passes (or matches original SHA-256 `187078f459c0c182c69bc52075d5076bf43bacc5e7bf136c683e16e2d38c549f`).
7. Commit cleanly (single commit), push branch (`git push -u origin feat/herbert-bsd-e5-lean-benchmark`), and open PR via `gh pr create --repo Foundation-0/math0 --base main --head feat/herbert-bsd-e5-lean-benchmark --title "..." --body-file /tmp/pr_stage_math0_herbert_bsd/PR_BODY.md`.
8. Read back the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json url,number,state,body` and run `verify_apros_gate.py --dupes --strict` on the live read-back body (`0/0` PASS).
9. Clean up `/tmp/pr_stage_math0_herbert_bsd` and write compact receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PR_D_MATH0_HERBERT_BSD_RECEIPT.md`
   containing PR URL, PR number, commit SHA, staged folder path, file SHA-256s, verifier R4 parity verdict, Lean check verdict, and live `apros` `0/0` PASS output.

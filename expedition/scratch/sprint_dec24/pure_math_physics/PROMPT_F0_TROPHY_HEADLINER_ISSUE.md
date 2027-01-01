# Task: Draft, Audit (`apros --dupes --strict 0/0`), and Publish the Year-End 2026 Trophy & Headline Tracking Issue on `Foundation-0/f0`

## 1. Mandatory Inputs (Read Before Drafting)
Read these files first:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (follow ALL external writing rules strictly, including British English, Raz's composed voice, zero em/en dashes, zero internal IDs, zero host paths, zero AI model/vendor/CLI names, unique URLs, and closing attribution line).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crown_lock_gpu_results/TROPHY_HEADLINER_MANIFEST.json`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crown_lock_gpu_results/LEAN_CROWN_LOCK_RECEIPT.json`
4. Last 60 lines of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` (for exact RTX 3080 `SM_86` real-silicon EGHA numbers and PRs `#122`-`#124` commits).
5. Inspect `Foundation-0/f0#74` (`gh issue view 74 -R Foundation-0/f0 --json title,body --jq .body`) to make sure our verification-tier wording strictly respects its glossary discipline (never call AI-checked or uncompiled proofs human-verified `PROVEN`).

## 2. Issue Content Specification
- **Target repository:** `Foundation-0/f0`
- **Issue title:** `Year-end 2026 trophy and headline tracking issue`
- **Draft path:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/F0_TROPHY_HEADLINER_ISSUE_BODY.md`
- **Live read-back path:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/F0_TROPHY_HEADLINER_ISSUE_LIVE.md`
- **Receipt path:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/F0_TROPHY_HEADLINER_ISSUE_RECEIPT.md`

Structure the issue clearly and concisely (no bloat, high signal, plain British English):
1. **Context and verification discipline** (short intro paragraph + compact tier legend aligned with `https://github.com/Foundation-0/f0/issues/74`, citing that URL once):
   - **Standalone kernel-checked (AI-authored, awaiting human review):** compiled from scratch with Lean `4.37.1` (`lean -o`) and verified by independent `leanchecker --fresh` (exit code 0, zero sorries, standard axioms only), awaiting human line-by-line review.
   - **Uncompiled source (direct check / pending Mathlib build):** direct Lean 4 checks and/or isolated exact `int`/`Fraction` dual verifiers passed in three-mode byte-identical runs (`-I -B`, `-I -O -B`, `-I -B -W error`), pending a cached Mathlib `lake build` and `leanchecker --fresh` plus human review.
   - **Real-silicon GPU measured:** executed deterministically on an `NVIDIA GeForce RTX 3080 Laptop GPU` (`SM_86`, 8 GiB VRAM) with NVML power telemetry (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`).
2. **Table 1: Eight year-end trophies** covering all 8 live PRs from `TROPHY_HEADLINER_MANIFEST.json` (`math0#613`, `math0#621` [honest `PARTIAL 1/3`], `math0#620`, `math0#612`, `math0#614`, `Moissanite-Labs/kernels#122`, `math0#615`, `continuum#111`) with columns: Work | Pull Request | Head Commit | Key Claim and Scope | Mechanical Verification Status.
3. **Table 2: Six headline bridges and synthesis works** covering all 6 live PRs (`continuum#114`, `physics0#53`, `continuum#113`, `math0#616`, `math0#619`, `definition#72`), incorporating the exact `lean -o` and `leanchecker --fresh` results and timings from `LEAN_CROWN_LOCK_RECEIPT.json` for the standalone modules (`ArithModelOzakiClosure`, `MotivicCoercivityRealizationBridge`, `PillarIntersectionMaster`).
4. **Table 3: Shared engine and foundations extensions** covering `definition#73` (`P124MasterEngine.lean`, 1,356 lines, 74 public theorems, 60,059 exact checks) and `definition#74` (`TwoOpRelationActor.lean`, 872 lines, 140 dependency probes), with exact `lean -o` and `leanchecker --fresh` results from `LEAN_CROWN_LOCK_RECEIPT.json`.
5. **Table 4: Silicon and inference systems harnesses** covering `Moissanite-Labs/kernels#120`, `Moissanite-Labs/train#12`, and `Moissanite-Labs/train#11`, followed by a concise **Real-silicon RTX 3080 (`SM_86`) audit note**:
   - Report the exact `egha_hybrid_model` 3-seed x 4-arm x 3-depth (`K=1,2,3`) RTX 3080 run (`91.25 s`, `2,053.8 J` / `0.5705 Wh`, `22.51 W` average, `40.36 MB` peak allocated VRAM, `61 C`, `0` leaked VRAM, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`).
   - State honestly that `balanced` learns roughly 4x above `scrambled` null (`0.2556` vs `0.0652` at `K=1`), ties `old` baseline to four decimal places (`0.2556` vs `0.2557`, NLL `2.3545`), and passes only `1/9` promotion gates (`promote=False`, `synthetic_only`), so scratch weights were deleted and no checkpoint was uploaded to Hugging Face.
   - Note that both `hybrid_inference_kernels` (`kernels#120`) and `egha_hybrid_model` (`train#12`) contained a hardcoded `SM_89` / RTX 4060 device guard that had to be relaxed locally for Ampere (`SM_86`), and that `kernels#120` passed all 9 exact CPU ABI verification suites (`PASS exact CPU ABI`) while its NVRTC GPU launch requires `cupy`, which is not installed on this host.
6. **Open review and build queue** (3 concise bullets: human line-by-line review of the 5 standalone `leanchecker --fresh` modules; cached Mathlib `lake build` and `leanchecker --fresh` across the Mathlib-dependent PRs; relaxing the `SM_89` device guard upstream and testing on real non-synthetic data before any public weight release).
7. **Exact closing line:**
   `> Automated posting by agentic team with human oversight.`

## 3. Hard Hygiene Rules (Zero Tolerance)
- ZERO em dashes (`—`) or en dashes (`–`); use plain ASCII punctuation (`-`, `,`, `:`, parentheses).
- ZERO internal tracking IDs (`Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `Swarm #*`, `Trophy #*`, `Headliner A-F`, `K-06`, `H4`, `N0`/`N1`/`N2` shorthand). Use plain descriptive English titles instead.
- ZERO host filesystem paths (`[REDACTED_SECRET:unix_home_path]`, `/tmp/...`).
- ZERO AI model, vendor, or CLI names (no Gemini, Neon, Astra, Codex, Mistral, Claude, Opus, Vibe, Antigravity, Aletheia).
- EVERY URL and GitHub PR/issue reference MUST appear AT MOST ONCE in the entire issue body (even in prose vs tables — do not repeat any URL or `org/repo#num` twice!).
- British English spelling throughout (`generalisation`, `formalised`, `summarised`, `optimisation`, `centre`).

## 4. Verification & Publication Procedure
1. Write the draft to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/F0_TROPHY_HEADLINER_ISSUE_BODY.md`.
2. Run:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/F0_TROPHY_HEADLINER_ISSUE_BODY.md`
   Iterate until it exits `0` with `0` errors and `0` warnings (`0/0`).
3. Create the live GitHub issue:
   `gh issue create -R Foundation-0/f0 --title "Year-end 2026 trophy and headline tracking issue" --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/F0_TROPHY_HEADLINER_ISSUE_BODY.md`
4. Read back the live issue body:
   `gh issue view <NUM> -R Foundation-0/f0 --json body --jq .body > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/F0_TROPHY_HEADLINER_ISSUE_LIVE.md`
   Verify SHA-256 parity with the draft (trimming trailing newline differences if GitHub normalises `\r\n` -> `\n`) and run `verify_apros_gate.py --dupes --strict` on the live read-back file (`0/0`).
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/F0_TROPHY_HEADLINER_ISSUE_RECEIPT.md` (<=30 lines) with:
   - Live issue URL and number (`Foundation-0/f0#<NUM>`)
   - Live body byte length and SHA-256
   - `verify_apros_gate.py --dupes --strict` result on draft and live body (`0/0`)
   - Count of PRs linked (19) and standalone `leanchecker --fresh` modules reported.

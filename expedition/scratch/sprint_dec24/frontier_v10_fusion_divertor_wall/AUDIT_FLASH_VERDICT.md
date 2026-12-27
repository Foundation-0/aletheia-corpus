# AUDIT FLASH VERDICT — Tokamak Fusion Divertor Stability Wall (frontier_v10)

**Top-line verdict: PASS**

Independent cross-family audit of `deliverable/` completed within budget. All blocking
checks pass. No pre-ship fixes required. Two non-blocking notes recorded below
(A8 prose-length warnings; leanchecker full kernel replay exceeds a 60 s window,
as the deliverable's own README documents).

## Check table

| # | Check | Result | Detail |
|---|-------|--------|--------|
| 1 | `sha256sum -c SHA256SUMS` | PASS | 10/10 files OK, exit 0. Re-run after audit: still 10/10 (deliverable pristine). |
| 2 | Bare `assert` scan (`.py`) | PASS | 0 matches in `divertor_solver.py`, `verify_divertor_certs.py`. |
| 2 | Forbidden strings (all files) | PASS | 0 matches for `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, U+2014 em-dash. |
| 2 | Model/vendor/CLI names | PASS | 0 matches (claude/anthropic/openai/gpt/gemini/copilot/cursor/mistral/vibe/llm/etc., case-insensitive). |
| 3 | 3-mode Python parity | PASS | `python3 -I -B`, `-I -O -B`, `-I -B -W error`: all exit 0, outputs byte-identical (`cmp` clean). |
| 3 | Steady states enclosed | PASS | 72 (verifier output and `divertor_receipt.json` agree). |
| 3 | Claims proved | PASS | 97 = enrichment 18 + hysteresis 9 + step 36 + thin_step 2 + thin_window 5 + widening 9 + window 18. |
| 3 | Tampered controls rejected | PASS | 26/26 refused, each with a specific reason (sign-change failure, schema rejection, claim-contradiction, etc.). |
| 4 | Lean static scan | PASS | 19 named theorems in `DivertorStability.lean`. Zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`Float` (only matches are the `#print axioms` audit commands and the replay script's own grep patterns). No vacuous hypotheses: all theorems carry explicit positivity hypotheses; `leg_requirement_increasing` honestly disjoins the degenerate case `c=1 ∧ r=0`. |
| 4 | Independent Lean compile | PASS | `lean -DwarningAsError=true` (Lean 4.36.0, Mathlib from an unrelated built Lake project) in `/tmp/audit_v10_lean`: exit 0. |
| 4 | `#print axioms` on all 19 theorems | PASS | Every theorem depends on exactly `[propext, Classical.choice, Quot.sound]` — the three standard Lean axioms. ZERO `sorryAx`, ZERO custom axioms. |
| 4 | `leanchecker --fresh` under strict 60 s cap | NOT CONFIRMED IN-BUDGET | Exit 124 (timeout) on two 60 s attempts; a 240 s background retry was still running when terminated at verdict time. README documents "The replay takes several minutes", so this is an audit-budget limitation, not evidence of failure. The authoritative compile + axiom audit passed independently. Temp copy deleted; `deliverable/` untouched. |
| 5 | Apros gate (`--dupes --strict`) | PASS | 3/3 Markdown files PASS, 0 failures, exit 0 each: `README.md`, `FINDINGS.md`, `FUSION_DIVERTOR_STABILITY_REPORT.md`. |

## Mathematical spot-audit notes

- **R=1 → 2 detachment window expansion.** `ratio_strictMono` proves the window ratio is
  strictly increasing in flux expansion `R`; `ratio_gain_bounds` bounds the gain between
  `R^(10/7)` and `R^2` via the exact 7th-power polynomial identity `ratio_pow_seven`
  (`ratio r R ^ 7 = R^10 * ((1+r)*R + r)^4`). `double_step_bracket` / `triple_step_bracket`
  give exact rational brackets (2× step needs R in (1.45, 1.5]; 3× needs R in (2, 2.01]),
  decided by `norm_num` through `step_threshold`. Statements match the report's claims
  (report line 153) and are proved, not asserted.
- **Two-species convex-hull obstruction.** `blend_window_between` proves a fixed-composition
  blend's window ratio lies in `[min, max]` of the pure-species ratios (mediant bound), and
  `blend_cost_ge_best` proves a blend's Z_eff cost is at least the cheaper pure species'.
  This is exactly the "no blend beats both parents" obstruction, and it matches FINDINGS.md's
  stated refutation criterion ("a blend with a wider window than both parents").
- **Seeding hysteresis R in [1.24, 1.72].** Present in FINDINGS.md line 18 and the report's
  access table (SPARC N least R = 1.72, line 104; DEMO Ar least R = 1.24, line 109). Correctly
  labeled PARTIAL (floating-point result); the underlying bistability mechanism is formally
  proved by `window_is_bistable` (intermediate value theorem on the attached branch).
- **Lipschultz et al. 2016 prior-art attribution.** Present and honest: FINDINGS.md line 3
  ("The window law itself is known (Lipschultz et al. 2016)"), report lines 10 and 57, plus
  Cowley et al. 2022 for the hysteresis mechanism. The report explicitly marks the window law
  as prior art and lists this study's additions separately.
- **Epistemic hygiene.** The verifier's docstring states "It says nothing about whether the
  model describes a tokamak"; the report separates VERIFIED (reduced model, Lean) from PARTIAL
  (floating-point) results and labels obstructions explicitly. FINDINGS.md leads with "PARTIAL".

## Non-blocking notes (optional polish, not pre-ship fixes)

1. **Apros A8 warnings (paragraph-too-long, limit 420 chars), 9 total, 0 failures:**
   - `FINDINGS.md` line 16 (978 chars)
   - `FUSION_DIVERTOR_STABILITY_REPORT.md` lines 44 (533), 80 (432), 111 (485), 187 (600),
     252 (1041), 264 (879), 270 (878), 285 (960)
   - `README.md`: clean.
2. **leanchecker full kernel replay** needs a several-minute window (README says so) for
   independent end-to-end confirmation; within this audit's 60 s cap it did not finish.
   The compile + `#print axioms` audit (the stronger per-theorem check) passed independently.

## Itemized pre-ship fixes

None required. Verdict: **PASS**.

---
Audit method: checksums re-verified post-audit (10/10); all shell commands capped ≤ 45 s
except the Lean build/leanchecker steps capped at the checklist-mandated 60 s; Lean work
done in `/tmp/audit_v10_lean` (deleted; deliverable confirmed pristine afterwards).

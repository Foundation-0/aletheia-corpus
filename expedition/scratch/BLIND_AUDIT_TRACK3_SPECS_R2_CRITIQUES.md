# Blinded 2-Architecture Non-Claude Audit Critiques (R2 Delta): `Foundation-0/aletheia-frontier-specs`

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-track3-specs-r2` (`#6505`, `SOP-11` / `SOP-11b` / `SOP-14` / `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only)
- **Audited Target:** `Foundation-0/aletheia-frontier-specs` (`main @ d0c4fb217ea68598c464f6079d3de76248403af8`, delta vs R1 `812ab85c3b11517555225f6391f697217a2f4493`, `isPrivate: true`, clean git-archive read-only snapshot `$HOME/.cache/aletheia-snaps/track3_specs_r2_audit/repo_ro/`, `chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`)
- **Prompt Blindness:** Clean prompt (`7,061 B`, `69` lines) with `0` model/vendor/tier/CLI names, `0` internal tracking IDs, and `0` host paths (`PROMPT_BLINDNESS=PASS`).
- **Consolidated Council Disposition:** **`PASS` (`[BLINDED PASS]` STAMPED ON ISSUE `#1`, REPO KEPT PRIVATE)** (`P0: 0 | P1: 0 | P2: 3` — see `$HOME/Projects/expedition/verification/reports/AUDIT_TRACK3_SPECS_R2_DEC05.md`).

---

## 1. Reviewer 1 — `qwen` CLI (`qwen4-max`)

- **Invocation:** `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`)
- **Execution Telemetry:** `cli=qwen rc=0`, `elapsed=552.1s`, `17` assistant turns, `22` `read_file` tool calls (`0` shell/write), `285,902 B` raw stream log, `homing=CONVERGING (p_fail=0.12, score=+0.76)`.
- **Raw Verdict:** **`PASS`** (`P0=0 | P1=0 | P2=3`)

### Verbatim Critique (`qwen4-max`)

I've completed a full read of all manifest files (LICENSE, README, specs 01–04, the 1,064-line verifier in 3 slices, all four Lean modules, and package config). Below is the audit result.

---

**Execution caveat:** This was a strictly read-only static review via `read_file` only. No Python, Lean, `lake`, or `leanchecker` was executed; no files were written. Runtime claims (`< 2 s`, `0` build warnings, `leanchecker --fresh RC=0`, `3× -I` sha256 parity) and the deterministic simulation outputs (`71.7856%`, `4.2762`, etc.) were verified for structural/logical consistency and hand-checked arithmetic, but not reproduced by execution. External upstream license/commit claims were checked against the checklist's stated expectations and internal consistency, not fetched from the network.

```
VERDICT: PASS
SEVERITY COUNTS: P0=0 | P1=0 | P2=3
```

## Findings

### P0 (Critical / Blocking)
None.

### P1 (Major / Blocking)
None.

### P2 (Minor / Non-Blocking)

**P2-1 — Self-AST purity audit has defense-in-depth bypasses (current source is clean).**
`scripts/verify_specs_exact_q.py:905–995` (`audit_source_ast`). The guard correctly certifies the *actual* source (zero floats/`ast.Div`/`ast.Pow`/bare asserts — independently confirmed by full read), and R5_18–R5_21 genuinely fire. However, as a "hardened" guard it has false-negative edge cases:
- `ast.ImportFrom` with `node.module is None` (relative `from . import x`) skips the allowlist (`if … and node.module is not None`).
- Forbidden builtins referenced as bare `Name` loads (e.g. `f = float`, `map(float, xs)`) are not caught — only `Call.func` `Name` and `Attribute` are checked.
- Builtin `format(x, '.4f')` is not in `forbidden_calls` (only the *attribute* `format` is blocked), so float formatting via the builtin evades the `FormattedValue` check.
- The `%`-format check only fires when the left operand is a constant `str`; `s = "%f"; s % x` evades it.
Impact: none on this snapshot's correctness (primary correctness rests on the exact rational assertions, not the AST audit); a future edit could smuggle float coercion past the self-audit. Minimal fix: reject relative `ImportFrom`, add a `Name`-load check for forbidden builtins, add `"format"` to `forbidden_calls`, and broaden the `%` check. Classified P2 per rubric ("optional defense-in-depth hardening"), not a broken guard for the shipped source.

**P2-2 — Theorem 8 docstring omits the `cBase ≤ cSafe` hypothesis.**
`lean/CausalEndocrineGate.lean:645–651`. The docstring reads "Whenever `headroom < bMin`, total open pathway cost is unconditionally `<= cSafe`", but the formal statement (and `specs/01` row 8) correctly requires both `hBase : cBase ≤ cSafe` and `hLow : headroom < bMin`. The proof is sound (`totalPathwayCost = cBase` under closure, then `exact hBase`); only the comment is imprecise. Minimal fix: add "and `cBase ≤ cSafe`" to the docstring. No formal unsoundness.

**P2-3 — "distinct named semantic error codes" wording overstates code uniqueness.**
`scripts/verify_specs_exact_q.py:19` (module docstring) and `run_negative_controls`. There are 21 controls with unique names, each genuinely hitting its named code, but only **17 distinct codes** (`ERR_DETREDUCE_127B_OVERFLOW` ×4: R5_08/09/14/15; `ERR_KERR_GAIN_FLOOR_VIOLATED` ×2: R5_05/06). Minimal fix: phrase as "named semantic error codes" or "21 controls across 17 distinct codes". Wording only; no tautologies or swallowed exceptions (`expect_error` re-raises wrong/missing codes and propagates non-`SpecVerificationError` exceptions).

## Verification Matrix

| Area / Check | Result |
| :--- | :--- |
| LICENSE complete Apache-2.0 (Defs, §1–9, END OF TERMS, Appendix `Copyright 2026 Foundation-0 Contributors`) | PASS — verbatim, complete (201 lines) |
| specs/01 upstream attribution (HVM1/HVM3 MIT; HVM2/Bend1/bendlang/bend Apache-2.0 + `bend2/` paths) | PASS — matches checklist expectations; internally consistent (offline, not network-verified) |
| `check_kerr_h2_vs_h4()` executes + exact-asserts all 8 rows (71.7856/99.0351/99.9528/99.9998; 72.4801; 88.0173/98.8700/99.9043) | PASS — all 8 sims run; gain/raw-dec/raw-q/t80-dec8/t100-q asserted per row |
| Convergence gates `<1e-9` + half-up `"0.00000000"` @t=80 + exact `0/1` extinction ≤100 | PASS — `av_mean_t80<1/1e9`, `round_half_up_q(...,8)==0`, `zero_step!=-1` (absorbing sum==0), `ctrl_av_final==0` |
| specs/03 discloses `0.76^80` floor, `Q=10^12` per-term `//`, `0.01` background | PASS — `lin=(76*le)//100`, per-term floors, `[q_scale//100]*16`, spikes 1.30/1.05 |
| `raw_avalanche_mean` 4.2762/4.3606/4.3729/4.3750 → 21381/5000, 21803/5000, 43729/10000, 35/8 | PASS — exact fraction identities hand-verified |
| `exact_pow_int/frac`, `round_half_up_q`, `fmt_dec_exact`, `fmt_pct_exact`, `frac_div`, `simulate_optifab_ring_exact_q` | PASS — binary exp correct; half-up away-from-zero; no negative-zero; no float coercion; unbounded ints (no overflow); ring map matches spec (J=4/25, δ=6/25, β=21/20, κ=117/80) |
| Hill cleared-integer criterion `h^h(Dκ)^h > (h-1)^(h-1)β^h` (h=2,3,4,6) + g2(1/10)=42/173>6/25, g4(7/20)<6/25 | PASS — derivation + numeric margins hand-verified |
| `audit_source_ast`/`audit_self_ast` (imports, Div/Pow, AugAssign, float/complex lits, calls/attrs, fmt specs, `%`, CRLF) | PASS on actual source; P2-1 hardening gaps noted |
| DetReduce pack/unpack/checked_add/sum at `[-2^126, 2^126-1]` (negatives, two's-complement `>>63`, carry→hi, overflow) | PASS — exact limb algebra; boundary round-trips; fail-closed overflow; 16 coprime-stride perms + Split-K all == ref_sum (99,999,999,913,074,088) |
| 21 negative controls R5_01..R5_21 trigger named codes, no tautology/swallow | PASS — each hand-traced (incl. R5_02 Farkas-pass/Gershgorin-fail, R5_10 bool-reject); P2-3 wording |
| specs/01 Thm #8 (`cBase<=cSafe` ∧ `headroom<bMin`) & #14 (`w0<=rhoMax`) preconditions | PASS — match Lean signatures/proofs; P2-2 docstring |
| specs/01 GPU SKU `1× RTX 3080 Laptop (8 GiB)` + empirical-vs-verifier scope | PASS — §6 table + §4 Scope Disclosure |
| specs/02 T1 (`W_jj=delta_j` ∧ `OrthoColumn`) vs T1b (`delta_j<=W_jj`, general persistence) | PASS — exact match to `MultiChannelQSIContraction.lean` T1/T1b |
| specs/02 DI-2 `1.00→0.20`, `2.00→0.40<0.45`, `400/2000=1/5` vs `check_causal_endocrine_and_wiring()` | PASS — exact rational match |
| specs/02 `+65.67 pp` `(823-35)/1200=197/300`; 12 comparator arms (1+4+6+1) | PASS — `fmt_pct_exact(197/300,2)="65.67%"`; arm count consistent |
| specs/04 split row 4 (steel robotics vs NVFP4/Split-KV); CUDA/NVLink wording; scope note | PASS — separate rows; valid PTX (`add.cc.u64`/`addc.s64`/`or.b32`); no `ncclRedOpCreatePreMulSum`; §1.3 scope note |
| Lean Thm 17 comments ↔ proof terms (PCIe ×2000 witnesses, VRAM, divQ shifts) | PASS — all 7 witnesses arithmetic-verified (d=465663999/11068671999/931327999/24051711) |
| `gershgorin_row_geom` deletion — no dangling refs | PASS — absent from module + VerifyAxioms; T2b uses `qsiLinStep_geom_one` |
| No `sorry`/`admit`/`axiom`/`unsafe`/`partial`/`native_decide`/float in any Lean module | PASS — full read of all 4 modules; only Nat/Z/Vec4, constructive tactics |
| Theorem counts 17+8+13=38 ↔ VerifyAxioms `#print axioms` names | PASS — all 38 names exist; toolchain v4.36.0; manifest `packages: []` |
| Hygiene: host paths, secrets, broken relative links, CRLF | PASS — none found; all `./`/`../` links resolve; CRLF guarded at runtime |

**Bottom line:** The R2 snapshot is technically sound and release-consistent. All exact-rational anchors, the 8 photonic sweep rows, DetReduce limb arithmetic, fail-closed guards, negative controls, Lean theorem statements/preconditions, and license text check out under static + hand-arithmetic verification. The three P2 items are comment/wording polish and optional AST-guard hardening; none block sign-off. The intentional `[PRE-AUDIT / TEAM-OPEN]` tag was treated as expected, not a defect.

---

## 2. Reviewer 2 — `vibe` CLI (`mistral-large-4-0`)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`)
- **Execution Telemetry:** `cli=vibe rc=0`, `elapsed=53.5s`, `5` assistant turns, `21` `file_system.read_file` tool calls (`0` shell/write), `335,332 B` raw JSON log, `homing=CONVERGING (p_fail=0.16, score=+0.69)`.
- **Raw Verdict:** **`PASS`** (`P0=0 | P1=0 | P2=0`)

### Verbatim Critique (`mistral-large-4-0`)

All files read in full. Static cross-checks complete: license text, verifier arithmetic (PCIe fractions, council gain, anti-selection oracle, avalanche means), DetReduce limb boundaries, Lean theorem statements vs. spec tables, and hygiene. No code was executed.

**Execution caveat:** This was a strictly read-only static review. No Python or Lean code was executed; all parity claims are textual/arithmetic cross-checks against the snapshot at the stated commit.

```
VERDICT: PASS
SEVERITY COUNTS: P0=0 | P1=0 | P2=0
```

## Findings

**P0:** None.

**P1:** None.

**P2:** None.

## Verification Matrix

- **License/attribution:** `LICENSE` = complete Apache-2.0 (Sections 1–9, `END OF TERMS AND CONDITIONS`, `Copyright 2026 Foundation-0 Contributors` appendix); `specs/01` correctly credits HVM1/HVM3 MIT and HVM2/Bend1/bend Apache-2.0 with `bend2/` paths — PASS.
- **Exact-Q math:** `exact_pow_int/frac`, `round_half_up_q`, `fmt_dec_exact/pct_exact`, `frac_div` all pure-integer, sign handling correct (no `-0.0000`); PCIe `22528/46875` exact; council `(823-35)/1200 = 197/300 → "65.67%"`; anti-selection `359/200`, `149/200`, `-3/20`; avalanche means `21381/5000, 21803/5000, 43729/10000, 35/8` match `specs/03` — PASS.
- **Photonic coverage:** all 8 sweep rows + 72.4801% ablation exact-asserted; `<10^-9`/`"0.00000000"` at t=80 and `0/1` extinction by t≤100 gates present; `0.76^80` floor, `Q=10^12` truncation, `0.01` background disclosed in `specs/03` — PASS.
- **Self-AST & negative controls:** `audit_source_ast`/`audit_self_ast` cover Div/Pow/AugAssign/float literals/imports/forbidden calls+attrs/format specs/`%`/CRLF; all 21 `R5_01..R5_21` controls map to distinct named codes with no tautology — PASS.
- **DetReduce limbs:** pack/unpack/add/sum correct at `[-2^126, 2^126-1]` incl. two's-complement shift and carry; overflow fails closed — PASS.
- **Spec↔Lean parity:** Thm #8 (`cBase ≤ cSafe`), #14 (`w0 ≤ rhoMax`), #17 witnesses, T1/T1b/T4 match `specs/01`/`specs/02`; GPU SKU `1× RTX 3080 Laptop (8 GiB)` consistent; DI-2 (`1.00→0.20`, `2.00→0.40<0.45`) matches `check_causal_endocrine_and_wiring()` — PASS.
- **Lean hygiene:** 38/38 theorems listed in `VerifyAxioms.lean`; no `sorry`/`admit`/`axiom`/`unsafe`/`partial`/`native_decide`/floats; no dangling `gershgorin_row_geom` references — PASS.
- **Hygiene/links:** no secrets, host paths, or CRLF; all relative Markdown links resolve within the snapshot — PASS.

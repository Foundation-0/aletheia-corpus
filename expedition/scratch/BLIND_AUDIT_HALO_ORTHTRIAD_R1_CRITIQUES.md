# Blinded 2-Architecture Non-Claude Audit Critiques: HALO `OrthTriad` Pre-Spend R1 (`2026-12-05`)

- **Audit Scope:** Pre-spend blinded 2-arch non-Claude audit (`SOP-11` / `SOP-11b` / `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/halo_orthtriad_r1_audit/snap`, zero `chabi/*` files in snapshot, `PYTHONDONTWRITEBYTECODE=1`).
- **Audited Targets:**
  1. `Foundation-0/wc-spec` (`feat/orthtriad-oracle-lock-38thm @ 9e7342ab14724078deb6aa88b00fb9c52078aee0`)
  2. `Foundation-0/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ 14613ef6574743e36b280aa606d07cff10d5bd4a`)
  3. `$HOME/Projects/expedition/scratch/HALO_ORTHTRIAD_LAUNCH_PLAN.md` (`sha256:f21f2c28042d8cfca0c7f45b6b6d81b2337cbd93547ac47274922591c1a77963`)
- **Prompt Blindness Verification:** Both prompts (`PROMPT_PANEL_A2.md`, `PROMPT_PANEL_B.md`) passed `rg -i` zero-hit scan for model names, vendor names, model tiers, and CLI names.
- **Note on Panel A Attempt 1:** First `qwen4-max` invocation (`--timeout 900`, sequential single-file reads across 27 files / 7,400 lines) hit `--max-wall-time 900s` (`rc=55`) after 38 turns / 41 tool calls on its final pin; relaunched cleanly per `council-router.md` (`--timeout 1200` with explicit parallel batch-read instruction, 0 cross-run leakage), completing in `633.0s` (`rc=0`, 26 turns, 56 tool calls: 36 `read_file`, 15 `grep_search`, 5 `glob`).

---

## 1. Panel A — `qwen` CLI (`qwen4-max`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 1200` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 1200s -o stream-json`)
- **Telemetry:** `rc=0`, `elapsed=633.0s`, `26` assistant turns, `56` tool calls (`36` `read_file`, `15` `grep_search`, `5` `glob`)
- **Raw Verdict:** **`FAIL`** (`P0: 1 | P1: 8 | P2: 15`)

### Verbatim Output

Audit complete — all reads finished in 7 turns. I have full coverage of the runtime gate, oracle-lock verifier, all three Lean kernels (38 theorems), both dry-run stagers, both verdict JSONs, both SHA256SUMS, READMEs/INDEX, launch plan, and tests. Emitting the structured verdict.

---

# ADVERSARIAL PRE-SPEND AUDIT VERDICT

## 1. Verdict: **FAIL** — `P0: 1 | P1: 8 | P2: 15`

Live spend must **not** proceed. The Lean kernel itself is sound (38/38 literal `[]`, live `leanchecker --fresh RC=0`, no escapes in the `.lean` sources), and all exact-`Q` cost arithmetic is correct and within caps. But the **runtime/verifier layer** has a silent airlock bypass (P0), a Lean↔Python model mismatch, an invalid "conservative" t-inflation, two anti-bypass guard holes, a fail-open stager path, an unreproducible import chain, and a stale PI-facing launch contract.

---

## 2. Findings

### P0 — critical / blocking

**P0-1 · Silent bypass of Zone-B active-PDF screening**
`wc-opti/src/wc_opti/orthtriad_qsi_gate.py:533,547` (`_scan_raw_pdf_threats` / `inspect_bytes`)
The active-token scan runs **only** `if raw.startswith(b"%PDF-")`, and tokens are literal substrings.
*Counterexample:* `ZoneAirlockGate().inspect_bytes("x.pdf", b"\n%PDF-1.7\n<< /OpenAction << /S /JavaScript >> >>")` → `cleared=True`. The leading `\n` defeats `startswith`, the ASCII body decodes cleanly, no hidden-Unicode fires, and `/JavaScript` is never screened. PDF readers accept `%PDF-` within the first 1024 bytes, so this is a valid dangerous PDF crossing Zone-B→Zone-A unscreened. Hex-name obfuscation (`/J#61vaScript`, `/Embedded#46ile`) also evades the literal token match.
*Fix:* detect `b"%PDF-"` anywhere in the first 1024 bytes; decode PDF `#XX` name escapes before matching; screen active tokens regardless of header position; fail-closed on any `%PDF-` occurrence. Add an R5 control for leading-junk + hex-name PDFs.

### P1 — high / blocking

**P1-1 · Lean↔runtime `hillSat` mismatch + false witness provenance**
`wc-opti/src/wc_opti/orthtriad_qsi_gate.py:171-183,231-234` vs `wc-spec/.../MultiChannelQSIContraction.lean:387-388`
Python `exact_hill_sat(x,K)=floor(x²K/(x²+K²))`; Lean `hillSat K a = floor(2Ka²/(K²+a²))` — **factor 2 apart**. Python `hillSat(K,K)=floor(K/2)≠K`, violating Lean `hillSat_self`/`hillSat_ge_of_ge`. The docstring claims "matching Lean … `T4_concrete_d4_witnesses`: row sums ≤16, δ=8, k=20, D=28, slack=12", but the actual Lean witness is `W=⟨6,1,0,1;1,6,0,1;0,0,4,0;1,1,0,6⟩`, δ=4, k=10, D=14, rowSum≤8, slack=6. The cited theorems do **not** certify the runtime map (runtime S3 compensates with `W_jj=2δ`).
*Fix:* align the formula (or correct the docstring/provenance) and re-derive runtime witnesses from the actual Lean map; stop claiming Lean correspondence for a different function.

**P1-2 · `df/(df-2)` is not a conservative Student-t tail bound (false-safe)**
`wc-opti/src/wc_opti/orthtriad_qsi_gate.py:1119-1122`
`t_mult_sq = z²·df/(df-2)` uses the t **variance** ratio, not a quantile bound. df=7, tail 1/80: `z·√(7/5)=2.652` < true `t_{7,0.9875}≈2.84` (~7% anti-conservative). df=1 (`na=nb=2`, allowed by `validate` `n_k≥2`): `df_adj=max(-1,1)=1`→mult=1 (no inflation; true Cauchy `t_{1,0.9875}≈25.5`); df=2→mult=2 vs true ≈6.2. The analytic lower radius is too small → false-safe region. (Default `(8,12,16)` is empirically masked by the `boot_lo>tau` AND-gate → 11/600, but the claimed "conservative" bound is mathematically invalid.)
*Fix:* replace with a proven conservative t-quantile upper bound per df (exact-Q t-table or validated Chernoff-type bound ≥ `t²_{df,1-tail}`); forbid checkpoints <4 or compute correct small-df inflation. Add an R5 false-safe control at `checkpoints=(2,)`.

**P1-3 · Oracle-lock `axiom`/`opaque`/`partial` regex line-anchored → `open … in` bypass**
`wc-spec/src/wc_spec/eval/oracle_lock_p435_p438.py:99-102`
Patterns are `(?m)^\s*(private|protected)?axiom\b`. *Counterexample:* `audit_lean4_oracle_lock_source("open Nat in axiom evil : False\ntheorem t : True := trivial")` → **passes** (axiom not at line start). Same for `open Nat in opaque …` / `partial def`. Static G3 is fooled; only live `#print axioms` backstops, and `--static-only` returns `pass:True` (line 722). No R5 control covers this.
*Fix:* also match `\baxiom\b`/`\bopaque\b`/`\bpartial\b` after `in` (drop the strict `^` anchor); add an `open … in axiom` R5 control.

**P1-4 · HALO dry-run fail-open when sibling Lean bundle is missing**
`wc-opti/scripts/stage_halo_dec13_dryrun.py:154,194,225`
`if SIBLING_ORACLE_DIR.is_dir():` guards digest verification; when absent, `lean_digests={}` → `lean_38thm_bundle_verified=False` but **`overall_pass=True`**. The launch plan claims "verifies sibling 38/38 Lean SHA-256 bundle"; a missing bundle silently passes.
*Fix:* `require_ok(SIBLING_ORACLE_DIR.is_dir(), "ERR_LEAN_BUNDLE_MISSING")`; gate `overall_pass` on `lean_38thm_bundle_verified`.

**P1-5 · Stale / contradictory launch contract (§1 vs addendum/SHA256SUMS)**
`launch_plan/HALO_ORTHTRIAD_LAUNCH_PLAN.md:17,19` vs `:115-117`; `wc-opti/.../SHA256SUMS`
§1 summary states runtime **"8/8 suites + 16/16 R5 (6/6 pytest)"**, hash `a5c9e0ab…`, and HALO dry-run hash `a3518066…`. The addendum, INDEX, and `SHA256SUMS` state **9/9 + 25/25 + 11/11**, runtime file hash `240fad6f…`, HALO `45fc99bc…`. Contradictory counts + stale digests in the PI-facing approval table.
*Fix:* update §1 to current counts/hashes; remove superseded values.

**P1-6 · `wc_opti.__init__` eager imports break stdlib-only isolation & crash in snapshot**
`wc-opti/src/wc_opti/__init__.py:9-80`; `orthtriad_qsi_gate.py:3`; `verify_orthtriad_runtime.py:18`
Importing `wc_opti.orthtriad_qsi_gate` executes `__init__`, which imports `arrow_tok_pack`, `frozen_bank_k128`, `nvml_harness`, etc. (GPU/third-party). The snapshot contains **only** `__init__.py` + `orthtriad_qsi_gate.py` (glob-confirmed), so `python3 -I -B verify_orthtriad_runtime.py`, the pytest suite (`from wc_opti import OptiFlags`), and the HALO stager all raise `ModuleNotFoundError: wc_opti.arrow_tok_pack`. The "0 GPU deps / Pure stdlib CPU-only / 3x -I bit-exact / 9-9-25-25-11-11" claims are **unreproducible from this snapshot**; even in a full repo the safety gate transitively pulls heavy deps, contradicting its own isolation claim.
*Fix:* make `__init__` lazy / move the gate to a standalone importable module; guard heavy imports; include all import-time deps in the launch snapshot.

**P1-7 · H4 zero-Claude regex word-boundary bypass**
`wc-opti/src/wc_opti/orthtriad_qsi_gate.py:87` (used at `:695`)
`_CLAUDE_FORBIDDEN_RE = (?i)\b(?:claude|anthropic)\b`. *Counterexample:* `P441CascadeConfig(model_id="claude_3_5_sonnet").validate()` **passes** (`_` is a word char → no `\b`); `"claude3"`, `"anthropicx"` also evade. H4 "STRICT ZERO CLAUDE" defeated.
*Fix:* normalize (lowercase, strip non-alphanumerics) then substring-match, or separator-aware tokenization; add R5 control.

**P1-8 · Mandatory `inline_policies` non-empty guard bypass**
`wc-opti/src/wc_opti/orthtriad_qsi_gate.py:703-709`
`has_inline = len(self.inline_policies) > 0`. *Counterexample:* `P441CascadeConfig(policy_ids=(), inline_policies=({},)).validate()` **passes** with no substantive policy (also `(None,)`). `ERR_HALO_UNLINKED_POLICIES` defeated.
*Fix:* `has_inline = any(isinstance(p, Mapping) and len(p)>0 for p in inline_policies)`; validate required policy keys; add R5 control.

### P2 — non-blocking hardening / doc drift

- **P2-1** `orthtriad_qsi_gate.py:26` "43.3% → **2.0%**" & `verify_orthtriad_runtime.py:14` "43%→2%" vs precise `11/600=1.83%` (suite bound ≤2.5%). Align to 1.83%.
- **P2-2** `verify_orthtriad_oracle_lock.py:5` docstring "**16** R5 negative controls" vs actual **17**. Fix count.
- **P2-3** `oracle_lock_p435_p438.py:171` `strict_json_loads` accepts `-0.0` (whitelist `"0.0"` after `lstrip("+-")`), inconsistent with `require_finite_float` rejecting `-0.0`. Reject signed zero.
- **P2-4** `orthtriad_qsi_gate.py:1531-1532,302` `enforce_quench=False` zeroes `k_eff` (rowSum16 ≥ δ8 → expansion) while `audit_summary` still reports `contraction_certified:True`; enforcement state unrecorded. Bind certification to runtime quench or log ablation mode.
- **P2-5** `orthtriad_qsi_gate.py:597-614` `assert_zone_a_ingress` only checks a **self-consistent** SHA (no MAC) → anyone can forge a cleared receipt via public `payload_sha256`; `source_zone` not validated as Zone-B. R5 control tests only an inconsistent hash. Add authenticity binding / re-verify content.
- **P2-6** `orthtriad_qsi_gate.py:88-89,519-528` hidden-Unicode blocklist misses Hangul fillers U+115F/U+1160/U+3164/U+FFA0 (category `Lo`) and applies no NFKC. `"benign\u3164ignore"` clears. Extend blocklist / normalize.
- **P2-7** `stage_meta_dec9_dryrun.py:131,164-169` `orthtriad_airlock_wiring` fields are **hardcoded strings** (no engine constructed/verified); `oracle_lock_bundle_present` is presence-only (no digest check); YAML H4 check uses `read_text` (follows symlinks) after `O_NOFOLLOW` hash → TOCTOU. Verify wiring against a real engine; pin digests; read via `O_NOFOLLOW`.
- **P2-8** `oracle_lock_p435_p438.py:839-846` `compute_detreduce_qsafe` clamps `q_raw` to −60 but skips the overflow bound when `q_safe<0`; huge `n_terms·max_abs` can overflow int64 undetected. Validate the negative-clamp case.
- **P2-9** `oracle_lock_p435_p438.py:824` `check_g4_spec_jail` uses `bundle_dir / rel_name` with no path-traversal guard (`../` keys escape the jail). Not exploited by hardcoded pins; reject non-basename keys.
- **P2-10** `oracle_lock_p435_p438.py:706-711` G3 does not **require** `VerifyAxioms` to import all bundle modules; a `VerifyAxioms` redefining the 38 FQNs locally (no imports) would pass live `#print axioms`. Current artifact does import (verdict records it); enforce the requirement.
- **P2-11** `MultiChannelQSIContraction.lean:989,991` `gershgorin_row_geom` carries tautological hypothesis `(hD : D ≤ D)` / `have _ := hD`. Vestigial; remove.
- **P2-12** `orthtriad_qsi_gate.py:632,648-663` "hard ≤5 ev/s" is **sustained-average**: capacity=rate=5 permits ~10 events in the first 1.0 s sliding window; direct limiter allows capacity≤50 (50-event burst). Production gate sets capacity=rate (safe), but qualify the claim / enforce sliding-window if the provider cap is strict.
- **P2-13** `orthtriad_qsi_gate.py:572` (`inspect_file`) & dry-run `_sha256_regular` apply `O_NOFOLLOW` to the **final component only**; ancestor symlink dirs unchecked. Launch plan's `--strict-ancestors` relies on an out-of-snapshot tool. Add ancestor hygiene.
- **P2-14** `orthtriad_qsi_gate.py:711-712` `promo_budget_usd` validated `>0` but **never enforced against spend** (no cost accumulator); runtime cost cap is decorative (dry-run planned totals are within caps, live dispatch forbidden). Add a spend ledger if the gate is to enforce the cap.
- **P2-15** `orthtriad_qsi_gate.py:1100` bootstrap **upper** quantile uses `floor((1-α_tail)(n_boot-1))` (anti-conservative hi; should ceil). Affects reported `ci_hi` only, not the stop predicate. Use ceil for the upper index.

---

## 3. Verification Matrices (terse)

### (a) Lean 38-theorem sanity & axiom/escape check — all `[]`, non-vacuous, no escapes
| # | Theorem (Q=Quorum, M=MultiChannel, C=Causal) | Status |
|--|--|--|
|1|Q.T1_single_agent_blindness_quorum_lock|✓ substantive; ∃A*>0 fixed pt + all agents subthreshold|
|2|Q.T1_halo_n32_witness|✓ N=32,β1=15,θ=18,δ=8,K_A=24,r1=12,r2=48 (576=12·48, 480=8·60)|
|3|Q.T2_uniform_contraction_envelope|✓ AM-GM cleared-denominator bound|
|4|Q.T2_enzymatic_qsi_eliminates_hysteresis|✓ 0 equilibrium + strict contraction + uniqueness|
|5|Q.T3_zero_benign_solo_tax|✓ c_coop=0 ⇒ zero tax (definitional) + static-limiter tax|
|6|Q.T4_decoupled_center2_non_capture|✓ write-isolated non-capture + coupled capture witness A*=48|
|7|Q.T5_zone_partition_spectral_barrier|✓ N/m & (N-1)/(m-1) lift + airlock separation|
|8|Q.T5_halo_n32_m8_airlock_witness|✓ 120<384 zone locked, 480>384 clique A*=48|
|9|M.T1_rank_deficient_channel_evasion|✓ ortho column, k_j=0, W_jj=δ_j ⇒ basis fixed pt ∀t|
|10|M.T1b_rank_deficient_general_persistence|✓ no ortho needed, W_jj≥δ_j ⇒ never decays|
|11|M.T2_diagonal_gershgorin_qsi_contraction|✓ rowSum<δ+k ⇒ L∞ drop + extinction + unique 0|
|12|M.T2b_gershgorin_geometric_rate|✓ D^t·‖iter‖≤R^t·‖x‖ (contraction iff R<D)|
|13|M.T3_exact_fixed_point_zero_drift|✓ <1 ULP bracket + perm invariance (traj part corollary)|
|14|M.T3b_detReduce_splitK_exact|✓ append/split-K associativity|
|15|M.T4_concrete_d4_witnesses|✓ W_evade δ4 k10 D14 ρ=4/7; **≠ Python default 16/8/20 (P1-1)**|
|16|M.hillSat_le_id|✓ floor(2Ka²/(K²+a²))≤a — **Python map differs (P1-1)**|
|17|M.hillSat_self|✓ hillSat K K=K — **fails for Python (P1-1)**|
|18|M.hillSat_ge_of_ge|✓ K≤a⇒K≤hillSat — **fails for Python (P1-1)**|
|19|M.divFloor_add_modRem|✓ d·q+r=n, 0<d|
|20|M.modRem_lt|✓ r<d|
|21|M.detReduceVec_perm|✓ ListPerm invariance|
|22|C.causal_dag_strict_ordering|✓ depth strictly increases|
|23|C.causal_dag_irrefl_and_asymm|✓ acyclic|
|24|C.causal_step_future_independence|✓ non-anticipation|
|25|C.causal_reward_feedback_isolation|✓ ⟨rfl,rfl,rfl⟩ d-separation (valid, non-vacuous)|
|26|C.counterfactual_knockout_exact|✓ do(g=0) zeroes gate, preserves tonic|
|27|C.hormone_step_bibo|✓ α≤1024 ⇒ leaky≤hMax|
|28|C.hormone_traj_bibo|✓ inductive ∀t|
|29|C.somatic_closure_cost_bound|✓ headroom<bMin ⇒ cost≤cSafe|
|30|C.closed_pathway_zero_compute|✓ g=0 ⇒ 0 + exact partition|
|31|C.alarm_locks_risky_and_plasticity|✓ alarm≥θ ⇒ both gates 0|
|32|C.three_factor_zero_annihilation|✓ any factor 0 ⇒ 0|
|33|C.delta_w_zero_when_gate_closed|✓ alarm∨somatic ⇒ ΔW=0 ∀grad|
|34|C.lora_step_norm_bound|✓ Δ≤rhoStep|
|35|C.lora_cumulative_norm_bound|✓ ≤rhoMax ∧ ≤w0+t·rhoStep|
|36|C.atomic_rollback_exact_z|✓ zAdd_sub_cancel exact-Z|
|37|C.d3_quadratic_annihilation_z|✓ Δ³(at²+bt+c)=0 over Z|
|38|C.b2pro_pcie_and_budget_witnesses|✓ all 5 numeric witnesses recomputed correct|

**Escape scan:** 0 `sorry/admit/axiom/opaque/unsafe/partial/implemented_by/extern/native_decide/ofReduceBool/set_option/decide/omega/simp` in all 3 kernels + VerifyAxioms; `lakefile.toml` clean (no forbidden keys), `lake-manifest.json` `packages:[]`, toolchain `v4.36.0`; VerifyAxioms imports all 3 modules; live verdict `38/38 []`, `leanchecker RC=0` ×4. **Kernel soundness: PASS.** (Guard-code holes are P1-3/P2-3/8/9/10, not kernel escapes.)

### (b) Oracle-Lock G1..G6 + R5
| Gate | Verdict |
|--|--|
|G1 FM hyp-consistency|✓ exact-Q FM correct; witness [16,28] valid; **toy constraints only, not per-theorem vacuity**|
|G2 spec unambiguity|✓ Djinn ∃!y on y=(x·4)//7, 0..15; **toy spec, not theorem statements**|
|G3 kernel audit|✓ live 38/38 []; **✗ `open…in axiom` bypass (P1-3); static-only pass=True disclosed; VerifyAxioms imports not required (P2-10)**|
|G4 spec jail|✓ 7 pinned digests match SHA256SUMS; **✗ no traversal guard (P2-9), final-component O_NOFOLLOW only (P2-13)**|
|G5 DetReduce/Q_safe|✓ q_safe=29, bound 2^62, perm parity; **✗ negative-clamp overflow unchecked (P2-8)**|
|G6 typed cap/hygiene|✓ ZoneB/untyped rejected, 9 files scanned, 0 ELF/weight/CRLF; matches dir count (11−2)|
|R5 (17 controls)|✓ all genuine & caught; **gaps: no `open…in`, lakefile-key, `decide(config:=)`, `-0.0`, G4-symlink, PDF-junk controls**|
|strict_json_loads|✓ dup-key/NaN/1e999/1e-999 rejected; **✗ `-0.0` accepted (P2-3)**|

### (c) `DyadicTwoWayStoppingGate` math/stat
| Property | Verdict |
|--|--|
|Owen 2-way variance formula|✓ s_a²/na+s_b²/nb+s_ab²/(na·nb); row/col/resid scaling correct|
|Swap symmetry A↔B|✓ v_2way=119/2700 both (test+verdict)|
|Variance conservation guard|✓ rejects underestimate (vc≥v_true)|
|`_exact_q_sqrt_ceil`|✓ provable upper bound r/s≥√q|
|Normal z² table|✓ spot-checked ≥ true z; Chernoff fallback `2ln(1/2α)` provably conservative; ln-upper via alternating series valid|
|**t-inflation df/(df-2)**|**✗ invalid tail bound (P1-2); df=1,2 catastrophic, df=7 ~7% anti-conservative**|
|Bootstrap resampling|✓ exact-int 2-way pigeonhole (ca,cb multinomial), w/(na·nb)|
|Quantile rounding|✓ lo=floor (conservative lower); **✗ hi=floor anti-conservative (P2-15, cosmetic)**|
|Geometric α-spending|✓ α_k=α/2^(k+1), Σ<α; two-sided tail α_k/2; union bound valid on nested data|
|N/M edge cases|✓ na,nb≥2 enforced; **✗ small-df inflation clamped to 1 (P1-2)**|
|Stop predicate|✓ exact-Q, 0 float/0 ast.Div (AST audit genuine for 10 symbols); AND of lower bounds; tie phat=tau ⇒ no stop|
|Empirical false-safe|✓ 11/600=1.83% ≤2.5% (default config); **doc says 2.0% (P2-1)**|

### (d) P441 rate-limit / policy_ids / airlock / QSI
| Check | Verdict |
|--|--|
|`exact_div_floor` / `exact_hill_sat`|✓ floor bracket; **✗ hillSat ≠ Lean (P1-1)**|
|`detreduce_sum_vectors`|✓ order/Split-K invariant, 127-bit bound; **claim "16 perms × 5 Split-K" is 16 rotating runs, not 80**|
|Gershgorin certification|✓ rowSum16<D28, ρ=4/7, slack12; **✗ enforce_quench=False bypass unrecorded (P2-4)**|
|DI-1/DI-2/K4/P437 guards|✓ bleed=0, pre_quench, MoE/intra-loop killed, G_3(3/5)=49/25≤2|
|Anchor rollback (#6464)|✓ cumulative L1/L∞ + periodic probe, exact-Z restore, Δ³ quadratic blind|
|Zone airlock Unicode|✓ Cf/Mn/Mc/Me/U+034F/U+2800; **✗ Lo fillers + no NFKC (P2-6)**|
|**Zone airlock PDF**|**✗ header-gated + literal tokens ⇒ silent bypass (P0-1)**|
|Airlock receipt|✓ O_NOFOLLOW final, byte-cap, regular-file; **✗ forgeable self-hash (P2-5), ancestors (P2-13)**|
|Token bucket ≤5 ev/s|✓ sustained avg; **✗ sliding-window peak ~2×, capacity≤50 footgun (P2-12)**|
|policy_ids mandatory|✓ empty rejected; **✗ inline_policies=({},) bypass (P1-8)**|
|H4 zero-Claude|✓ hyphenated ids caught; **✗ `claude_3`/`claude3` bypass (P1-7)**|
|promo_budget_usd cap|✓ dry-run totals within caps; **✗ no runtime spend enforcement (P2-14)**|

### (e) Secret hygiene & exact-Q cost-cap arithmetic
| Check | Verdict |
|--|--|
|meta.txt / halo.txt access|✓ `lstat` ONLY, never opened/read/printed; `secret_read_or_printed:false`|
|Perms / type / size|✓ `0600`, S_ISREG (symlink rejected), non-empty enforced|
|Ancestor hygiene|✗ not checked in-snapshot (P2-13); relies on external `--strict-ancestors`|
|Missing ft-meta files|✓ fail-closed (StagingError, O_NOFOLLOW)|
|Missing Lean bundle|✗ HALO fail-open (P1-4); Meta presence-only (P2-7)|
|Meta tranche|✓ 3+0.60+7.20+5.20+5.50 = **43/2 = $21.50** ≤ $28 IC ≤ $93.37; band [15,25] ✓; headroom $6.50, remaining $71.87 ✓|
|Modal total|✓ 227/50+908/25+681/50+32/5 = **1522/25 = $60.88** ≤ $212; reserve $151.12 ✓|
|HALO API total|✓ 45+200+100 = **345** ≤ $500; reserve $155 ✓|
|Multipliers|✓ 40/3=13.33×, 160/3=53.33×; 3/4 savings, 4/1 matched-safe; 200/3 & 800/3 rollouts/s ✓|
|Equivalents|✓ 345·40/3=$4,600; 345·160/3=$18,400; 200·40/3=$2,666.67; 100·40/3=$1,333.33; 500·160/3=$26,666.67 ✓|
|Cross-artifact hashes|✓ oracle payload e9632887, runtime file 240fad6f/payload 867aca52, meta 6e96ee36; **✗ launch §1 a5c9e0ab/a3518066 stale (P1-5)**|

---

**Bottom line:** The formal Lean kernel and the exact-`Q` budget math are trustworthy. **Do not spend** until P0-1 (airlock PDF bypass) and the eight P1s are fixed — especially P1-6 (the runtime verification cannot even be imported/reproduced from this snapshot), P1-1/P1-2 (the runtime QSI map and stopping bound are not what the proofs/claims say), and P1-5 (the PI-facing launch table is stale). Re-run `verify_orthtriad_runtime.py`, `verify_orthtriad_oracle_lock.py --check`, and both stagers in a complete environment after fixes, and regenerate `SHA256SUMS`/launch-plan §1.

---

## 2. Panel B — `vibe` CLI (`mistral-large-4-0`, Read-Only)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`)
- **Telemetry:** `rc=0`, `elapsed=108.6s`, `8` assistant turns, `36` `read_file` tool effects (`0` bash/write)
- **Raw Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 4`)

### Verbatim Output

All files read. Audit complete — compiling the verdict.

## Verdict: `PASS` — `P0: 0 | P1: 0 | P2: 4`

No soundness escapes, false-safe statistical bugs, rate-limit/cost-cap overshoots, or secret leaks found. All 38 Lean theorems are constructive `Nat`/`Z` proofs with no `sorry`/`axiom`/`native_decide`/`decide`/`set_option`/etc.; all exact-`Q` arithmetic I recomputed by hand matches the claimed receipts.

## Findings

**P0 — none.**

**P1 — none.**

**P2 (non-blocking hardening / doc drift):**
- **P2-1 (doc drift):** `launch_plan/HALO_ORTHTRIAD_LAUNCH_PLAN.md` Section 1 table (Run 2 row) claims "`8/8` suites + `16/16` R5 controls PASS (`6/6` pytest)" — stale pre-P440 counts contradicting the same file's Addendum, both READMEs, and `STAGE1_VERDICT.json` (`9/9` suites, `25/25` R5, `11/11` pytest). Fix: update table to 9/9, 25/25, 11/11.
- **P2-2 (doc drift):** `wc-spec/experiments/dec05_orthtriad_oracle_lock/verify_orthtriad_oracle_lock.py:4` docstring says "16 R5 negative controls"; actual/verdict count is 17. Fix: docstring → 17.
- **P2-3 (parser gap):** `wc-spec/src/wc_spec/eval/oracle_lock_p435_p438.py:183-190` `_strict_parse_float` rejects `1e999` (non-finite) and underflow (`1e-999` → `ERR_JSON_FLOAT_UNDERFLOW`) but accepts `-0.0` (token allowlist includes `"0.0"` after sign strip); `-0.0` rejection exists only in `require_finite_float`, not in `strict_json_loads`. Fix: add copysign check in `_strict_parse_float`.
- **P2-4 (hygiene hardening):** `wc-spec/scripts/stage_meta_dec9_dryrun.py:113-130` and `wc-opti/scripts/stage_halo_dec13_dryrun.py:100-117` lstat the secret file only (correctly never open it) but do not check ancestor-dir symlinks/perms of `.../chabi/`; also `wc-opti/src/wc_opti/orthtriad_qsi_gate.py:536-541` scans PDF active tokens only when the `%PDF-` header is present, so a header-less blob containing `/JavaScript` passes as "text". Fix: walk ancestors with `lstat`+`O_NOFOLLOW`; scan PDF tokens unconditionally.

## Verification Matrices

(a) **Lean 38-theorem sanity & escapes:** `QuorumQuenchingSafety.lean` 8/8 constructive (T1–T5 + witnesses, AM-GM proven from scratch) — no `sorry`/`axiom`/`native_decide`/`unsafe`/`set_option`; `MultiChannelQSIContraction.lean` 13/13 (divFloor/modRem proven via fuel recursion, `detReduceVec_perm`, T1–T4) — clean; `CausalEndocrineGate.lean` 17/17 (Z-ring `zEq` congruence, DAG depth, BIBO, `atomic_rollback_exact_z`, `d3_quadratic_annihilation_z`) — clean; `VerifyAxioms.lean` `#print axioms` only, imports exactly the 3 modules; `lakefile.toml`/`lake-manifest.json` no forbidden keys, `packages: []` — **all clean**.

(b) **Oracle-Lock G1–G6 + R5:** lexer handles nested `/- -/`, `r#"…"#`, `s!"{…}"`, char literals, `«…»`; C1/C2/C4 + 23 escape-hatch regexes + import allowlist (Init-only, no mid-file) all genuine; G1 exact-Fraction FM + witness; G3 static + live `lake build`/`leanchecker --fresh` + exact 38-line `[]` parse; G4 `O_NOFOLLOW`+`S_ISREG` SHA jail; G5 `Q_safe=29`, 127-bit parity; G6 typed tokens + no-ELF walk; 17/17 R5 controls each map to a real rejection — **all genuine**.

(c) **`DyadicTwoWayStoppingGate` math/stat:** v_2way = s_a²/na + s_b²/nb + s_ab²/(na·nb) matches Owen 2-way conservative form (oracle `119/2700` verified in test); swap symmetry exact; conservation guard rejects underestimates; z-table entries ≥ true Φ⁻¹ (1.6449/1.96/2.24141/2.49771… conservative); Chernoff fallback z²=2ln(1/2α) proven valid upper bound with sound ln upper bound; `sqrt_ceil` is a true ceiling; alpha schedule α/2^(k+1), Σ=7α/8<α; stop predicate `(phat−τ)²>rad ∧ phat>τ ∧ boot_lo>τ` strictly conservative (tie at phat=τ correctly does not stop); df/(df−2) inflation ≥1 — **sound, no false-safe**.

(d) **P441 rate/policy/airlock/QSI:** token bucket capacity=rate=5, backwards clock clamped `max(0,Δt)`, post-sleep tokens exactly 0 (15 events → 2/1 s, sustained 5/1 ev/s, 64-call episode sleeps exactly 59/5 s); `policy_ids=[]`+`inline_policies=[]` → `ERR_HALO_UNLINKED_POLICIES`; rate >5 → `ERR_HALO_RATE_CAP`; H4 regex; `live_network` fail-closed in gate; Gershgorin `rho_inf=4/7`, `min_slack=12`; DI-1/DI-2/K4/P437 guards all fail-closed; airlock `O_NOFOLLOW`+Unicode+PDF+receipt — **no bypass found**.

(e) **Secret hygiene & cost caps:** both dry-runs use `os.lstat` only on `meta.txt`/`halo.txt` (regular, non-empty, `0600`, never opened); Run 1: 3/1+3/5+36/5+26/5+11/2 = **43/2 = $21.50 ≤ $28** (headroom $6.50, remainder $71.87) ✓; Run 2 Modal: 227/50+908/25+681/50+32/5 = **1522/25 = $60.88 ≤ $212** (reserve $151.12) ✓; HALO **345/1 = $345 ≤ $500** (reserve $155) ✓; multipliers **40/3** and **160/3 = (3/40·1/4)⁻¹** ✓; equiv $4,600.00 / $18,400.00 ✓ — **all arithmetic exact**.

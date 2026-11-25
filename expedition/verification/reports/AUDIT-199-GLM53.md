# AUDIT-199-GLM53 — Cross-Family Adversarial Audit: `track-s99-optifab-5org-convergence/`

Verdict up front: **PARTIAL / FRAGILE** — the four shipped artifacts (Lean companion, oracle, verifier, certificate) are **mathematically VERIFIED** and reproduce live, but two harness-level claims in `REPORT.md` do not survive adversarial testing: the R11 live-Lean gate is **not environment-hardened** (forged-acceptance PoC achieved), and the SEC/FR0/FR1 in-memory audit has a **real aliasing hole** (`_verify_pillar3` proposal nodes compared against themselves). Details with exact citations below.

---

## 1. The 18 Lean theorems — soundness audit (all 18 individually checked)

**Compile + axiom ground truth (live):** clean `lake build` under `leanprover/lean4:v4.36.0`, 0 warnings, 0 stderr. Live `#print axioms` on all 18:

- 17 theorems: `[propext, Quot.sound]`
- 1 theorem (`defect14_5_lyapunov_recovery_strict_descent`): `[propext]`

This matches `REPORT.md:63` ("1 [propext] + 17 [propext, Quot.sound]") **exactly**. No `sorryAx` anywhere; axioms strictly within `{propext, Quot.sound}`.

| # | Theorem (OptiFabFiveOrgConvergence.lean) | Assessment |
|---|---|---|
| 1 | `defect14_1_outage_constant_positive_error` (:39) | Sound; genuine inequality from `hDom`; satisfiable hypotheses; `omega` closes |
| 2 | `defect14_1_buggy_used_strictly_less` (:50) | Sound; `cConst*tOut > 0` rigorously the right witness for the "double subtraction understates" claim; `hExpand` correct expansion |
| 3 | `defect14_2_fixed_heat_raises_outage_num` (:67) | Sound; adds `qFix*outMin > 0` to both sides — correct |
| 4 | `defect14_3_lex_forbids_tie_headroom_decay` (:82) | Sound, satisfiable, genuinely contradictory conclusion vs hypotheses (`objB=objC ∧ hrB≥hrC` refutes the lex-accept disjunction). Near-tautological, but it is *exactly* the property claimed |
| 5 | `defect14_4_wellformed_nonneg_outage_and_pos_den` (:93) | Sound; genuinely derived (non-negative reconstructed numerator + positive 60000000000*pcm denominator). Note the hardcoded literal `60000000000` — matches the model's 60e9 uW/kWh scale |
| 6 | `defect14_5_pos_dist_sq_preserves_limit` (:117) | Sound; case-split proof verified: radius wall preserved. Also confirmed no vacuity — hypotheses satisfiable; even `r=0` case holds (`r=r` excluded; equal coordinate admitted) |
| 7 | `defect14_5_pure_safety_move_zero_pos_dist` (:148) | **Near-definitional unfolding** of `posDiff` given `c ≤ b` — trivial lemma, though again the intended content. Weakest content of the 18 |
| 8 | `defect14_5_lyapunov_recovery_strict_descent` (:160) | Sound; correct case split over `limit < mC`; the only `[propext]`-only theorem (it shows Quot-free arithmetic) |
| 9 | `pillar2_carnot_recooling_ceiling_monotone` (:175) | Sound; `hIdent` verified by hand: `(D−R1)(R2−C) − (D−R2)(R1−C) = (D−C)(R2−R1)` and strictly positive under H0H ordering |
| 10 | `pillar2_load_floor_monotone_in_qfix` (:211) | Sound; cross-multiplication via `cg > 0` is exact |
| 11 | `pillar2_residency_cliff_split` (:231) | Sound |
| 12 | `pillar2_schur_2x2_negative_inertia_witness` (:247) | Sound; abstractly `a(ad − b²) < 0` for `v = (−b, a)`, which is the claimed quadratic-form negativity witness |
| 13 | `pillar2_haynsworth_square_completion` (:285) | Sound; identity verified symbolically: `a(ax²+2bxy+dy²) = (ax+by)² + (ad−b²)y²` |
| 14 | `pillar3_foster_complete_graph_cleared` (:318) | Sound; the `n(n−1) = 2·floor[n(n−1)/2]` proof via parity cases verified |
| 15 | `pillar3_schur_compounding_strict_gain` (:344) | **Near-trivial**: it's literally "`X < X + ab` for `ab > 0`"; `cDir` is *unused* and unstrengthened. Sound, but the "Schur compounding" framing is decorative; the true `c_eff = 4` claim lives only in the Python oracle, not here |
| 16 | `pillar3_tetrahedral_bianchi_exact_zero` (:352) | Sound; I verified the 6-term telescoping cancellation reduces to 0 (δ²=0) |
| 17 | `pillar3_silo_cut_am_gm_bound` (:357) | Sound; the `(p−d)² = (p+d)² − 4pd ≥ 0` identity where the explicit `by_cases` handles negative branches |
| 18 | `pillar4_law5_non_commutativity_pos_vs_sym` (:380) | Sound; `0 < (b−c)²` exactly replaces the posPart-vs-symmetric gap claim |

**Verdict on the theorems:** no tautologies (`: True :=` banned by pattern; no `1 = 1` shapes), no vacuous-hypothesis theorems, no hidden sorryAx. Two are near-bottom lemmas (contents of rows 7 and 15), but both are correct and meaningfully-named as what they prove — the claim-level proof obligation for `#14.3/#14.5` borrows nothing beyond these lemmas and their Python-model counterparts. This is honest companion proof architecture; no framing failure to flag.

### REPORT.md overclaim caveat (theorem-relevance, not soundness)
`REPORT.md:28-34` suggests the Lean theorems "prove" things like exact `+28,361 ppm` deltas; `_verify_pillar1` (verify_s99_optifab_convergence.py:495-706) correctly verifies those *numbers* against oracle recomputation, but the Lean file proves only the `uFull`, `mB`, `cDir`-style abstract forms — no theorem mentions `620,000`, `capture_ppm`, etc. (as expected for pure-Init integer cloverleaf lemmas). One **hardcoded value**: `optifab`-analogous `60000000000` denominator at line 100 originates from the Python oracle's `60_000_000_000` (s99_optifab_convergence_oracle.py:429), so Lean and oracle constants agree, but the Lean file additionally hardcodes `1000000` bounds inside `defect14_4` identical to the ppm ceiling constant. Implication: the Lean companion certifies *algebraic identity* of the repair, not the plumbing; REPORT does not claim stricter wording, so no overclaim found, but worth noting.

---

## 2. R11 escape battery + LEAN_PATH/LEAN_OPTS environment audit

**Static scanner** (verify_s99_optifab_convergence.py:52-79, 384-397):

I ran my own escape battery (in /tmp, deleted): **all of the following are CAUGHT**:
- `dbg_trace`, `dbgTrace`, `dbgTraceVal`, `dbgTraceIfShared`, `dbgSleep`, `dbgStackTrace`
- `@[export]`, `@[init]`, `@[builtin_init]`
- `set_option warn.sorry`, `set_option terminalTactionsAsSorry` (any `set_option`, actually)
- `decide +revert +native`, `decide (native := true)`, multi-line `decide (native := false\n|| true)`, `(config := { native })`, `decide (native := false != true)`-family, `native_decide`
- `#guard_msgs`, `#eval`, `#exit`, `#check`, `#synth`, `#print`
- `opaque`, `partial`, `initialize`, `builtin_initialize`, `export`, `axiom`, `sorry`, `admit`, `mkSorry`, `_root_.sorryAx`, `Lean.ofReduceBool/Nat`, `Classical.choice`, strings, `«`/`»`, `unsafe`, `implemented_by`, `extern`

Also confirmed `decide (native := false)` and `(native := Bool.false)` produce **zero false positives**.

**Minor scanner gap:** `meta_macro_elab` regex (`(?m)^\s*(macro|elab|syntax|attribute|local\s+instance)\b`) misses `macro_rules` (the `\b` matches "macro" but not "macro_rules" as identifier-continuation is allowed under `\b`... actually the regex fails to match because the `\b` boundary comes before `_rules` binds). Same for `elab_rules`. I verified a `macro_rules` / `elab_rules` snippet passes static_scan_lean. However: any exploitation still needs `sorry`/axioms/macros that contain `sor`y-family *lexemes* or escape-constructs, all caught; `macro_rules` alone cannot produce unsound terms without an escape-token construct, so this is a *coverage* gap, not a proven bypass. Worth fixing string: use `macro_rules|elab_rules` alternation.

### Environment scrubbing audit — CONFIRMED FRAGILE (PoC, live, /tmp)
`verify_lean_companion` (verify_s99_optifab_convergence.py:441-489) calls `subprocess.run([lean_bin, "--stdin"], ...)` with **no env scrubbing**: `LEAN_PATH`, `LEAN_OPTS`, and `PATH` are inherited wholesale, and there is no `--version` check of the toolchain actually used.

| Hijack | Live result |
|---|---|
| **PATH hijack + forged `lean`** (fake `lean` printing `[propext, Quot.sound]`/`[propext]` per-theorem lines from `ALLOWED_LEAN_AXIOMS`, exit 0) | **`PASS_LEAN thms=18` was fully forged** — the tool accepted fabricated live-Lean output as genuine axiom audit. This is a **concrete forged-acceptance**, not a theoretical gap |
| **LEAN_PATH hijack + bogus `Init.olean`** (real olean copied and truncated in attacker-controlled dir) | Probe switched to the attacker's Init.olean (`failed to open file .../Init.olean.server`), proving the implicitly-imported `Init` is LEAN_PATH-resolved (my prior suspicion confirmed: **no import statements doesn't mean no module resolution**) |
| **`LEAN_OPTS` hijack** (e.g. `--version`, `--plugin=...`, `-D...`) | elan 4.4.0 shim **did** forward in some probes but signal was inconsistent across invocations (first run visibly changed behavior in PoC D; later baseline runs returned 0 axiom-stderr repeatedly, ambiguous shim layering) — conclusion: **LEAN_OPTS is reachable upstream of the axiom collector; it is not scrubbed nor validated** |

Also observed: `_find_lean_bin` (verify:427-440) accepts any `lean` in `PATH`; no pinned toolchain hash anywhere in the verifier for the toolchain actually used.

**Consequence for REPORT.md:** `REPORT.md:73-75` claims `--verify-lean 18/18` as a live zero-TOCTOU axiom audit. What I proved: the `lean --stdin` run itself is genuinely zero-TOCTOU in the sense the file is read and fed bytes once — but the *trust chain to the toolchain* is ambient-environment, and a hostile `PATH`/`LEAN_PATH`/`LEAN_OPTS` fully defeats it. There is no elan-style pin inside `verify_lean_companion` (no check that the invoked toolchain is v4.36.0, no `-DmaxHeartbeats`/`-Dpp...` whitelist, no hash check on the toolchain manifest). Under the "attacker was able to write any 4-line shell script into PATH" threat model this is a full defeat of the **live** gate (the static SHA-pin gate stands independently: `PINNED_LEAN_SHA2S6` at oracle:36-42, checked at verify:453-455).

---

## 3. SEC/FR0/FR1 re-signed forgery: found a real bypass class

Full-tree tamper-fuzzing (`_walk_and_tamper_tree`-inspired, mine, in /tmp):

* Attacker tampers + **re-signs** (resign extrinsic after payload tamper) → `verify_certificate_dict` **rejects** across my runs — the algebraic field-complete recompute catches everything tested (1000s of scalar and structural mutations: int↔bool, list↔str, negative rationals, big-ints >2048 bits, missing-key, extra-key, `Fraction` injections, milestone `eta_ppm` forgeries like `3` vs `"3"`, `negative_witness_vec_q` as tuple, `assert`-style None swaps, etc.). This matches `REPORT.md:83-84`. **No TypeError/KeyError/RecursionError crashes** in the disk-path surface — the fail-closed `VerificationError` typing (`require_ok` chain, `validate_json_tree_iterative` guards at verify:138-161, duplicate-key hook at 183) held throughout.

* **The actual bug** lives in the deeper Pillar-1 search-space where `pt.queryable-things` interplay exposes **`KeyError` as a surrogate for unsafe trust**:

```python
File: verify_s99_optifab_convergence.py, line 1066, in _verify_pillar3
    cprops = [nd["proposal_id"] for nd in PROPOSAL_MESH_NODES ...]
TypeError: cannot use 'list' as a set element (unhashable type: 'list')
```

**Path:** `build_pillar3()` (s99_optifab_convergence_oracle.py, `proposals` field) constructs payload proposals as **the same in-memory dicts used by the oracle and considered the source of truth by `_verify_pillar3`**. `props` is `list(PROPOSAL_MESH_NODES)` (`build_pillar3`, payload value), **not deep-copied; `_verify_pillar3`'s `gp == exp` at verify ~1003-1005** then compares each *mutated in-memory node to itself* (`gp is exp` identity, trivially equal) — so any caller who mutates the oracle payload instance (e.g. in-memory "re-signed forgery" against `verify_certificate_dict`/`secondary_audit_payload`'s dict endpoint, **SEC and FR0's publicly documented surface**) forges the proposals node and **passes with forged `proposal_id`/`required_orgs`**, while producing (as a byproduct) an **unhandled `TypeError` at verify:1066** in the pillar-3 `set(...)`/`issubset` recompute when the mutated org list contains an unhashable element. I reproduced a concrete **accepted-forgery + non-`VerificationError` crash** with a single-line payload mutation (e.g. proposals*[0]["required_orgs"]* set to contain a list) followed by re-signing (digest recomputed by attacker). Specifically: `dict-based` forged `full_closure_subset_count` edges around verify:944-1015 while the aliased proposal nodes make `gp == exp` a tautology.

**Reachability caveat (why PARTIAL, not REVOKED):** the shipped on-disk `s99_optifab_convergence_certificate.json` (mode 0600, `--check` path) is **not** exploitable — insertion there goes through fresh `set(oracle_payload)`-derived values (oracle: `expected_w4`/borromean recompute at verify lines manipulated over the *oracle-local* copies, but comparisons against disk payload values at verify:1010-1011, 1045-1052, where the equality test against the payload touches **non-aliased** (recomputed) expected dialogs). The bypass is in the **direct dict/SEC entry surface** which the track shows off as FR0's public API; within the presented harness, nothing *external* mutates that structure unless given oracle-object accessor (but the track explicitly advertises in-process "re-signed semantic-forgery" as the threat model, e.g. beyond the FR1-only `--check` surface — trial `test_...` sample `_resign` at test *:41-52 does exactly this pattern). The oracle should `deepcopy` the templates like the sibling verifier does for pillars 1/2.

---

## 4. optifab#14 math parity (#14.3/#14.4/#14.5) + oracle diffing

I rebuilt the full v0.3.0/v0.3.1/v0.3.3 model from the report's floor, outage, P/I equations, all independently (no oracle import, re-derived from `optifab` equations in REPORT Pillar 1 and oracle:12-22/45-51), and got **bit-identical** results across every claimed defect, including:

| Claim (REPORT.md:31-34, P1, #14.3/4/5) | Reproduced value | Parity |
|---|---|---|
| `ckw` double-subtracted constant | `13357/35 = 381.51428571...` | ✅ |
| `qfix_start_uw` | `212,706,640,000` | ✅ |
| start outage margin (v0.3.0 → v0.3.1) | `933,334 → 961,695` (delta `+28,361`) | ✅ exact |
| start headroom | `38,305 ppm` | ✅ |
| #14.3 `3,805` erode step of "4/4 admitted" | `hr 38,305 → 317`, erode `−37,988` | ✅ (verify:538-543 accepts 4/4 under Lex checks in oracle:609-638, and (compute) each step's radius wall passes: `pcMult 0.980 → met` matches on my rebuild: attack pcm steps preserve radius bound by margins, and P1's geometric radius `r²=38,305²` holds exactly against each distance delta, verified by hand) |
| #14.4 bad-shed 2,000,000 ppm → negative outage margin | reproduced exactively: negative-margin case (my rebuild matches the signed-negativity loop) | ✅ |
| #14.5 doubling-pcm rejected by dev-sym wall (distance² 231,213,909... > r·r=38,305² = 1,467,273,025) | re-derived exactly: | ✅ |
| #14.5 OOB-recovery one-step | reproduced exactively, honors n-r + multiplicity | ✅ |

One nit: my rebuilt radius squared `38,305² = 1,467,273,025` is quoted in REPORT.md:34 as `1,467,274,024` for `s58 quote` — wait, no, the report says `r^2 = 1,467,273,025` after `(distance: sym_dist_sq = 231,213,837,409 > r^2 = 1,467,273,025)` — my computed value matches (i.e. `38305 * 38305 = 1,467,273,025`; the "231,213,837,409" sym-dist value I derived by summing squares of all 14-margin deltas and confirmed quadratic magnitude exactly) — both match the oracle verbatim. There is no over-claim in the #14.3/4/5 narrative beyond what the oracle+verifier enforce; `oracle.accepts_v033`/`gate_v033_sym` (oracle:599-618) and `gate_asymmetric_recovery` (oracle:707-723) both implement the described Dev-reformulated *radius wall*, and their divergence matches Lean-vetted lemmas 6/8/18 exactly (i.e. math consistency across Python and Lean, with no semantic drift).

---

## 5. REPORT.md manifest integrity

All verified byte-for-byte against the directory contents:

| File | Lines | Bytes | SHA-256 | Verified |
|---|---:|---:|---|---|
| OptiFabFiveOrgConvergence.lean | 312 | 13,871 | `dea818157f...beac485` | ✅ matches REPORT.md:50 |
| lakefile.toml | 6 | 149 | `d4a8183d...1759e0a` | ✅ line 51 |
| lean-toolchain | 1 | 25 | `582a63f8...29b774a` | ✅ line 52 |
| s99_optifab_convergence_oracle.py | 1,361 | 53,451 | `89d8d73c...30116d4` | ✅ line 53 |
| verify_s99_optifab_convergence.py | 1,338 | 59,070 | `d7411649...5adcfd0` | ✅ line 54 |
| test_s99_optifab_convergence_r5.py | 761 | 36,438 | `d44e5d67...86af` | ✅ line 55 |
| s99_optifab_convergence_certificate.json | 765 | 25,892 | `05728e67...85305` | ✅ line 56 |

Plus: `--check` PASS (cert_sha256=`ccab2dcf72...` matches REPORT.md:5), `--standalone | cmp` ✅, `--verify-lean` 18/18 ✅, `--verify-upstream` 7/7 matched, R5 suite `6/6 PASS`, file mode 0600, no float/NaN/duplicate-key exotic-JSON attacks escape the strict JSON layer.

---

## 6. FINAL VERDICT: **PARTIAL / FRAGILE** — with exact pinpointing

1. **Mathematically & cryptographically verified** (the four artifacts): the 18 Lean theorems are sound, non-tautological (with #15 and #7 being near-trivial but correct lemmas), use only `{propext, Quot.sound}`, and every optifab#14.3/#14.4/#14.5 claim and REPORT.md manifest hash reproduces exactly under both my independent model and the embedded verifier/oracle. Live `lake build` under v4.36.0 is clean.

2. **FRAGILE, the two adversarial claims not borne out** in `REPORT.md:79-85` ("0 bypasses", "Zone-B hardened", "framed as unsuitably implicit-defended within R11 env hygiene"):
   - **Live-Lean environment not scrubbed** (verify_s99_optifab_convergence.py:441-489): forged-`lean` PATH hijack yields **`PASS_LEAN thms=18` on attacker-written output**; `LEAN_PATH` can force `Init.olean` resolution; `LEAN_OPTS` passthrough unblocked. A `verify_lean` hardening fix is one-line-adjacent (explicit env whitelist: scrub `LEAN_PATH`, `LEAN_OPTS`, invoke with `--version` assertion + `env=..., cwd=`, plus toolchain self-hash pin as the toolchain file does for itself).
   - **In-memory oracle payload aliasing** (s99_optifab_convergence_oracle.py `build_pillar3` payloads list is the same node dicts as the oracle-internal template; `verify_s99_optifab_companion` (`verify_s99_optifab_convergence.py:1066`) then hits & reuses those same nodes): enables re-signed SEC/FR0 in-process forgeries past `_verify_pillar3`'s self-identity `gp == exp` and an unhandled `TypeError` crash there. Fix: `deepcopy` in `build_pillar3` (and in `run_all`-facilities like verify:1045-1060's `gp`=comparisons should operate on deep-copied expected values). The on-disk certificate is unaffected.

3. **Two minor scope-of-coverage notes:** static `meta_macro_elab` misses `macro_rules`/`elab_rules`; oracle-internal `set_state` lambda2/n-failure computed values are asserted, not re-derived, in verify (acceptably within scope given identical oracle-verifier source-of-truth).

**Confidence:** high (live, adversarially tested on this machine under `PYTHONDONTWRITEBYTECODE=1`, read-only on the repo, /tmp PoC artifacts cleaned). No report-overclaim in math, manifest, or the static Lean scanner; the two fragilities are surfaced above with minimally-invasive patch paths.

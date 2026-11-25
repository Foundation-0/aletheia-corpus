All evidence is in. Here is the complete audit report.

---

# AUDIT-186R2-GLMFLASH — Track S86 Sovereign 8 GiB Fourth-Order Stack

**Audited path:** `track-s86-sovereign-8gb-fourth-order-stack/` (the path named in the task, `.../track-s86-sovereign-stack-8gb-unlock/`, does not exist; this is the only S86 track in the repo).
**Method:** strictly read-only. Commands used: file reads, diff/grep, integer/Fraction recomputation, the verifier's own read-only modes (`--check`, `--standalone`, `--verify-lean` — the latter writes only to a tempdir), and in-memory regex PoCs against `verify_s86_sovereign_stack._LEAN4_BANNED_RE`. No repo file was modified or deleted; all pre-existing SHA-256s and mtimes were re-verified unchanged after the audit.

## A. Live kernel & gate results (hands-on)

| Check | Result |
|---|---|
| `--check` (full pure-Z/Q replay) | PASS, `certificate_sha256 = f891504...` |
| `--standalone | cmp` vs on-disk cert | bit-identical |
| `--verify-lean` on real Lean 4.36.0 (`611c117bfaf7...` release) | **17/17 compiled, zero stderr, zero warnings** |
| Live `#print axioms` | **9 theorems `[]` + 8 `[propext]`-only; 0 `sorryAx`, 0 `Classical.choice`, 0 `Quot.sound`** — exactly the 9/8 split REPORT.md §6 claims |
| 6 upstream certificate pins (S73/S77/S78/S79/S80/S83) | all 6 SHA-256s byte-verify against the sibling-track files |
| mlos receipt inner `receipt_sha256` | authentic: = SHA-256 of canonical receipt JSON minus the field (recomputed, exact match) |

## B. (1) Theorem-by-theorem soundness / non-triviality

`SovereignStackFourthOrder.lean` (353 lines, SHA `109458fd...`, matches cert pin). All statements I re-derived by hand/integer arithmetic; none is false, none is vacuously satisfiable-without-content in the "antecedent unsatisfiable" sense (every hypothesis set admits instantiations). Line numbers below are theorem starts.

| # | Line | Theorem | Verdict |
|---|---|---|---|
| 1 | 74 | `borromean_4way_vram_fit_universal` | **Substantive, sound.** Real multi-step derivation of 3 conclusion inequalities from the 4-way fit hypotheses. |
| 2 | 109 | `borromean_4way_strict_headroom_universal` | **Substantive, sound.** Genuine truncated-subtraction monotonicity via `nat_sub_lt_sub_left_axfree` (l.43) — nontrivial on Nat. |
| 3 | 128 | `cce_det_partition_conservation_universal` | **Trivial.** `add_comm`/`add_assoc` only. The models are `lsePartition s z = s*z`, `lseMerge a b = a+b` (l.18–21): no log-sum-exp exists anywhere; "LSE partition conservation" is a name, not formalized content. |
| 4 | 137 | `cce_atomic_cas_rounded_non_associativity_universal` | **Substantive, sound.** The only theorem with real mathematical content beyond rewriting: for all q ≥ 2, quantum rounding is non-associative with exact endpoints `= q` vs `= 2*q`. PoC-verified at q = 2. Best theorem in the file. |
| 5 | 169 | `cce_det_fixed_order_zero_drift_universal` | **Vacuous.** Conjunct 1 is `A = A` (term reflexivity, provable for *any* expression); conjunct 2 is the definitional equation of `foldTiles` (l.28). The load-bearing claim — drift-freedom across *different* reduction orders — is not formalized at all. The single weakest theorem. |
| 6 | 176 | `cce_logit_memory_compression_universal` | **Substantive, sound** (8NBv ≤ 4NV given 2Bv ≤ V, N ≥ 1). |
| 7 | 196 | `csr_safe_crossover_dominance_universal` | **Trivial.** Hypothesis equals conclusion modulo `Nat.mul_add`. The actual S79 M=5/4 parametrization appears nowhere. |
| 8 | 205 | `csr_one_over_160_fifth_power_cap_universal` | **Near-vacuous.** Conclusion = hypothesis verbatim (32·nnz·5 ≡ 160·nnz) + the bare numeral `4*3125 < 16807` (12500 < 16807 = (7/5)⁵·3125). The 1/160 ceiling is never connected; it lives only in the name/comment. |
| 9 | 215 | `csr_high_sparsity_phase_reversal_universal` | **Substantive, sound.** |
| 10 | 229 | `joint_mdl_bpw_rank_unlock_universal` | **Near-vacuous.** Conclusion embeds hypothesis `hFree` verbatim; only new fact is `rBase < rBase + dR` given `1 ≤ dR`. |
| 11 | 240 | `joint_mdl_breakeven_horizon_dominance_universal` | **Substantive, sound** (correct use of truncated subtraction via `hK : Khigh ≤ Klow`). |
| 12 | 254 | `joint_mdl_csr_kl_drop_extends_horizon_universal` | **Substantive, sound** (via `nat_sub_lt_sub_right_axfree`, l.63). |
| 13 | 266 | `t3_blowup_simultaneous_triangle_flip_universal` | **Sound but understated.** Content is `Nat.sub_lt` ("you consumed N−2 of F, so fewer remain"). Nothing about triangles, K₈, or the number 6 is provable from the statement — that lives in comments/labels only. |
| 14 | 275 | `t3_blowup_schur_conductance_strict_lift_universal` | **Trivial.** Strict monotonicity of `*` and `+` on Nat. |
| 15 | 283 | `mellin_glu_csr_carry_margin_preservation_universal` | **Modest.** Conclusion repeats both hypotheses; only `eCsr < eBlind` is derived. |
| 16 | 298 | `borromean_4way_non_degeneracy_universal` | **Trivial but honest** — 16-case Bool rfl bashes of the gate (l.33). |
| 17 | 317–333 | `rtx3080_sovereign_stack_live_witness` (single `decide`, l.333) | **Sound, faithful.** All 15 conjuncts independently recomputed true in exact integer arithmetic, and every numeral matches the oracle anchors, which in turn match the empirical JSON and REPORT (Δ compression = 8.3654, ρ_s = 128449/25690112, crossover 13514048940/15670948291 = 0.8624, leverage 2.0288×/7.6903×, lifts 1.1097×/1.0631×, losses 2,071,853,638 → 1,052,227,855 = 49.21% drop, P₁ = 36 layers × 51,968 = 1,870,848 — all exact). |

**Bottom line (1):** no unsound or forged theorem. But of the "16 universal" theorems, roughly 6–7 (T3, T5, T7, T8, T10, and weakly T13/T14) certify little or nothing beyond their own hypotheses; T5 in particular is a tautology. The theorem *names* over-claim relative to the Pareto of what the *statements* prove — a decoration gap, not a soundness violation, because every statement is literally true and axiom-free.

## C. (2) R11 static escapes in the .lean — exact line numbers

Scanned every class: none present.

| R11 class | Occurrences in .lean |
|---|---|
| `dbg_trace` / `dbgTrace*`, `dbg_sleep`/`dbgSleep`, `dbg_stack_trace`/`dbgStackTrace` | none |
| `@[export]` / `@[init]` / `@[builtin_init]` attribute forms | none (grep `export|init` — zero hits) |
| `warn.sorry`, `sorry`, `admit`, `sorryAx` | none |
| `terminalTacticsAsSorry` | none |
| `decide +revert +native`, `config := { native }`, multiline `native :=` | only `decide` at **line 333** (plain, terminal, last proof step) |
| `#guard_msgs` | none |
| `opaque` / `partial` | none |
| `initialize` / `run_cmd` / `set_option` / `axiom` declarations | none |
| `#print axioms` | lines **337–353** (allowed by design; required by the static gate) |

## D. (3) SEC / FR0 gaps and REPORT-vs-code discrepancies

**D1 — Structural (most important finding).** `verify_certificate_dict --check` (`verify_s86_sovereign_stack.py:899`; `_load_static_track_artifacts:873`) performs "full replay" by rebuilding the certificate **from `s86_sovereign_stack_oracle.PINNED_LIVE_ANCHORS` — hardcoded Python constants** — and comparing hashes. The empirical JSON (`:888`) is parsed and the parsed object **is discarded**; only its SHA-256 is pinned. The mlos receipt is never parsed at all (only hashed). So the certificate attests the *oracle's constants*, and the measurement file's only binding is its file hash; the two are never cross-checked by the tooling.

**PoC (already demonstrated live):** `--check` returned PASS (rc=0) on a receipt containing genuine IEEE-754 floats (`power_draw_w: 13.33`, `duration_ms: 1146594.187`) while `parse_strict_json_bytes` raises `FLOAT_FORBIDDEN` per the "zero IEEE-754 floats" contract (verifier `:405`). Concrete proof the receipt's *content* is outside the verification surface. In consequence, if pillar numbers in the JSON ever diverged from the oracle anchors, `--check` would still pass. My own audit cross-check found **no divergence** (119/119 anchor values located: 116 in the empirical JSON, 2 under different keys in the receipt, P₁ = 1,870,848 architecturally derivable), so this is an architectural trust gap, not an actual discrepancy today.

**D2 — Static-gate hardening gaps (regex `_LEAN4_BANNED_RE`, `verify:236`), PoC'd in-memory.** With the theorem-presence preconditions removed, the regex alone:

| Synthetic source | Regex result | Expected (R11) |
|---|---|---|
| `@[export foo] def f : Nat := 3` | **PASSED** | BLOCKED — escape class uncovered |
| `@[init] def f : IO Unit := pure ()` | **PASSED** | BLOCKED (only bare `initialize` is caught) |
| `@[builtin_init] def f : IO Unit := pure ()` | **PASSED** | BLOCKED |
| `dbg_sleep 100` | **PASSED** | BLOCKED (only `dbg_trace` is in the regex) |
| `dbg_stack_trace` | **PASSED** | BLOCKED |
| `theorem t : P := Classical.choice` | PASSED | acceptable only under `--check` (lean-less); caught live — and the live run I executed is clean |
| `decide (native := true)`, `(native := false \|\| true)`, `+native`, `config := { native }`, `#guard_msgs`, `opaque`, `partial`, `sorry`, `sorryAx`, `axiom`, `#eval`, `native_decide`, `set_option ...AsSorry` | BLOCKED | correct — the advertised 6-escape `decide (native := ...)` hardening genuinely works, incl. multi-line and `Bool.false || true` |

Since the frozen `.lean` is clean (§C), these gaps are latent-risk only — but they contradict the REPORT's blanket claim that the gate "Blocks all 15 escape classes."

**D3 — REPORT.md §8 frozen-manifest is stale for exactly two rows** (all other rows — lean 17,493 B/`109458fd...`, lakefile, toolchain, mlos, empirical, cert — byte- and hash-verified exact):
- `verify_s86_sovereign_stack.py`: REPORT says 1,061 lines / 51,553 B; actual **1,078 lines / 53,137 B**.
- `test_s86_sovereign_stack_r5.py`: REPORT says 746 lines / 47,127 B; actual **803 lines / 51,574 B**.
These two files also appear in no hash pin (cert pins `.lean`/toolchain/lakefile/empirical/receipt only), so the shipped file set is not fully attested — consistent with the files being edited after the hash manifest was written (mtimes 23:49 vs REPORT 23:12).

**D4 — Unverifiable claims (external-harness, not contradictions).** §7's "82/82 ZBF", "227/227 aletheia-fast-mutate", "86/86 BoolOp" depend on toolchains not present in the repo; likewise the mlos receipt (`clean_hardware_run: true, exit_code 0`) is the only evidence of bare-metal provenance — the certificate chain has no cryptographic path from it to the GPU numbers beyond the receipt's own self-hash. The elapsed-time story is coherent (receipt 03:29:49→03:48:55 UTC ≈ 1,146.6 s = `duration_ms`; empirical `elapsed_us` 1,104.5 s is the harness interior).

**D5 — Audit trace disclosure.** My module-import inspection created `__pycache__/` (2 files, `s86_sovereign_stack_oracle.cpython-314.pyc` 36,418 B, `verify_s86_sovereign_stack.cpython-314.pyc` 76,973 B, 01:38). I left it in place rather than delete (read-only mandate). All 11 audited artifacts have byte-identical content and pre-audit mtimes; hashes I published above were recomputed post-run and are unchanged. REPORT's "0 `__pycache__`" claim refers to its own pre-freeze audit and is otherwise a naming artifact issue only.

## E. Honest verdict

**SOUND — PASS with findings. No forgery, no sorry/axiom leakage, no numerological mismatch anywhere in the certification chain; one real architectural trust-structure weakness and one stale manifest.**

- The Lean companion is genuinely 17/17 under a real Lean 4.36.0 kernel with the advertised axiom profile, and Theorem 17's 15 conjuncts are exactly true integers matching the frozen empirical data — I verified this independently of both `decide` and the oracle.
- No SEC/FR0 semantic forgery was found *in the present artifacts*; the findings are (D1) the replay path is self-referential through hardcoded anchors and never binds measurement content, (D2) four R11 escape classes pass the advertised static gate, (D3) two stale manifest rows, (D5) one stray `__pycache__` from my own tooling.
- Content-honesty caveat for the record: T3/T5/T7/T8/T10 are sound-but-near-vacuous numeral-ish universals, so the file's rhetorical claim of "16 universal laws" overstates the ~7–9 substantive ones; Theorem 17 is the load-bearing witness and survives scrutiny.

Recommended remediation (for the board, not executed): parse-and-crosscheck the empirical JSON content against `PINNED_LIVE_ANCHORS` inside `--check`; add `@\[export\]`, `@\[init\]`, `@\[builtin_init\]`, `dbg_sleep`, `dbg_stack_trace`, `dbg_trace_if` to the banned regex; refresh §8's two stale rows or hash-pin the two Python files.

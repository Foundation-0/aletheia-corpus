# AUDIT-200-ML4 — Final Report: `track-s100-tokenpage-abios-scry-and-m1max-handoff/`

**Scope & method.** Strictly read-only on `[REDACTED_SECRET:unix_home_path]/Projects/expedition` (no file in the track was created/edited/deleted; all PoCs ran from copies in `/tmp/audit200`, which still holds only scratch copies + PoC scripts). Executed live: `lean` v4.36.0 (611c117b) on a copy of `TokenpageAbiosHandoff.lean`, the verifier's own `verify_lean_proof` / `build_certificate_envelope` / `check_certificate_file` / `audit_lean_source_static` imported from `/tmp` copies, an R11-escape battery (43 cases), and env probes (`LEAN_OPTS`, `LEAN_PATH`) against the real binary. SHA-256 of all artifacts compared against REPORT.md claims.

---

## Part 1 — The 18 Lean theorems: **VERIFIED by execution**

`lean TokenpageAbiosHandoff.lean` (v4.36.0): **exit 0, stderr empty (0 warnings), 0 errors**. `#print axioms` output exactly matches REPORT.md §5: `codec_roundtrip_noninjectivity_obstruction_universal` → `[]`; the other 17 → `[propext]`. **No `sorryAx`, no `Classical.choice`, no `Quot.sound`, 0 imports.** File SHA-256 = `f2300ddf230a…699e` = `EXPECTED_LEAN_SHA256` (oracle line 47) = REPORT claim. The verifier's own gate passes: `verify_lean_proof(...)` → `theorems_verified: 18, zero_axiom_theorems: 1, axioms_used: ['propext'], imports: []`, and `audit_lean_source_static` on the real file → `clean: True`.

Per-theorem semantic audit (all kernel-checked, so all *sound*; flags are about content strength, not correctness):

| # | Theorem | Verdict |
|---|---|---|
| 1 | `bpe_cross_tokenizer_tax_dominance_universal` | Sound; exact Nat algebra (hEn1/hEn2 make the truncated subtractions positive) |
| 2 | `vocab_tax_times_translation_loss_compounding_universal` | Sound; true ∀m induction from `tAr·r < tEn·d`, `0<r<d` |
| 3 | `simplex_retention_decay_amplification_universal` | Sound; both conjuncts real (second ⟺ r<d after cancellation) |
| 4 | `glyph_multitoken_penalty_and_reserved_collapse_universal` | Sound; 3 strict/identical conjuncts |
| 5 | `representation_vs_readout_gauge_gap_universal` | Sound, but conjunct `0 < gTrue` is a **trivial restatement of hypothesis `hgPos`** (~line 262); other 3 conjuncts genuine |
| 6 | `codec_roundtrip_noninjectivity_obstruction_universal` | Sound, meaningful, the only 0-axiom theorem |
| 7 | `vocab_surgery_breakeven_turn_threshold_universal` | Sound; the comment's "EXACT smallest n*" is actually proven (`(n*−1)δ ≤ c < n*δ`) |
| 8 | `vocab_param_overhead_tied_vs_untied_universal` | Sound; first conjunct `pBase < pBase + K*d` is **trivial** given `0<K·d`; 2× scaling conjuncts real |
| 9 | `token_embd_row_norm_dpi_preservation_universal` | Sound but **near-tautological**: pure distributivity + positivity; hypothesis `hV` is unused (`have _ := hV`, ~line 355). The "DPI ratio = 1" reading is a modeling interpretation in the comment, not the statement |
| 10 | `token_embd_spike_dpi_amplification_universal` | Sound strict inequality; "DPI>1" is comment-level interpretation |
| 11 | `householder_appended_token_isometry_universal` | Sound; exact s²-scaled isometry + involution on cleared-denominator integers; kernel-verified |
| 12 | `abios_setup_amortization_crossover_universal` | Sound given hypotheses |
| 13 | `m1max_unified_memory_dual_load_residency_universal` | Sound; headroom identity + spill positivity |
| 14 | `inkling2_loop_core_contraction_vs_expansion_universal` | Sound; h2 ⟺ p<q after cancellation |
| 15 | `parallel_window_sampling_speedup_bound_universal` | Sound; `M ≤ W·ceilDiv`, `ceilDiv < M` for M,W ≥ 2 |
| 16 | `siliquant_hadamard_colscale_commutator_universal` | Sound; Frob² = 2(d1−d2)² exactly (matches 98 for diag(8,1), consistent with M1-H3) |
| 17 | `cross_host_kv_transfer_breakeven_universal` | Sound in both directions |
| 18 | `four_handoff_borromean_fail_closed_universal` | **Tautology by `cases <;> simp`** — by design (gate-logic spec); not an overclaim since it certifies the accept predicate only |

**REPORT.md overclaims found:** one arithmetic slip — §2.4 claims gauge gap `490859/1149000`; the exact value (verifier: `exp_gap = Fraction(1132,1149) - Fraction(558,1000)`) is **490858/1149000** (1132000 − 558·1149 = 1132000 − 641142 = 490858). The `0.4272` dec4 is correct. Everything else checked out: `18/18 ∀`-closed, 0 imports/warnings, `1 [] + 17 [propext]`, SHA pins, N*=3 packet break-even, break-even table (7/4/3/2/5/2 = setup//delta+1), DPI spike `16·tot/(tot+15)` = 15.9984× at tot=152064, `||[H₂,diag(8,1)]||²_F = 98`, EDGE-H1 L*=3 and 8.6732× — all reproduced arithmetically from oracle constants. Note M1-H3's "62.73 GB" includes an unstated 3 GB OS overhead (5.93+53.80+3.00); internally consistent (headroom 1.27 GB).

---

## Part 2 — R11 escapes & env scrubbing: **PARTIAL / FRAGILE**

Executed battery against `audit_lean_source_static` (verify_s100_tokenpage_handoff.py:113–160, 1440s): **all caught** — `dbg_trace`, `dbgTrace`, `dbgTraceVal`, `dbgTraceIfShared`, `dbgSleep`, `dbgStackTrace`; `@[export]`/`@[init]`/`@[builtin_init]`/`@[extern]` (also spaced/multiline); `warn.sorry`, `debug.terminalTacticsAsSorry`/`skipKernelTC`/`byAsSorry`/`proofAsSorry`; `decide +native` (incl. multiline), `decide (revert …)`, `config := { native := true }` (incl. shorthand `{ native := b }` and multiline); `#guard_msgs`; `opaque`; `partial def` (incl. multiline); `_root_.sorryAx` and `Lean.sorryAx`; `sorry`, `axiom`, `native_decide`, `unsafe`, `macro`; quotes/guillemets banned (string-hiding fails); `import` caught; unterminated block comment caught. Scanner gaps found: `# eval` / `# guard_msgs` **with a space after `#`** pass the regexes — but Lean itself rejects `# eval` ("unexpected token '#'", executed), so not exploitable; generic `set_option maxHeartbeats 0` passes (DoS only); `noncomputable … Classical.choice` passes static but is caught by the live axiom gate (only if that gate is genuine — see below).

**Env scrubbing: NOT performed.** `verify_lean_proof` calls `subprocess.run([lean_bin, "--stdin"], input=source, …)` (~line 1503) **with no `env=`**, so `LEAN_PATH`, `LEAN_OPTS`, `HOME`, `PATH` are inherited. `resolve_lean_binary` (~line 1466) honors **`ALETHEIA_LEAN_BIN`** and then `PATH`, and **never checks the binary is actually Lean 4.36.0** (no `--version` comparison against `lean-toolchain`). Executed env probes: `LEAN_OPTS="--version"` and `LEAN_OPTS="-Ddebug.skipKernelTC=true"` did **not** alter `lean --stdin` behavior (a false `native_decide` still errored) — so `LEAN_OPTS` is *not* an escape for the bare `lean` binary (only `lake` reads it). `LEAN_PATH` is inherited module-search path (shadowing probe interrupted, but inheritance is confirmed by the missing `env=`).

**Concrete PoC (code-confirmed acceptance criteria):** a fake `lean` on `ALETHEIA_LEAN_BIN` that exits 0 with empty stderr and prints the 18 lines `'S100….thm' depends on axioms: [propext]` (×17) plus `'…codec_roundtrip…' does not depend on any axioms` in `EXPECTED_LEAN_THEOREMS` order satisfies every check in `verify_lean_proof` (~lines 1503–1547: returncode==0, stderr=="", per-line regex match at 1520–1545, axiom ⊆ {propext}, tuple order == EXPECTED at 1547). Since the CLI pins the *source* SHA (`enforce_s

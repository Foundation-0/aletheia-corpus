# S102 Pre-Freeze Audit — Defect Checklist

**Verdict: PASS with 4 defects (1 documentation, 1 hardening gap, 1 crash class, 1 missing artifact). No forgery bypass, no math fabrication, no dataset copies. Repo untouched; all checks ran with `-I -B` / scrubbed env.**

## Clear

- **D1 — Grok 4.7's inertia-order note: factually CONFIRMED, but S102's documentation requirement is NOT met.**
  `s102_malecns_connectome_oracle.py:347-352` (`inertia_from_pivots`) returns `[n_pos, n_neg, n_zero]` = **[n₊, n₋, n₀]**; S99's `track-s99-optifab-5org-convergence/s99_optifab_convergence_oracle.py:446` returns `(pos, zero, neg, pivots)` = **[n₊, n₀, n₋]**. Internally S102 is self-consistent (`verify_s102_malecns_connectome.py:655-679` interprets `[4,2,0]` as 4-pos/2-neg in the same order), but a cross-track comparison would silently permute the triple. Grepped all track files, the Lean docstrings, and the certificate JSON: zero mentions of S99, "convention", "order", or the divergence. The Lean Krein docstring (`DrosophilaConnectomeOperators.lean:353-356`) documents only `(n_pos ≥ 1, n_neg ≥ 1)` bounds. An explicit note must be added before freeze.

- **D2 — Incomplete Lean env scrubbing in the live kernel path.**
  `verify_s102_malecns_connectome.py:507-509` scrubs only `LEAN_PATH`, `LEAN_OPTS`, `LEAN_SYSROOT`. `ELAN_TOOLCHAIN`, `ELAN_HOME`, `LEAN_CC` pass through, and `resolve_lean_executable` (`verify:444-453`) prefers elan's shim (`~/.elan/bin/lean`) — a hostile `ELAN_TOOLCHAIN` selects an arbitrary toolchain for the live `#print axioms` attestation, defeating its purpose. The test suite enforces exactly the same 3-var subset (`test_s102_malecns_connectome_r5.py:802, 814-817`). (LEAN_SYSROOT is not a var elan/lean consumes; the three real knobs are missing.)

- **D3 — 5 reachable raw-crash paths (TypeError/KeyError) in the secondary auditor.**
  `main()` catches only `oracle.S102Error` (`verify:946`); the following evaluate values before typed checks, and I confirmed each live via a re-signed malicious cert:
  - `verify:626` — `p1["dale_signed_synapses_total"] > 0` with str value → raw `TypeError`.
  - `verify:664` — `Fraction(sch["trace_L_BB"], 1)` with str value → raw `TypeError`; missing key → raw `KeyError` (no key-set check on the `schur_complement_io_boundary` sub-dict; only p2's top level is checked at `verify:648`).
  - `verify:728` — `p4["honest_novelty_scope"]["n2_open_claims_count"]` with str → raw `TypeError`.
  - `verify:706/711` — p3 sub-dict (`fruitfly_calculator` etc.) as str → raw `TypeError`.
  These fail closed (nonzero rc, traceback) — they are robustness/integrity-of-output defects, not bypasses. The T05 forgery suite mutates only with same-typed values, so it cannot see them.

- **D4 — REPORT.md does not exist** in `track-s102-drosophila-malecns-connectome/` (or in `publish/aletheia-corpus/expedition/`). Overclaims are therefore auditable only against the Living Ledger, whose S102 claim (`EXPEDITION_LIVING_LEDGER.md:7`, "0 copies inside!") checks out. A pre-freeze REPORT.md is missing.

## Verified clean

- **Lean theorems (18) — no tautologies, no `have _ :=` waste**: all 18 bodies consume their hypotheses; elaborated live under pinned Lean 4.36.0 with empty stderr; axiom profile is `propext` only / `propext, Quot.sound` — zero `Classical.choice`, sorry, native_decide. Two **padding conjuncts** (weakest form of the requested defect class, not tautologies): `DrosophilaConnectomeOperators.lean:391` (`0 < bytes_spmv * ops_mlp` is trivially implied by the `Nat` hypothesis at :390) and `:419` (an `x + (y−x) = y` bookkeeping given the hypothesis at :417). Everything else — Thm 6/7 LIF Lyapunov envelope, Thm 9/10 commutator norm, Thm 13 Zaslavsky switching, Thm 15 Krein witness — is genuine and correctly proved.
- **R12 static escapes: zero in source, scanner coverage complete.** No `dbg_trace/dbgTrace*`, `@[export|init|builtin_init|extern|implemented_by]`, `opaque`, `declare_syntax_cat`, `macro_rules`, `elab_rules`, notation family, `#guard_msgs` in the .lean. The scanner at `verify:78-137` bans every listed family including non-allowlisted `#print`, attr-escape blocks, `debug.*sorry`, and quoted identifiers; T06 covers all attack classes plus 0-FP controls (`test:652-696`). Only two `private` helpers exist (`lean:14,25`) and they are legitimate used lemmas.
- **SEC/FR0/FR1: no semantic-forgery bypass.** All 4 pillars are recomputed from the SHA-pinned anchor and byte-compared (`verify:588-742`), certificate and payload are double-hashed (`verify:754-761`), companion pins verified (`verify:781-792`). 8/8 R5 tests pass (run live); committed-cert `--check` returns full-replay PASS with `live_lean_executed: true`.
- **Feather containment: 0 copies.** No `.feather` file anywhere in the track (largest file is 50 KB); the ~535 MiB is the sum of the three externally pinned feathers (502,169,298 + 43,282,834 + 14,483,314 B ≈ 534.0 MiB), SHA-pinned in the anchor. The extractor writes only the anchor JSON (`s102_extract_malecns_anchor.py:501`).

Hygiene notes: `__pycache__/` holds two stale `.pyc` files compiled 01:38 (pre-existing — this audit created no bytecode; mtimes verified unchanged). `/tmp` contains two leftover scratch dirs from a prior audit snapshot (`gp_snap_s102_postedit_GlHm0i`, `gp_snap_s102_vmut_jf78xh`, no feather data); I left them since I didn't create them and a concurrent process may own them — they're safe to remove. My own scratch (`/tmp/s102_*.out/.err`) is deleted.

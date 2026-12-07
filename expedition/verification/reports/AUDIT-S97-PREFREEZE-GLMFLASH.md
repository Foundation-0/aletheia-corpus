# S97 Pre-Freeze Audit — Defect List

**Audit conditions:** strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, all scratch in `/tmp` (verified clean afterward). I ran the live Lean gate, the R5 suite, the R11 scanner against fresh probes, and rebuilt the certificate in memory to test the verify chain. No repo files were created or modified.

## Blockers

**B1. Anchor pins are unfilled placeholders → the entire certificate chain is dead.**
`s97_wse_hc_oracle.py:100` and `:102` pin `PENDING_LIVE_BENCHMARK` / `PENDING_MLOS_RECEIPT`, but the live files exist with real digests (`rtx3080_s97_wse_hc_results.json` → `be94f567…`, receipt → `75f18555…`). The oracle embeds the *runtime* digest (`s97_wse_hc_oracle.py:552`), while the verifier's static audit compares against the placeholder (`verify_s97_wse_hc.py:372,374`). Proven live: a freshly built honest cert fails `secondary_audit_payload` with `VALUE_MISMATCH: live_results_sha256: got 'be94f567…', expected 'PENDING_…'` in **both** replay modes. No valid certificate can ever pass. This is not S86-D1's discarded check — it is a self-contradictory check that blocks everything.

**B2. Test suite is red: 5 errors / 9 tests.**
`s97_wse_hc_r5.py:30` names `s97_wse_hc_certificate.json`, which does not exist; `test_s97_wse_hc_r5.py:156` (`setUp`) and the byte-parity asserts in `test_02` blow up with a raw `FileNotFoundError` (uncaught, not a structured failure). Root cause is B1. The scanner/Lean tests (`test_07`, `test_08`, `test_09`) do pass, and the live Lean gate passes: 18/18 theorems, axioms exactly `{Quot.sound, propext}`, pinned SHA matched.

## High

**H1. R11 scanner gaps (empirically confirmed, all returned 0 hits).**
- `verify_s97_wse_hc.py:73` — `METAPROG_ESCAPE` uses `\b` around `syntax|macro|elab`, and `\b` treats `_` as a word char, so **`declare_syntax_cat`, `macro_rules`, `elab_rules` all escape**. The audit's own requirement list names `declare_syntax_cat` explicitly.
- `verify_s97_wse_hc.py:735-736` — theorem discovery regex `^\s*theorem\s+` misses modifier-prefixed declarations (`private theorem`, `protected theorem`, `theorem` with Unicode idents). Verified: `private theorem sneak : 1 = 2 := by native_decide` preceding a normal theorem yields only `['t1']`, so the sneaking theorem evades the `#print axioms` audit and the manifest comparison.
- Stated coverage is stale: `verify_s97_wse_hc.py:31-32` claims "all 37 trust-escape probes"; the suite actually carries 61 (`test_s97_wse_hc_r5.py:397`) and the test name still says "37".

**H2. LEAN_PATH scrubbing is present but under-scoped.** `verify_s97_wse_hc.py:711-714` strips `LEAN_PATH`, `LEAN_OPTS`, `LEAN_SRC_PATH`, `LEAN_ABORT_ON_PANIC` only; `ELAN_TOOLCHAIN`, `ELAN_HOME`, `LEAN_CC` pass through to the live invocations at `:726`/`:746`, so a pre-set env var can force a different toolchain on the two subprocess calls.

## Medium

**M1. Raw `KeyError`/`ValueError` escape the verifier's fail-closed CLI.** `verify_s97_wse_hc.py:866` catches only `VerifyError`, but the `full_replay` path (`:545-548`) calls `oracle.build_certificate`, which raises bare `KeyError` at `s97_wse_hc_oracle.py:502-503` (`live["baseline"]`, `live["arms"]`, nested per-arm indexing) and bare `ValueError` from the loader on malformed live files — traceback instead of `[S97_FAIL]`/exit 2. No such crash exists inside `secondary_audit_payload` itself (all paths there are `VerifyError`-typed; I traced every index in `_audit_pillar_2_anchor` — the `by_name[...]` lookups are guarded by the arm-order check).

**M2. Semantic-coercion bypass at the live-anchor boundary.** `s97_wse_hc_oracle.py:518-519`: `bool(arm["backprop_free"])` maps any truthy string (e.g. `"false"`) to `True`, and `int(arm["accepted_steps"])` accepts numeric strings. The verifier's strict type checks then validate the *coerced cert values*, not the raw file, so a malformed live JSON certifies cleanly. Currently moot only because B1 blocks everything — but it must be tightened before the pins are filled, or the coercion becomes load-bearing.

**M3. Cross-check of the live results (item 4) — partially genuine.**
- Good: the in-file `result_sha256` (`eabe5b90…`) is real, not decorative — I independently recomputed it as SHA-256 of the canonical JSON minus that field; match confirmed.
- Good: `full_replay` (`verify_s97_wse_hc.py:543-553`) genuinely re-synthesizes the cert from the on-disk live file + receipt; no S86-D1-style discard in the architecture.
- Gaps: (a) nothing ever re-derives `result_sha256` — the field is referenced only by the bench (`rtx3080_s97_wse_hc_bench.py:880`); (b) the replay is unreachable until B1 is fixed; (c) the anchor ingests only a subset of fields — `wiki_test_ppl_drift`, `mean_margin`, `full_vocab_acc`, `heldout_target_nll`, dev-side arms, and the accepted/rejected step arithmetic (e.g. Naive arm: 40 steps / 9 accepted with `wiki_test_nll_drift` 0.2136) are never gated against anything, so the "forgetting wall" claims in the JSON are unverified by the chain.

## Low (Lean, per-file review of all 18 theorems)

No `sorry`, no closed `rfl` bodies, no reflexivity shells; thm02/03/04/10/12/15 are genuinely nontrivial. Issues:

- `RecursiveWeightSpaceHillClimb.lean:403-407` — **Thm 13 is near-trivial**: given `hr : r = d`, both conjuncts are pure `omega` subtractions; the "Law-5 obstruction" substance lives in the oracle's pillar-1c witness, not this theorem. Name mildly overclaims.
- `:481-490` — **Thm 18 discards two of its advertised hypotheses**: `hk` (kOpt ≥ 2) and `hG` (P ≤ G) are never used (`have _ :=` at 487-488); the docstring presents them as load-bearing. The savings identity holds for arbitrary kOpt/G — hypothesis overclaim.
- Unused-hypothesis lint (harmless, but `have _ :=` echoes): `:64` (thm01 `hd`), `:258` (thm07 `hk1`), `:474` (thm17 `hbpos`).
- `thm10`'s third conjunct `d2 <= dmax` (`:334-336`) is a direct projection of gate `h2` — a hypothesis echo, though the transitive target/base chains are real content.

## Hygiene note

A pre-existing `__pycache__/` (2 `.pyc` files, timestamps 01:38, before this session) sits in the track dir despite the repo's zero-bytecode discipline. Not created by me.

**Freeze verdict: NO-GO.** B1 and B2 must be fixed together (fill the two pins with `be94f567…` / `75f18555…`, generate and commit the certificate, suite goes green), and H1's three regex gaps plus the theorem-discovery regex should be patched and probed before the "all trust-escape probes blocked" claim is re-cut.

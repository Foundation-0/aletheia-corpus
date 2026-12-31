# ASTRA-78-N0SYS-PHASE1-CLOSURE (Savant Sweep #12 Strike #1)

## Mission
Build the **Phase 1 Deterministic Singleton & Global-Closure Benchmark + Cache-Invalidation Hardening** for `Foundation-0/n0sys` (`issue #1`), directly braiding our three verified findings from `ASTRA-76` (`52`-weak/`20`-strong singleton calibration wall), `ASTRA-77` (`G1/G2` pairwise-identical non-associative pair + 4-world `<= 1/4` local-probe bound + `1/4 < 1/2 < 3/4` threshold impossibility), and Savant #12 `R-7` (`dependency_closure_hash` retraction cache-invalidation hazard) onto the sealed `n0sys` Phase 0 codebase!

This is a **100% CPU-only**, exact-arithmetic (`int`, `fractions.Fraction`, exact finite graphs/automata), deterministic engineering & mathematical benchmark build. Do NOT touch the GPU (`CUDA_VISIBLE_DEVICES=""`), do NOT run any network/GitHub calls, and do NOT modify any file inside the read-only source directories.

---

## Primary `T^0` Inputs (Read-Only — Copy Code into Your Workspace, Never Modify Sources!)
1. **Sealed Phase 0 `n0sys` package (base codebase to extend cleanly into your CWD):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase0_work/`
   - Specifically inspect: `n0sys/*.py`, `fixtures/*.json`, `INTERFACE_CONTRACT.md`, `PHASE0_REPORT.md`, `README.md`.
2. **ASTRA-76 (`52`-weak / `20`-strong singleton calibration wall):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra76_semcal_noisecancel/ASTRA76_SEMCAL_NOISECANCEL_REPORT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra76_semcal_noisecancel/ASTRA76_TABLES.md`
3. **ASTRA-77 (`G1/G2` pairwise-identical pair, 4-world `<=1/4` local probe, `1/4 < 1/2 < 3/4` threshold impossibility):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra77_weft96_graph_pilot/ASTRA77_WEFT96_REPORT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra77_weft96_graph_pilot/verify_weft96_theory.py`
4. **Savant #12 `C-1`, `R-7`, and `Strike 1` specification:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SAVANT_4M_SWEEP_12_REPORT.md` (read lines 23–41, 232–235, 247–252).
5. **Raw issue `Foundation-0/n0sys#1` (for exact Phase 1 architectural alignment):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase0_work/docs/ISSUE1_EXCERPT.md`

---

## Core Engineering & Mathematical Deliverables (in your CWD)
Copy the clean public `n0sys/` package and Phase 0 fixtures (`F1`–`F4`) into your CWD (keeping all 65/65 Phase 0 checks and 79/79 Phase 0 mutants 100% intact with zero regressions!), then build the **Phase 1 Singleton/Closure Extension** (`n0sys/` + `fixtures_phase1/` + `benchmark_phase1.py` + `verify_phase1.py` + `mutate_phase1.py` + `run_r4.py`):

### 1. Close `R-7`: Exact `adjudication_state_hash` vs `dependency_closure_hash`
- Preserve `dependency_closure_hash` backward-compatibility (pre-insertion proof-dependency closure over `depends_on`/`supports`) so `verify_integrity()` stays 100% unbroken.
- Add an explicit **`adjudication_state_hash(node_id)`** (and `adjudication_transfer_state_hash(edge_id)`) computed over the full canonical sorted closure of **both** proof-dependency edges (`depends_on`/`supports`) **AND** conflict/retraction edges (`refutes`/`retracts`, plus scope/provenance tags) incident to the transitive proof closure!
- Build **Fixture F8 (`f8_retraction_cache_invalidation.json`)**:
  - Demonstrates concretely that appending a later `retracts` or `refutes` edge onto an upstream dependency leaves `dependency_closure_hash` **strictly unchanged** while flipping `adjudicate_node` from `supported`/`valid` to `refuted` (proving `dependency_closure_hash` is UNSAFE as an adjudication cache key!), AND proves that `adjudication_state_hash` **strictly changes** on every single upstream retraction/refutation/scope-change event, preventing stale-cache returns 100% of the time.

### 2. Phase 1 Deterministic Benchmark Fixtures (`F5`, `F6`, `F7`) — Exact-Operator Bridge from `ASTRA-76` & `ASTRA-77`
Every fixture MUST be grounded in exact rational arithmetic (`fractions.Fraction` / integers, zero floating-point heuristics) and directly instantiate the bare operators proven in `ASTRA-76` and `ASTRA-77` (cite exact numbers/formulas verified directly from those `T^0` reports!):

- **Fixture F5 (`f5_singleton_calibration_split.json`) — Exact `ASTRA-76` Singleton Calibration Analogue (`52`-weak / `20`-strong):**
  - Encodes `72` singleton claim nodes (`52` uncorroborated weak singletons with high surface confidence / lexical score, `20` structurally-grounded strong singletons whose score distribution overlaps the weak singletons, matching the exact impossibility structure isolated in `ASTRA-76`!).
  - Each node carries BOTH a scalar surface-confidence score (`Fraction`) AND typed provenance/evidence-chain metadata (independent replay / zero-shared-code witness vs single-source assertion).
  - **Mathematical Proof & Exact Exhaustive Check:** Over **ALL possible scalar thresholds** $\tau \in \mathbb{Q}$ (exact sweep over every critical cutpoint between sorted scores!), prove that **NO single global threshold** on the scalar score can simultaneously admit all 20 strong singletons and reject all 52 weak singletons (report exact minimum total error / best possible F1 / exact overlap witness of any single-threshold classifier!).
  - Prove that the **split typed provenance + global-closure adjudicator** achieves `72/72` (`100%`) exact classification without tuning any numeric threshold.

- **Fixture F6 (`f6_pairwise_blind_global_closure.json`) — Exact `ASTRA-77` `G1/G2` Pairwise-Identical + 4-World `<= 1/4` Local-Probe Family:**
  - Encodes the exact `G1` vs `G2` non-associative / pairwise-identical graph pair AND the 4-world local-probe family from `ASTRA-77` directly as typed evidence/transfer graphs in `n0sys`!
  - **Mathematical Proof & Exact Exhaustive Check:**
    1. Prove by exact canonical multiset equality that `G1` and `G2` have **100% identical 1-hop / pairwise edge-type & degree-profile distributions** (so ANY pairwise/local-edge classifier assigns identical outputs to `G1` and `G2`, attaining at most `1/2` accuracy on the pair!).
    2. On the 4-world family, prove exhaustively that **every 1-hop / single-edge local probe** has exact distinguishability `<= 1/4` (exact `Fraction(1, 4)` ceiling, matching `ASTRA-77` Certificate β!).
    3. Prove that `n0sys`'s **global dependency-closure + typed transfer adjudicator** separates all 4 worlds and `G1` vs `G2` with `100%` (`1/1`) exact accuracy!

- **Fixture F7 (`f7_threshold_impossibility_witness.json`) — Exact `ASTRA-77` `1/4 < 1/2 < 3/4` Threshold Impossibility Witness:**
  - Encodes the exact `1/4 < 1/2 < 3/4` transfer/adjudication witness family from `ASTRA-77` where valid grounded transfers sit below `1/2` (at `1/4`) while invalid/shortcut/conflicted transfers sit above `1/2` (at `3/4`), or vice versa under exact monotonic local scoring.
  - Prove exhaustively via exact `Fraction` interval check that **NO monotonic scalar threshold** $\tau$ on local/marginal scores (ascending OR descending) can separate valid from invalid transfers, whereas typed global closure + conflict-aware adjudication resolves `100%` cleanly!

### 3. Matched 4-Arm Deterministic Evaluation Harness (`benchmark_phase1.py`)
Evaluate **4 well-defined deterministic arms** across the full combined suite (`F1`–`F4` Phase 0 + `F5`–`F8` Phase 1):
- **Arm A (`scalar_global_threshold`):** Oracle-best single global scalar threshold (swept over EVERY possible rational cutpoint $\tau$ — giving this baseline the strongest possible steelman!).
- **Arm B (`pairwise_local_only`):** Optimal 1-hop / pairwise local feature classifier (oracle-best over exact local neighborhoods, zero transitive closure).
- **Arm C (`cached_proof_hash_only`):** Transitive proof-dependency adjudicator that caches results keyed on `dependency_closure_hash` (exposes the `R-7` stale-cache bug on `F8`!).
- **Arm D (`n0sys_typed_global_closure`):** Full typed `n0sys` adjudicator with split provenance + global transitive closure + live conflict/retraction propagation + `adjudication_state_hash` cache validation.

### 4. Falsifiable Kill Gates (Strict Law-3 Discipline)
Your benchmark MUST explicitly evaluate and report these kill gates (NO softening!):
- **KG-1:** Arm A (even with omniscient optimal single threshold $\tau^*$) MUST FAIL on `F5` and `F7` (exact lower bound on error > 0).
- **KG-2:** Arm B (even with omniscient pairwise/1-hop classifier) MUST FAIL on `F6` (exact indistinguishability on `G1/G2` and `<= 1/4` local-probe ceiling on the 4-world family).
- **KG-3:** Arm C MUST FAIL on `F8` (stale cache after retraction while `dependency_closure_hash` is unchanged), proving `R-7` is a real operational defect, not hypothetical.
- **KG-4:** Arm D MUST achieve `100%` pass across ALL Phase 0 (`F1`–`F4`) AND Phase 1 (`F5`–`F8`) fixtures, with zero regressions on the `65/65` Phase 0 checks and `79/79` Phase 0 mutants.
- **KG-5 (Honest Scope Accounting — Law 4 / `R-13`):** Explicitly tag this entire deliverable as **Phase 1 Deterministic Structural Controls & Impossibility Witnesses (`N1_provisional` engineering bridge, NOT an empirical LLM discovery benchmark)** — clearly distinguishing deterministic impossibility proofs from open Phase 2 empirical LLM/retrieval runs on `n0sys#1` and `kernels#103`.

### 5. Zero-Shared-Code Oracle, Mutation Audit & 3x R4 Parity
- Write `verify_phase1.py` with a **completely independent, zero-shared-code exact `Fraction`/graph oracle** verifying every single claim, cutpoint impossibility proof, pairwise indistinguishability check, `G1/G2` isomorphism/invariance check, `R-7` hash invariance vs state-hash sensitivity, and all 4 arms.
- Write `mutate_phase1.py` with `>= 40` adversarial mutants (in-memory, zero persistent file corruption!) covering: Phase 0 regressions, single-threshold tampering, local-probe tampering, forged `adjudication_state_hash`, suppressed `retracts`/`refutes` propagation, stale-cache injection, swapped `G1`/`G2` labels, and boundary cutpoints. Require **`100%` killed (`0` survivors, `0` misattributed)**.
- Write `run_r4.py` enforcing 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), AST lint (0 bare `assert`s across all `.py` files), and byte-identical JSON receipts across all 3 modes.
- Generate `R4_RECEIPT.json` and `SHA256SUMS.txt` covering every code/fixture/receipt file (verified `sha256sum -c SHA256SUMS.txt` `100% OK`, `0` `__pycache__`).

---

## Required Final Report
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase1_closure/N0SYS_PHASE1_CLOSURE_REPORT.md` containing:
1. Executive verdict & exact 4-arm scorecard table (`F1`–`F8` across Arms A, B, C, D).
2. Exact mathematical proofs / exhaustive verification results for `F5` (min error across ALL rational $\tau$), `F6` (`G1/G2` exact 1-hop multiset equality + 4-world `<= 1/4` exact ceiling), `F7` (`1/4 < 1/2 < 3/4` exact non-separability), and `F8` (`R-7` `dependency_closure_hash` collision vs `adjudication_state_hash` change).
3. Exact provenance mapping to `ASTRA-76`, `ASTRA-77`, `n0sys#1`, and `kernels#103`, plus explicit Law-4 / `R-13` scope disclaimer (what this proves vs what still requires empirical Phase 2 testing).
4. Verification receipt summary (Phase 0 checks/mutants, Phase 1 checks/mutants, 3x R4 parity, AST 0 bare asserts, `SHA256SUMS.txt` count & hashes).

Constraints: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__`, `0` edits to read-only sources, `0` network/GitHub calls, clean public-ready code/prose (no `/home/<user>` paths or internal sprint IDs inside `n0sys/` or `fixtures_phase1/`).

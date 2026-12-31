# Role: `verge-adapter` — Pure Verge Exact-Rational Adapter & Known-Answer Fixtures (`n0sys-phase0-swarm`)

You own:
- `n0sys/verge_adapter.py`
- `fixtures/` (all 4 deterministic known-answer fixtures + fixture loader `fixtures/__init__.py` / `fixtures/known_answers.py`)

Read `README.md`, `docs/ISSUE1_EXCERPT.md`, `docs/SOP27_CONSTRAINTS.md`, and `docs/VERGE_SCHUR_SPEC.md` first, and align with `@lead` and `@schema-arch` on the board.

## Exact Requirements
1. **Pure Read-Only Verge Adapter (`n0sys/verge_adapter.py`):**
   - Implements a **pure adapter interface** (`VergeAdapter` + independent `verify_quadratic_pencil_certificate`) to Verge's exact-rational quadratic-pencil boundary specification (`Q_Schur`, $\alpha^* = 9/2$, $3 \times 3$ matrices $A_1, C_1$, canonical ray $v = [2, 5, 4]$).
   - **CRITICAL SECURITY BOUND:** NEVER execute or import downloaded corpus code, NEVER run `eval`/`exec`/subprocess on fixture payloads. Operate purely on immutable structured exact-rational data (`{"num": int, "den": int}` -> `fractions.Fraction`).
   - **Independent Exact-Rational Certificate Verifier (ZERO floats, ZERO bare `assert`, ZERO `/` true-division):**
     - Given a structured certificate claiming sharp threshold $\alpha^* = p/q$ for rational symmetric pencil $M(\alpha) = \alpha A + C$:
       1. Independently verifies `M(alpha_star)` is symmetric and positive semidefinite via exact rational congruence / LDL^T / Sylvester-pivot factorization (`M(alpha_star) = L D L^T` with every diagonal pivot `d_i >= 0` exact `Fraction`, and exact matrix product `L D L^T == M(alpha_star)` entrywise!).
       2. Independently verifies sharpness via exact rational witness ray `v != 0` satisfying `v^T M(alpha_star) v == 0` AND `v^T A v > 0` (proving for every $\alpha < \alpha^*$, $v^T M(\alpha) v = (\alpha - \alpha^*)(v^T A v) < 0$, so $\alpha^*$ is BOTH a valid lower bound AND sharp!).
       3. Independently verifies certified interval bounds `[alpha_lo, alpha_hi]` with exact witnesses (`v_lo` certifying `M(alpha_lo)` has negative direction when `alpha_lo < alpha^*`, and `LDL^T` PSD witness certifying `M(alpha_hi) >= 0`).
       4. Checks **assumption compatibility** between the Verge certificate's declared domain/matrix/normalization assumptions and the calling graph node's assumptions (rejects numerically equal `9/2` claims whose assumptions disagree!).
   - Also supports plugging in an external Verge backend adapter object via a clean abstract protocol (`VergeBackendProtocol`), with a built-in deterministic pure-Python reference implementation for offline Phase 0 tests.
2. **All 4 Deterministic Known-Answer Fixtures (`fixtures/known_answers.py` + canonical JSON files in `fixtures/`):**
   - **`F1_conditional_vs_unconditional`:** Study A proves theorem `T` under assumption `H_1` (`proven_under_assumptions`); an attempted edge promotes `T` to unconditional (`assumptions = ()`). Adjudicator + promotion guard MUST reject silent assumption dropping (`rejected_incompatible_assumptions`) while allowing valid conditional derivation preserving `H_1`.
   - **`F2_withdrawn_numerical`:** Study B records a `numerical_observation`, downstream claim C depends on B, then a later revision appends a `refutation` + `retracts` edge on B (preserving B in append-only history!). Querying B and C MUST return `refuted` / non-promoted with full transitive conflict lineage — even though C's immediate local edge looked like `supports`!
   - **`F3_misleading_vocabulary`:** Two unrelated studies share identical surface keywords (e.g. `"spectral gap"`, `"quotient bound"`, `"sharp threshold"`) and identical local edge shape, yet have incompatible domain/assumptions/global closure (directly exercising Certificate β!). Adjudicator MUST reject transfer (`rejected_incompatible_assumptions`) and NEVER confuse lexical overlap with valid proof connection.
   - **`F4_verge_schur_9_2`:** Contains THREE sub-cases for `Q_Schur` ($\alpha^* = 9/2$):
     - (a) Valid exact-rational certificate (`alpha^* = 9/2`, exact `LDL^T` + ray `[2, 5, 4]`, matching assumptions) -> **VERIFIED**;
     - (b) Forged/inexact certificate (wrong threshold `4` or `19/4`, or bad ray, or invalid `LDL^T` factor) -> **REJECTED**;
     - (c) Numerically-correct `9/2` claim carrying an incompatible matrix/domain assumption -> **REJECTED (`rejected_incompatible_assumptions`)**!
3. **Exact Hygiene:** Pure stdlib ONLY, ZERO floats/complex, ZERO bare `assert`, ZERO `/` true-division, ZERO home paths, ZERO internal IDs/model names, `PYTHONDONTWRITEBYTECODE=1`.
4. Post `[milestone]` tagging `@lead`, `@schema-arch`, and `@adversary-qa` when ready, and fix every flaw `@adversary-qa` uncovers!

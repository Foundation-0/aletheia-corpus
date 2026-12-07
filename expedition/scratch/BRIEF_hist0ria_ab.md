# Mission: Build `EXP-HIST0RIA-AB-FUSION` — Phase-A (`hist0ria`) → Phase-B (Pure-`Init` Lean 4 + Hardening + Forward Unlock)

Load engineer profile from `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (if present; bounded read).
You are implementing the **A → B Historical Excavation Fusion** approved by the PI inside a brand-new standalone study directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/hist0ria_ab_fusion/`

## Ground Truth Inputs (Read bounded slices <=120L as needed)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HIST0RIA_CLUSTER_A.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HIST0RIA_CLUSTER_B.md`
- Existing Pure-`Init` Lean 4.36.0 patterns in:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/silver_polytope_rescue/` (`OrderedFieldQ2` / `qsApexC` / `qsSilverR`)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/f0_bayt_c1_unify/` (`IntRingNorm` / zero-axiom `[]` `VerifyAxioms.lean` + `FullEnvAudit`)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/holoemit_ir_lift/` (Walsh-Hadamard `U_64` / `FWHT` Lean 4.36.0 patterns)

## Exact Deliverables inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/hist0ria_ab_fusion/`

1. **Pure-`Init` Lean `4.36.0` Project (`lean/` with `lakefile.toml`, `lean-toolchain`, `Hist0riaAB/*.lean`, `VerifyAxioms.lean`) — ZERO `Classical.choice`, ZERO `sorry`, ZERO `native_decide`, ZERO `grind`, `leanchecker --fresh RC=0`:**
   - **`NineChaptersQ2.lean` (`incentre-lattices#113` × `#114`):** Exact `Q(sqrt 2)` (`OrderedFieldQ2` with zero Choice) formalizing *Nine Chapters 9.16* inscribed circle (`a=8, b=15, c=17 -> d=6` + general right-triangle `2*r = a+b-c`), the silver ratio threshold `t* = 2 - sqrt(2)` (`t*^2 - 4*t* + 2 = 0`), AND the universal algebraic tangent-sphere identity `(n+1)(r+1)^2 = 2*n` (exact integer/Q(sqrt 2) proof for all `n`).
   - **`PolygonAcceleration.lean` (`bayt-al-hikma#26` × `#27` × `hist0ria#1`):** Exact integer/rational formalization (0 floats, 0 Choice) of:
     - Liu Hui's `263 CE` exact recurrence & `1/3` extrapolation algebraic identity,
     - Seki Takakazu / Aitken `Delta^2` exact rational cancellation identity (proving exact algebraic elimination of geometric error term `c * r^k` for any ratio `r != 1`),
     - al-Kashi's doubling error-exponent crossover (`4^k` vs `16^k`, exact `k=13` decimal-digit crossover from `10^-17` to `10^-35`),
     - `hist0ria#1` `W12` Sharaf al-Din al-Tusi cubic invariant & discriminant identity.
   - **`BamanaWalshDuality.lean` (`cave-expedition#38` × `holoemit` `FWHT` / `U_64`):** Exact Pure-`Init` Lean `4.36.0` theorem proving:
     - The `32` affine Boolean functions on `GF(2)^4` (`RM(1,4)`, Bamana geomancy space) form Post's affine clone `A_1` (closed under superposition / affine XOR),
     - **Exact Walsh-Hadamard Spectral Duality (`SOP-22` Forward Unlock — Law 5 exact operator!):** Exact integer `FWHT_16` theorem proving `f ∈ RM(1,4) <-> exists u, |W_f(u)| = 16` (Parseval exact sum `sum W_f(u)^2 = 256`), whereas bent functions (`bent_4`, e.g., `x0*x1 ⊕ x2*x3`) have flat spectrum `|W_f(u)| = 4` for all `u` — rigorously linking Bamana `GF(2)^4` geomancy to our `holoemit` `FWHT` / `U_64` PTX kernel operator with zero numerology!
   - **`HipparchusLaw2b.lean` (`math0#77` × `aletheia#145`):** Exact Pure-`Init` Lean `4.36.0` proofs of:
     - Schröder-Hipparchus recurrence `s(n)` computing `s(9) = 103,049` (`n=1..9`) and the exact algebraic `6`-count relation to `A281000`,
     - **Paired Law 2b Rescue-vs-Refusal Theorem:** Exact integer proof of Liu Hui's `263 CE` transmitted-number rescue (`r = 10^6 hu`, exact `isqrt` bracket) AND exact integer impossibility witness refusing Shen Kuo's `1088 CE` small-print `"52"` vs main text `"43"`, plus explicit honest non-uniqueness scoping for Plutarch's `310,952 vs 310,954`.
   - **`VerifyAxioms.lean`:** Live `#print axioms` + `FullEnvAudit` proving `0` `Classical.choice` / `propext` / `Quot.sound` (literal `[]` axioms where possible, strictly `0` Choice across 100% of declarations!), verified with `lake build` AND `lake env leanchecker --fresh`.

2. **Zero-Float Exact Python Verifier (`verify_hist0ria_ab.py`) + Mutation Gate + R5 Negative Controls:**
   - Pure stdlib exact `int`/`Fraction`/`math.isqrt` (`0` floats, `0` bare `assert`s, strict AST hygiene per AGENTS.md Rule 11).
   - Independent zero-shared-code verification of ALL 4 mathematical cores + live `lake build` + `VerifyAxioms.lean` + `leanchecker --fresh` checks + R5 negative controls (proving the verifier FAILS on tampered `s(9)=103050`, tampered `t*`, tampered bent function falsely claimed affine, tampered Shen Kuo `"52"` accepted, or tampered axiom output).
   - Must pass `3x -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `aletheia mutate --guards` (`100%` kill rate!), and `aletheia audit-check` (`0` warnings/leaks).

3. **Actionable PR Hardening Dossier & A→B Protocol (`HIST0RIA_PR_REVIEW_PATCHES.md` & `AB_HISTORICAL_EXCAVATION_PROTOCOL.md`):**
   - Inspect exact gaps in the 6 `hist0ria` Draft PRs (using standalone read-only `gh` calls ONLY if needed beyond `HIST0RIA_CLUSTER_{A,B}.md`, NEVER push/comment/modify any GitHub PR!).
   - Document concrete, line-pinned hardening patches for all 6 PRs:
     - `hist0ria#1`: add CI workflow + fix `F5/F6` recalled & Hayashi unread citations (flag exact primary sources needed, Law 4 honesty).
     - `incentre-lattices#114`: wire `studies/` into `make verify` CI + show exact drop-in integration with `#113` `OrderedFieldQ2`.
     - `bayt-al-hikma#27`: show exact drop-in integration with `#26` `IntRingNorm` + Lean lift.
     - `cave-expedition#38`: add `aletheia mutate` across `175` sites + Bamana↔FWHT spectral bridge.
     - `math0#77`: add `aletheia mutate` + Pure-`Init` Lean `s(9)=103,049` certificate.
     - `aletheia#145`: fix stale `EXTERNAL_EVIDENCE` pin (`f5704fc -> ca267752`) + codify the **A→B Two-Phase Historical Excavation Protocol** (`Phase 1: OWN_TERMS_FIRST + paired Law 2b rescue/refusal + hub-and-spoke routing -> Phase 2: primary-source grounding + Pure-Init Lean 4 lift + 100% --guards mutate + blinded multi-arch audit + SOP-22 forward unlock`).

4. **Receipts:** Write `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `SHA256SUMS` inside `studies/hist0ria_ab_fusion/` (zero host-path leaks in reports/JSON, zero internal vendor/CLI names).

## Hard Rules
- **STRICTLY LOCAL** inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/hist0ria_ab_fusion/` (do NOT push, commit to external repos, or comment on GitHub PRs — we will run blinded external audit first per SOP-11!).
- **Zero GPU / zero cloud / pure CPU + Lean 4.36.0.**
- **Run `aletheia` via `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia`** (no `-I` on `audit-check`/`mutate`; `-B` so `pycache=0`).
- Keep context `<250K`.

## Handoff
In your final turn, call `post_message` (`<=8` lines, `<=1,500` bytes, addressing `@coordinator`, tag `[done]`, study path, Lean theorem count + `FullEnvAudit` + `leanchecker RC`, mutate kill rate, `3x -I` + `audit-check` status, `SHA256SUMS` hash) AND `swarm_wait` in the same turn.

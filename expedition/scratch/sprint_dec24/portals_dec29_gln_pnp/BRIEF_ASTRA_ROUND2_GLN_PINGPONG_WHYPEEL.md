# Round 2 Frontier Ping-Pong Brief (`gpt-6.3-astra`, `--thinking xhigh`) — Deep Proof-Spine Audit, Toy Oracle, & Hard SOP-27 Why-Peel of `constantterm/gln` × `jihaoliu 2612.0205`

**Environment & Hygiene Rules (STRICT):**
- CPU / static / read-only `gh api` / pure-Python mathematical oracle ONLY: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`.
- **ZERO GPU use, ZERO `lake` / `lean` / `leanchecker` executions!** (RTX 3080 GPU is busy on another job.)
- **DO NOT `git clone` `constantterm/gln`** (370 MB; `/home` has 26 GB free). Use local files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/` + targeted `gh api` reads only!
- Any Python verification / toy-oracle script goes in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/astra_round2_oracle/` and MUST pass R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, zero `__pycache__`).

---

## Context — Blinded Round 1A (Opus 5.6) & Round 1B (Gemini Neon XHigh) Both Landed!
Read BOTH independent blinded Round-1 reports carefully:
1. **Round 1A (`claude-opus-5-6`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/OPUS56_GLN_SEMANTIC_AUDIT_REPORT.md` + `SOP27_WHY_PEEL_GLN_PORTALS.md`
2. **Round 1B (`Gemini Neon XHigh`, blinded):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/NEON_ROUND1B_GLN_WHYPEEL_REPORT.md`
3. **Companion Function-Field Langlands Extraction (`LPI-423`):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_dissection_jihaoliu/JIHAOLIU_PART3_EXTRACTION_AND_5PT_SCAN.md`

Both blinded Round-1 auditors independently concluded that `Results.riemann_hypothesis_standard_and_pairs` ends with the unconditional Mathlib conjunct `_root_.RiemannHypothesis` (line 37,637, zero custom definitions between it and `riemannZeta`), with 0 custom axioms/opaque/unsafe, 516/516 `sorry`s matching `comparator.json`, and 3 independent Lean kernels (`con-leche`, `con-leche --compare`, `nanoda`) already passing `exit 0` on the `99.7 GB` (`2,314,919`-decl) export!
And Round 1B excavated the jaw-dropping proof spine:
`Seed.claim` (`PlanarCrossing`: `crossing (2^k) ∉ nearSpan ℚ (2^{-Ck}) 𝓕` + Pratt `Shellsort.lean`) → `MonotoneAdditiveFunctionalsPrice` (`1+γ` Hahn–Banach tariff, `γ³ log 2 / 72`) → `Cost.nonempty_complexityMeasureFamily` (`MonoidAlgebra A (Gam s × ℝ)`) → `Cube.hasVolumes` (2-stage extreme-point submodular→modular saturation `δ(Z)+δ(Zᶜ)=δ(univ)`) → `World L` over `Site := ℝ` (`ChargedBits`) → `Theta/Main.lean` (`ModelUltralimit` + `CatZeroCone`) → `RiemannRoch` (`Curve X`) → `WeilBound ℚ` (`slack f C z ≥ 0`) → `Hecke/{AverageLowerBound,Zeta,RealZeros}` → `_root_.RiemannHypothesis`!

---

## Five Mandatory Round-2 Missions (Be Ruthless, Exact, and Creative!)

### Mission 1 — Live MIT Kernel Status + Round 1A vs Round 1B Reconciliation
1. Check live `https://math.mit.edu/~drew/gln/` (`curl -sL`) to see whether `comparator` and `Lean paranoid` have updated or finished since `2026-12-29 06:34 UTC`, and check `gh api repos/constantterm/gln/issues?state=all` (+ comments) for any newly posted technical critique!
2. Reconcile **every single line-number or verdict discrepancy** between Round 1A (`OPUS56`) and Round 1B (`NEON`) directly against `raw/mit_gln_challenge.lean` (notice e.g. Round 1A cited `37634/37637` while Round 1B cited `37664/37681/37743` — verify exact verbatim line numbers!).
3. Trace the key untraced headline from Round 1A §2: **`Results.functoriality_all_representations`** (verify Traps A/B/C/D down to Mathlib leaves!).

### Mission 2 — Deep Dissection of the 6 Load-Bearing Bridges of the RH & Langlands Proof Spine
Fetch the exact key source files from `github.com/constantterm/gln` via targeted read-only `gh api` calls (NEVER clone!) and read **every mathematical step** of the 6 load-bearing bridges:
1. **Bridge 1 — `Seed.claim` (`PlanarCrossing` + `Shellsort.lean`):** What EXACTLY is `crossing (2^k)` and `nearSpan ℚ (2^{-Ck}) 𝓕`? Why does a planar-crossing 4-tensor lower bound NOT get beaten by low-bond-dimension / near-span approximations, and how is Pratt Shellsort used?
2. **Bridge 2 — `MonotoneAdditiveFunctionalsPrice` (`1+γ` Hahn–Banach tariff, `γ³ log 2 / 72`) → `Cost.nonempty_complexityMeasureFamily`:** How does the combinatorial lower bound turn into a strictly nontrivial real-valued complexity/dimension functional on `MonoidAlgebra A (Gam s × ℝ)`?
3. **Bridge 3 — `Cube.hasVolumes` (2-stage extreme-point submodular → modular saturation):** HOW does a submodular complexity function saturate to an **exact modular** rank function (`δ(Z) + δ(Zᶜ) = δ(univ)`) on a Boolean/lattice cube without collapsing to `0` or a trivial degenerate functional?! (THIS IS HISTORICALLY WHERE EVERY $\mathbb{F}_1$ / CONTINUOUS-RANK ATTEMPT COLLAPSED — PEEL IT TO THE BONE!!)
4. **Bridge 4 — `World L` (`Site := ℝ`, `ChargedBits`) → `Theta/Main.lean` (`ModelUltralimit` + `CatZeroCone`) → `RiemannRoch.out` (`Curve X`):** How does the ultralimit + CAT(0) cone construct a non-degenerate continuous-rank curve `X` over $\mathbb{Q}$ satisfying **both** Riemann–Roch **and** Hodge-index / intersection positivity on `X × X`?
5. **Bridge 5 — `weilBound_of_flows` → `WeilBound ℚ` → `Hecke/{AverageLowerBound,Zeta,RealZeros}` → `_root_.RiemannHypothesis`:** Verify there is ZERO degenerate escape (`slack f C z ≥ 0` is genuinely strong enough to force every nontrivial zero of `riemannZeta` onto `Re s = 1/2`!).
6. **Bridge 6 — Higher Rank (`FormsAsCovers` / `LanglandsGroup` / `Reciprocity`) + Second Engine Check (`PCurvature`, `AbcConjecture`, `ZilberPink`):**
   - How do covers of `Curve X` realize ALL cuspidal eigenforms on `GL_n` as unitary reps (`IsCover`)?
   - Is `PCurvature` (`ScalarForm`) a **second independent proof engine** decoupled from `Seed.claim`?
   - Check `AbcConjecture/` and `ZilberPink/` (`s17_L0`) — are they complete & sorry-free, or work-in-progress outside `Results.All`?

### Mission 3 — Zero-Shared-Code Finite Toy Oracle (`astra_round2_oracle/verify_gln_seed_and_tariff.py`, R4 3/3!)
Write an independent, exact-arithmetic (`fractions.Fraction` / `int` / `sympy` / `numpy`) Python toy verification script testing the concrete finite-level combinatorial core extracted in Mission 2:
- Instantiate a small finite instance ($k = 1, 2, 3$ or small cube $n \le 4$) of:
  1. The `Seed.claim` crossing / swap-array barrier (`crossing` vs `nearSpan` / low-rank approximation),
  2. The `1+γ` Hahn–Banach tariff separation & `γ³ log 2 / 72` bound (exact LP / duality check!),
  3. The 2-stage extreme-point submodular → modular saturation (`Cube.hasVolumes`) on a small lattice/cube, verifying explicitly whether an extreme point of the submodular cone forces exact modularity `δ(Z) + δ(Zᶜ) = δ(univ)` while staying non-trivial!
- Verify R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, zero `__pycache__`).

### Mission 4 — Side-by-Side Cross-Audit vs `jihaoliu 2612.0205` (Function-Field Langlands)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_dissection_jihaoliu/JIHAOLIU_PART3_EXTRACTION_AND_5PT_SCAN.md`:
1. Audit the extracted Part 3 (§10–12: Lemma 10.10, Lemma 10.11, Lemma 10.12, Theorem 10.13, Prop 12.8, Theorem 12.9) and the `§3.3 GAP FLAGS` (especially `G3` char-$p$ forcing, non-split Borel rationality, Chern class vanishing vs diagonal non-vanishing!). State honestly whether any Gap Flag breaks the proof or holds up under scrutiny.
2. Compare the **two Langlands architectures side-by-side** (Stage A → B bare operators!):
   - `constantterm/gln` (Number fields, $\mathrm{GL}_n$): 4-tensor crossing lower bound $\to$ Hahn–Banach tariff $\to$ extreme-point modular saturation $\to$ real-rank `World L` over `Site := ℝ` $\to$ `CatZeroCone` + `RiemannRoch` $\to$ `FormsAsCovers`.
   - `jihaoliu 2612.0205` (Function fields, all quasi-split reductive $D$): Higgs-field Chern-class cup-product killing of Whittaker specialization obstruction $\to$ char-0 lift/glue/deform/specialize of Hecke eigensheaves $\to$ Frobenius trace non-vanishing.
   Do they share ANY deep operator beyond classical Langlands vocabulary, or are they genuinely orthogonal engines? And could `constantterm/gln`'s `World L` / `Cube.hasVolumes` modular-saturation engine unlock ANY new theorem or computational multiplier in OUR pillars (`SiliQuant` / `HoloSphere` / `math0` / `quotient-lp` / `pnp-lab` / `aletheia`)?!

### Mission 5 — Hard SOP-25 × SOP-27 Recursive "Why?" Peeling (Layers 6–10!) & T1–T4 False-Bedrock Seal
Push BEYOND Round 1A & 1B's Why-Peels:
- Ask *"Why?"* relentlessly onto the 6 bridges and the toy oracle:
  - **WHY** does a 4-tensor planar-crossing / swap-array circuit lower bound (`Seed.claim`) have ANYTHING to do with the zeros of $\zeta(s)$?! (Peel this to absolute mathematical bedrock — don't settle for "it produces a nonempty complexity measure" — explain the EXACT mathematical mechanism coupling planar crossings, submodular→modular saturation, `CAT(0)` geometry, and the zeros of $\zeta(s)$!!)
  - **WHY** did 167 years of analytic number theory & 60 years of Langlands fail to discover this? What concrete structural barrier (e.g., insisting on $\mathbb{N}$-valued dimensions, insisting on commutative $\mathbb{F}_1$-rings, not noticing extreme-point modularization of submodular complexity cones, or requiring human-comprehensible short constructions vs 18.2M-line ultraproduct engineering) kept it invisible?
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/FALSE_BEDROCK_PEEL_GLN_ROUND2_ASTRA.md` explicitly closing the SOP-27 T1–T4 sieve across every bridge and handing **3 razor-sharp, falsifiable Round-3 adjudication challenges** directly back to **`claude-opus-5-6`** (and **Neon**)!

---

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/astra_round2_oracle/verify_gln_seed_and_tariff.py` (R4 3/3 verified, `0` `__pycache__`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/ASTRA_ROUND2_GLN_PINGPONG_REPORT.md` starting on Line 1 with `# VERDICT: ...`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/FALSE_BEDROCK_PEEL_GLN_ROUND2_ASTRA.md` (closing the T1–T4 sieve + Round-3 ping-pong handoff to Opus 5.6 & Neon)

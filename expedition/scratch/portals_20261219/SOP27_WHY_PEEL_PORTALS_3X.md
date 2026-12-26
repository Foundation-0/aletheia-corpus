# SOP-25 × SOP-27 Recursive Why-Peel & Braiding — `d3lefts` × `theslyprofessor` × `thomasprellberg` (LPI-169)

- **Date:** 2026-12-19 (UTC)
- **Inputs:** `SUMMARY_*.md` + `EXCAVATION_*.md` (3 portals, same dir); local grounding: `scratch/math0_maintained_abc/INVENTORY_SUMMARY.md` (LPI-164), `repos/math0/studies/strassen-positivstellensatz-converse/README.md`, `scratch/lpi163_daze_full_paper/DazeCounting.lean`.
- **Method:** SOP-25 recursive why-peel + SOP-27 four-test false-bedrock sieve (T1 target/info · T2 strip-to-structure · T3 operator-engagement test · T4 exact boundary tag) + SOP-22b cross-portal braiding. Law-5: no vocabulary smuggling; every convergence tag carries its falsifiable kill gate.
- **Mode:** READ-ONLY on GitHub and all target repos. Only this file, the digest, and the `cartography/frontier_portals.md` append were written.

---

## 0. Sieve legend

| Test | Question |
|---|---|
| T1 | What is actually claimed vs actually measured/compiled? Prototype friction (uncompiled rewrite, upstream pin, unverified receipt) lives here. |
| T2 | Strip all vocabulary to the bare operator/obstruction. What is the mathematical content independent of naming? |
| T3 | Do alternative operators (basis change, dual quotient, SDP/SOS, Schur/Krein, Lean replay) actually engage the obstruction, or fail honestly? |
| T4 | Exact boundary: `TRUE_BEDROCK` (certificate-backed) vs `FALSE_BEDROCK_SUSPECT` / `FALSE_BEDROCK_PEELED`. |

---

## 1. Surprise A — `d3lefts` abc-lean 287-target rewrite & PowerSum/Diagonal rigidity

### T1 — prototype friction vs measured fact

The friction is real but **partially already discharged on our side**. d3lefts's own audit (EXCAVATION_d3lefts §2.9) states: no independent compile of the 287-target `lsernau/abc-lean` rewrite @ `6b1a33c`; "292 expected guards are source assertions, not 292 observed kernel results"; handwritten definitions (Vojta/Faltings/Bombieri–Lang groups) need semantic comparison. **But our LPI-164 inventory records a local kernel verification on 2026-12-18: `Theorems.Abc` rc=0, 3 standard axioms only** (`scratch/portal_lsernau_abc_lean/repo/LOCAL_LEAN_VERIFY_RECEIPT.md`), plus open math0 PR #190 (sharpened `abc_explicit_sharp`, `exp(2^(2^(⌊23n/2⌋+84)))`, 9 modules, leanchecker PASS) and PR #196 (Silverman/Hall-Pillai/Brocard effective bounds). So the T1 delta between d3lefts and us is not "compiled vs uncompiled" — it is *which interfaces* were compiled: we did `Theorems.Abc`; neither side has compiled `PowerSum.LowerBound`, `PolynomialMaps`, or `Skolem`, which are exactly the interfaces d3lefts flags as highest-leverage.

### T2 — strip to structure: what d3lefts adds vs our `abc-improved`

Bare operators in the abc-lean mechanism map that are **new relative to our PR #190/#196 position**:

1. `PowerSum.LowerBound.dotProduct_pow_ne_zero` — weighted n-th-power sums nonzero when pairwise ratios are not roots of unity; threshold depends on degree/discriminant/term-count/projective coefficient height, **not base heights**.
2. Root-of-unity class collapse of collision equations → reduction to a finite weighted alphabet.
3. Finite-alphabet weighted injection with explicit coefficient vectors; diagonal-power rigidity.
4. `Skolem` — recurrence-zero decidability with tower(4,k+121) first-zero bounds and positivity classes.
5. `PolynomialMaps` — Fueter–Pólya classification; no rational polynomial bijections Q²→Q.

Our PR #190 sharpens the *abc constant*; it does not touch power-sum noncancellation, root-of-unity collapse, or Skolem bounds. So the T2 verdict: **genuine new lemma interfaces, not vocabulary** — d3lefts's transfer candidates #1 and #4 (their words: "a shorter path to our existing effective polynomial injection/diagonal rigidity program") name exactly the branch our `studies/abc-improved/` canonical layout should absorb next.

### T3 — does the wire-pseudometric / CAT(0) tree-metric / Strassen restriction work converge structurally?

Strip the geometry vocabulary. The claim chain is: tensor restriction preorder + separating multiplicative functionals → diagonal hierarchy obstruction → **wire pseudometric inconsistent with all tree metrics** (`src/New/Seed/Main.lean`) → geodesic step with second-order transverse curvature + Liouville inequality → log-volume rank limits. Critical T3 facts:

- This chain is **ingested from the abc-lean third-party claim chain** (Alpöge–Anonymous–Claude → Sernau rewrite); d3lefts proves none of it and says so ("statements ingested, not proved by d3lefts"; their own caveat: "geodesic norm resemblance is not an equivalence").
- Our `math0/studies/strassen-positivstellensatz-converse` already proves the **constructive finite-profile counterpart** of Strassen's asymptotic spectrum theorem: on `TensorProfile = ℕ⁴` every rational spectral point is a coordinate projection; spectral domination ⇔ catalytic domination; exact rational Fourier–Motzkin separation; 204 theorems, pure-Init Lean 4.36.0, zero Mathlib, leanchecker PASS. Its honest boundary states the infinite-dimensional real theorem (compact Hausdorff spectrum via Zorn/Hahn–Banach) is **not** proved.
- Therefore the structural convergence is **only at the preorder/spectral-point level** (asymptotic restriction, multiplicative functionals = spectral points) — where we already hold the constructive finite counterpart. The pseudometric/tree-metric/CAT(0) *geometric* layer is where d3lefts's claims live, and that layer is (a) uncompiled, (b) third-party, (c) explicitly disclaimed by their own audit as non-equivalent. The geometric vocabulary overlap with our CAT(0) framework is **T1/vocab, not structural convergence**.

### T4 — tag

- Toolchain seam (Lean 4.36.0 + Mathlib `fc4f59e` pin, 3-axiom allowlist, comparator Challenge/Solution): **TRUE_BEDROCK** (measured on both sides; same pin).
- PowerSum/root-of-unity/finite-alphabet interfaces as reusable operators for `abc-improved`: **TRUE_BEDROCK candidate** — pending the pinned compile kill gate (Strike 2).
- "Wire pseudometric inconsistent with all tree metrics" as an obstruction to our Strassen/CAT(0) framework: **FALSE_BEDROCK_SUSPECT** — uncompiled ingested claim, geometric-vocabulary overlap, own-audit disclaimer; our constructive finite-profile framework does not depend on the infinite-dimensional geometry it supposedly obstructs.

---

## 2. Surprise B — degree-2 Hoeffding/Efron–Stein `Q2 ≤ 105.416` vs sub-100 & the degree-3 pure-cubic shared-core obstruction

### T1 — what is certified vs what is open

Measured/claimed: `native_heterogeneous_q2_105416_unconditional` (run 44094971286, PR #702) and `actual_source_q2_23802_unconditional` (run 43732382337, PR #587) — kernel-certified *by author claim*, finite independent product, common finite alphabet, heterogeneous marginals incl. zero atoms, degree ≤ 2, pointwise bounded. Open: `unrestricted_sub100_unconditional: "not_proved"`; infinite-product Q2 conditional only; degree-3 exponent-two open. No independent replay of either run exists (excavation performed no Lean build).

### T2 — why sub-100 stalls (peeled)

Strip "Q2 coefficient" to: the optimal constant C in an exponent-two influence/variance inequality on finite product spaces with heterogeneous marginals. The stall is an **optimization plateau, not an obstruction**: their method (Hoeffding/Efron–Stein degree-2 decomposition + kernel-certified coefficient optimization over heterogeneous marginals) converges to ≈105.416 and the marginal-optimization landscape (zero atoms allowed) has no certified lower bound saying sub-100 is impossible. "not_proved" in their catalogue is an honest gap statement, not a bedrock claim.

### T3 — do exact-rational SDP/SOS or Schur/Krein operators engage it?

- **theslyprofessor flag-algebra/Cholesky (C_96a machinery: 43 exact integer Cholesky PSD blocks, 242 AM-GM cones):** in-principle applicable *iff* the degree-2 inequality on a finite alphabet can be written as a rational-function SOS over the alphabet with marginal-probability denominators. Heterogeneous marginals with zero atoms make the polynomial non-homogeneous with denominators — exact-rational SOS over ℚ with denominator clearing is expressible but the certificate size explodes with alphabet size. **Honest verdict: CONDITIONAL — engagement is expressible but untested; this is exactly the falsifiable experiment of Strike 5.**
- **continuum Schur-complement/Krein operators:** these engage integral operators on continua. The Q2 problem is finite-dimensional; transfer would have to go through a discretization limit that reintroduces exactly the infinite-product conditionality d3lefts already flags as open. **Verdict: NO-TRANSFER (honest failure) for the finite sub-100 question; CONDITIONAL only for the infinite-product limit.**

### T4 — is the degree-3 obstruction true bedrock?

Their flagged open problem: "an exact pure-cubic shared-core family defeats the quadratic fourth-moment shortcut." Peel: this is a **technique-level** obstruction (one proof route — the fourth-moment shortcut — fails on an explicit family), not a **statement-level** one (no lower-bound certificate against exponent-two at degree 3 exists anywhere in their catalogue). **T4 tag: FALSE_BEDROCK_SUSPECT.** The sub-100 stall: **FALSE_BEDROCK_SUSPECT** (optimization plateau). The only TRUE_BEDROCK here is the measured fact that no independent replay of run 44094971286 exists.

---

## 3. Surprise C — `thomasprellberg` citing our `math0/tree/46ddfa8/teorth_c98a` + unformalized Theorem 2 (`C_98 ≥ 1.568320049862615`)

### T1 — the live connection and the two distinct asterisks

Prellberg's `peeling/README.md` references `Foundation-0/math0/tree/46ddfa8/teorth_c98a` — a **confirmed live citation of our pillar repo**. Every C_98 lower bound in `constants/98a.md` is asterisked "pending independent outside verification." Peel the asterisk into **two different objects**:

1. **Certificate asterisk** — the computational certificates (prime-tail 48-cell patch, Python `Fraction` + C++ `__int128`, SHA-256 pinned inputs) that no outside party has replayed.
2. **Theorem asterisk** — Theorem 2 (arXiv:2612.12629, ordered wavefront sweep) itself, unformalized; zero `.lean` files across all 7 repos (measured).

### T2 — the exact bottleneck in Theorem 2

Bare structure: given density H ≥ 0 constant on mesh cells, clock T(x,y)=√x+√y+Φ(x,y) with Φ piecewise-affine, line load A_L ≤ A, angular kernel J(p) ≤ K ⇒ `liminf D(n)/n ≥ M·min{2/A, π/√(3K)}`. Proof core: Möbius inversion over primitive lattice directions yielding the log n / ζ(2) = 6 log n / π² factor, plus **bounded-variation error control** for the sweep discretization. The bottleneck is precisely the conjunction: (a) Möbius summation with error terms over primitive directions, (b) bounded-variation control of the piecewise-affine clock on the mesh. Mathlib has `ArithmeticFunction` Möbius inversion and the Basel result ζ(2)=π²/6; bounded variation on mesh-piecewise-affine functions is formalizable but laborious.

### T3 — minimal Lean boundary vs computational replay boundary

- **Computational replay boundary (cheap, closable now):** replay `prime-tail/verify.py` on the pinned SHA-256 inputs with theslyprofessor-style zero-float dual-engine discipline (self-AST float ban, two independent interval engines, planted-error controls). This closes asterisk (1) only.
- **Minimal Lean formalization boundary (expensive):** formalize **Lemma 2** (the deterministic core: H, T, A_L ≤ A, J ≤ K ⇒ liminf bound) with the 40×40 `b_ij` / 41×41 `c_ij` certificate arrays plugged in as exact rationals; the asymptotic Möbius/ζ(2) error control is the expensive residue. Target: `Foundation-0/math0` (we are already cited there).
- **Can the Palomar Challenge/Solution + zero-float witness architecture close the asterisk cleanly?** For asterisk (1): **yes, cleanly** — theslyprofessor's `palomar-c-*-v2` format (Challenge.lean with intentional sorry + Solution.lean + comparator.json 3-axiom allowlist + Palomar preflight CI) wraps finite exact-rational certificate checks; d3lefts's comparator architecture is the same pattern. For asterisk (2): **no** — certificate replay cannot substitute for theorem formalization; only a Lean proof of Theorem 2/Lemma 2 closes it.

### T4 — tag

- Theorem-formalization gap: **TRUE_BEDROCK** (zero Lean files measured; the whole edifice rests on an unformalized theorem).
- Certificate asterisk as an obstruction: **FALSE_BEDROCK_PEELED** — closable by independent replay now (Strike 1), no mathematical content missing.

---

## 4. Surprise D — `theslyprofessor` industrial pipeline (109 merged PRs / 37 Lean Palomar modules / 60-digit Rouché DBN `C_21c` / `dual-matmul-c15b` / `tsp-subtour-c75a`)

### T1/T2 — why the pipeline succeeds at industrial scale (peeled to bare factors)

Measured: 109 merged PRs in teorth/optimizationproblems (GitHub search API; profile README's "34" is stale); 37 kernel-verified modules @ `1cfbe3b9a06c` with per-module `AXIOMS.txt`/`BUILD.log`; ~60 standalone zero-float verifiers; sorry/axiom regex audit over 145 fetched Lean files clean (comment-level matches only; Challenge.lean placeholders by design). Stripped success factors — none is a math operator, all are architecture:

1. **Per-constant decomposition** — one standalone repo per constant; zero integration debt; single-branch mains.
2. **Mechanical exactness enforcement** — zero float literals/`float()`/`math` import/true division enforced by a **self-AST check**, not by discipline.
3. **Dual independent engines by default** (e.g. binary 2^320 Mercator + decimal 10^96 atanh) — cross-engine agreement as the correctness signal.
4. **Planted-error negative controls** (typically 6/6 rejected) in every verifier.
5. **Lean kernel as final arbiter** with comparator.json allowlist = exactly {propext, Classical.choice, Quot.sound} and Challenge/Solution separation.
6. **Upstream integration** via teorth PRs pinning cert commits (`059163751e40…`).

### T3 — the EXACT operator seam: Rouché zero-counting (`C_21c`/`C_21b`) × DAZE counting pivot × continuum Schur/Krein

- **Rouché × DAZE: EXACT operator family.** `DazeCounting.lean` implements zero-counting via **monotone phase winding**: `phase d u = -π - 2 arctan(u/d)` with `phase_velocity` proving `HasDerivAt (phase d) (-2d/(d²+u²))` and `velocity_negative` proving the derivative is strictly negative; `full_turn` proves the phase winds −2π over a symmetric window; `count_squeeze` + `lattice_hit` convert winding into an exact zero count. Rouché's theorem and his C_21c/C_21b verifiers (800-bit exact interval arithmetic on the analytically-continued Davenport–Heilbronn / Epstein zeta) are the same operator family: argument-principle winding counts on analytic functions, certified by exact enclosures. The seam is structural, not vocabulary.
- **continuum Schur/Krein: CONDITIONAL.** de Bruijn–Newman zero-free regions connect to Krein-string/Hamburger-moment spectral theory of the Fourier transform — real operator overlap with Schur/Krein enclosure machinery, but the bridge requires the analytic-continuation layer; untested. Honest tag: CONDITIONAL with a digit-matching kill gate (Strike 4).

### T4 — tag

- Pipeline architecture claim: **TRUE_BEDROCK at process level** (109 merged PRs measured), with the honest caveat that every `formalization.yaml` self-declares `review.status: "unreviewed"` and no independent kernel rebuild was performed in the excavation — which is itself the strike opportunity (Strike 3).
- Rouché × DAZE seam: **TRUE_BEDROCK candidate** (same operator family, both sides inspected at source level).

---

## 5. SOP-22b Cross-Portal Braiding

### Value-multiplying braids (with kill gates)

| Braid | Content | Kill gate | Verdict |
|---|---|---|---|
| **B×C (strongest)** | theslyprofessor zero-float + Palomar Challenge/Solution architecture applied to Prellberg's prime-tail C_98 certificate → independent replay receipt closing the "pending outside verification" asterisk; we are already cited at `math0/tree/46ddfa8/teorth_c98a` | Replay of `prime-tail/verify.py` @ `c6e3a845` on SHA-256-pinned inputs mismatches or inputs unavailable | **GENUINE** — closes a world-record asterisk with existing machinery |
| **A×(our abc-improved)** | d3lefts-flagged PowerSum/PolynomialMaps/Skolem interfaces @ `6b1a33c` compiled into our `studies/abc-improved/` canonical layout (extends LPI-164's `Theorems.Abc` verification; consolidates PR #190+#196) | Pinned build fails or hypotheses (number-field setting, effective-subspace dependence, projective coefficient height) mismatch our setting | **GENUINE** — new lemma interfaces, not vocab (T2 §1) |
| **D×DAZE (Rouché braid)** | DazeCounting.lean phase-monotonicity lemmas as Lean analytic backbone + his C_21c zero-float interval data as witness → first Lean-kernel DBN zero-count certificate | Match his certified 60 digits or NO-TRANSFER | **GENUINE candidate** — EXACT operator family (T3 §4) |
| **A×B×C (architecture braid)** | Adopt shared Palomar Challenge/Solution + comparator + zero-float + self-AST discipline as the common certification layer across all three portals' targets, with Track S21h pure-Init compiler as Lean backend | One end-to-end demo: Prellberg cert → zero-float replay → comparator-passing Solution.lean, axioms ⊆ 3 standard | **GENUINE at process level** — multiplies value of every other strike |
| A×B (internal to d3lefts) | Their toolchain applied to both abc-lean ingest and Q2 | — | Low cross-value; skip as a standalone braid |
| A×C | PowerSum noncancellation × Möbius/ζ(2) — shared math0 analytic-NT domain, no direct operator composition | — | **WEAK** — domain adjacency only, no composable operator |

### Explicitly killed vocabulary-only clashes (Law 5)

- d3lefts "FWHT/Monarch fourier/kernel/spectral" → Lean kernel, trig tables, block convolution. **NO-TRANSFER.**
- d3lefts "spike" (bio pillar) → spike localization in autocorrelation duality. **NO-TRANSFER.**
- d3lefts wire-pseudometric "geodesic/CAT(0)" geometric vocabulary vs our framework → own-audit disclaimed, uncompiled, third-party. **NO-TRANSFER as geometry; structural overlap only at preorder/spectral-point level (already held constructively by us).**
- theslyprofessor NTT/CRT & integer-FFT vs FWHT/Monarch → different operator family (mod-p NTT ≠ Hadamard over rings). **NO-TRANSFER.**
- theslyprofessor "covering"/"lattice"/"divisor" (quantization/heritage pillars) → Marton PFR covering, ℤ² lattice, divisor-lattice DP. **NO-TRANSFER.**
- thomasprellberg "kernel" (integral kernel J(p) vs GPU kernel), "cuda"/"bitonic" (forked mvr code), "lattice" (ℤ²), "rotational" (grid symmetry ρ) → **NO-TRANSFER.**
- thomasprellberg ζ(2) as "spectral_inertia_duality" hit → ζ(2) appears as a constant factor from Möbius summation, not a spectral duality. **Downgraded: EXACT only as analytic-NT operator (Möbius inversion), not as spectral inertia.**

---

## 6. Ranked top-5 next strikes

| # | Strike | Exact target | Falsifiable kill gate | Expected unlock |
|---|---|---|---|---|
| 1 | **Independent replay of Prellberg prime-tail C_98 ≥ 1.568320049862615** with zero-float dual-engine discipline; publish replay log | `thomasprellberg/no-three-in-line-wavefront-certificate` `prime-tail/verify.py` @ `c6e3a845`, SHA-256-pinned `changed.dat`/`f2000000.json` | Pinned inputs unavailable or replay mismatch | Closes the "pending outside verification" asterisk on the world-record C_98a lower bound; reinforces our live `math0/tree/46ddfa8/teorth_c98a` citation (B×C braid) |
| 2 | **Pinned compile of abc-lean high-leverage interfaces** `PowerSum.LowerBound` (`dotProduct_pow_ne_zero`), `PolynomialMaps`, `Skolem` @ `6b1a33c` (Lean 4.36.0, Mathlib `fc4f59e`), extending our LPI-164 `Theorems.Abc` verification into `studies/abc-improved/` | `lsernau/abc-lean` @ `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`; consolidate math0 PR #190 + #196 | Build/comparator fails, or statement hypotheses mismatch our abc-improved setting → NO-TRANSFER | Base-height-independent threshold + root-of-unity class collapse + finite-alphabet weighted injection as reusable exact operators; discharges the T1 friction d3lefts cannot clear alone |
| 3 | **Feed theslyprofessor's exact-rational cert JSON into Track S21h pure-Init Lean certificate compiler** | `theslyprofessor/opt-lean-palomar-2026-12` `C_53a_v2` @ `1cfbe3b9a06c` → `Foundation-0/point-charges` (S21h) | Compiler emits comparator-passing `Solution.lean` proving `c53a_v2_master_certificate` with axioms ⊆ {propext, Classical.choice, Quot.sound}; else seam dead | Confirms the EXACT toolchain seam; comparator-format interoperability between his 109-PR pipeline and ours; independent review he explicitly invites ("unreviewed") |
| 4 | **Rouché × DAZE braid: Lean-kernel DBN zero-count certificate** | `theslyprofessor/davenport-heilbronn-dbn-c21c` @ `2e53142457cf` (60-digit) + `scratch/lpi163_daze_full_paper/DazeCounting.lean` phase lemmas → `Foundation-0/continuum` | Match his certified digits with DazeCounting phase-monotonicity backbone + his interval data as witness; failure ⇒ NO-TRANSFER | First Lean-kernel zero-counting certificate for the de Bruijn–Newman constant; falsifiable test of continuum Schur/Krein engagement |
| 5 | **Q2 sub-100 attack via exact-rational SOS** | Replay d3lefts run 44094971286 (blob `b1e9f129…`, `native_heterogeneous_q2_105416_unconditional`), then formulate the finite-alphabet heterogeneous-marginal degree-2 inequality as denominator-cleared rational SOS using theslyprofessor's C_96a Cholesky-PSD machinery → `Foundation-0/math0` | Replay fails on our toolchain, or SOS formulation demonstrably cannot express the Hoeffding/Efron–Stein decomposition → NO-TRANSFER | Either sub-100 progress or an honest structural map of the degree-2 plateau; T4 adjudication of the degree-3 "obstruction" (currently FALSE_BEDROCK_SUSPECT) |

---

## 7. Honesty notes

- All portal "verified" statuses are author claims unless marked measured; no Lean toolchain run was performed in this peel. Our own LPI-164 `Theorems.Abc` kernel verification (2026-12-18) is the one exception, recorded in `scratch/math0_maintained_abc/INVENTORY_SUMMARY.md`.
- The abc-lean corpus is a third-party claim chain (Alpöge–Anonymous–Claude → Sernau rewrite); this report treats its interfaces as targets, not truths.
- `d3lefts/c1c-upper-bound-0.4107671442` is CC BY-NC-SA 4.0 (non-commercial) — license constraint on any transfer from that specific development; `nightfall-erdos36-lean` is Apache-2.0.
- Nothing was posted, commented, or modified on GitHub; all reads were local files plus the prior excavations' preserved raw artifacts.

# Wave 2 Cross-Portal Operator Braid W2-4 — REPORT

Working dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_lattice_dither_braid/`
Verifier: `verify_lattice_dither_braid.py` (exact-ℚ via `fractions.Fraction`; empirical via stdlib `random`; **zero bare `assert`, zero third-party imports, zero `__pycache__`**).
Parity receipt: the verifier passes all three required invocations —

```
python3 -I -B            verify_lattice_dither_braid.py   # OK
python3 -I -O -B         verify_lattice_dither_braid.py   # OK
python3 -I -B -W error   verify_lattice_dither_braid.py   # OK
```

Three portals (all December 2026) are audited against `Moissanite-Labs/siliquant`, `Foundation-0/incentre-lattices`, `Foundation-0/point-charges` (all three present as local checkouts under `[REDACTED_SECRET:unix_home_path]/Projects/`). Verdicts are **PASS / OBSTRUCTED / KILLED** with an exact-ℚ calculation plus a matched null on every promoted transfer.

---

## Transfer 1 — OPH fair-coin spare allocation ↔ Schuchman dithered quantization

**Verdict: PASS (genuine unlock with an exact gap).**

### 1.1 OPH operator (verbatim)

From `observer-patch-holography/model/candidate_laws/unison/entropy/gate.py` and its README. At each comparison of two neighbouring homes the Unison Arc law balances loads `a, b`. Where the incoming total `a+b` is odd, one unit is spare and goes to the home with the **higher of two noisy split readings**:

```
R = 1  iff  (a + b) is odd            (spare unit present)
J = 1  iff  (a - b)(x - y) < 0        (repair reversed the order)
```

The split readings are `lo, hi = delta + sqrt(2/s)·N₁, delta + sqrt(2/s)·N₂` with independent unit Gaussians and `s = 1/3`; the coin is `J = 1[lo > hi]`, i.e. `J = 1[G₁ > G₂]` after the common signal `delta` cancels in the difference. The entropy-ceiling identity (verbatim):

```
H(p) + Σ_j p_j (−ln m_j) = −ln c − D(p ‖ q)          (at p = q: = −ln c)
ceiling = ln(1/m₀ + 1/m₁)                            (max over reweightings p)
```

Recorded counts (release `20261218-spectra-v1`): `N(R=0,J=0)=39,121,582`, `N(R=0,J=1)=0`, `N(R=1,J=0)=390,964`, `N(R=1,J=1)=391,294`. Reproduced exactly by the verifier:

| Quantity | Value (verbatim) | Verifier |
|---|---|---|
| left side `H(q)+Σq_j(−ln m_j)` | 4.625604 nats | 4.625604 ✓ |
| `−ln c` with fair `c = N(R=1)/2N` | 4.625190 nats | 4.625190 ✓ |
| left − fair right | **+0.00041 nats** | 0.00041 ✓ |
| ceiling − left | 3.5×10⁻⁹ nats | 3.5×10⁻⁹ ✓ |
| defect `ln(c₀/c₁)` | −0.00084 nats | −0.00084 ✓ |

The root README's **0.003-nat** entropy-ceiling bound is satisfied with margin (0.00041 < 0.003). ✓

### 1.2 Schuchman's theorem (verbatim condition)

For a uniform mid-tread quantizer `Q_Δ(x) = Δ·⌊x/Δ + 1/2⌋` and **subtractive** dither `d` with characteristic function `Φ_d(u) = E[e^{iud}]`, the total error

```
e = Q_Δ(x + d) − d − x
```

is statistically **independent of `x`** and uniform on `[−Δ/2, Δ/2]` **iff** `Φ_d(2πk/Δ) = 0` for all integers `k ≠ 0` (Schuchman 1964).

Exact-ℚ / exact-form CF evaluation (verifier `schuchman_cf`):

| Dither | `Φ_d(u)` | `Φ_d(2πk/Δ)`, k≠0 | Schuchman-optimal |
|---|---|---|---|
| RPDF (uniform, 1 LSB) | `sin(uΔ/2)/(uΔ/2)` | `sin(πk)/(πk) = 0` | **yes** |
| TPDF (triangular, 2 LSB) | `[sin(uΔ/2)/(uΔ/2)]²` | `0` | **yes** |
| Gaussian (OPH) | `e^{−σ²u²/2}` | `> 0`, never 0 | **no** |
| Laplace (heavy-tail) | `1/(1+b²u²)` | `> 0`, never 0 | **no** |

`sin(πk)=0` verified to machine zero (`|sin(πk)| ≤ 1.3e-16`) for `k=1..8`; the Gaussian and Laplace log-CFs stay finite and negative for all finite `u`.

### 1.3 The exact gap (the honest transfer)

The OPH gate is a **1-bit subtractive fair coin**: the two readings share the signal `delta`, and the difference `lo − hi` cancels it, leaving pure noise. Hence `P(J=1|R=1) = 1/2` **exactly** for any symmetric (exchangeable) noise — including correlated Gaussian noise at any `ρ < 1`, and heavy-tailed Laplace noise. There is **no correlation threshold** for the fair coin; the only thing that biases it is an asymmetric mean offset (OPH's own biased-gate control (b) at offset `δ=0.4353`, stated bias 0.05).

The equivalence to Schuchman is therefore **only first-moment-level**, not full-independence-level:

| Certificate | RPDF | TPDF | Gaussian (OPH) | subtractive-uniform |
|---|---|---|---|---|
| `bias(x) = E[Q(x+d)−x]` | **0** | **0** | ≠ 0 | 0 |
| `var(x) = E[(Q(x+d)−x)²]` | input-dependent | **Δ²/4 const** | input-dependent | `Δ²/12 const` |
| full independence | no | no | no | **yes** |

Measured by the verifier (`dither_moments`, off-grid inputs `x ∈ {−0.4,−0.2,0.1,0.3,0.45}`, `Δ=1`): RPDF/TPDF `|bias| < 0.01`; narrow-Gaussian `max|bias| > 0.02` (e.g. +0.133 at `x=−0.2`); TPDF `var` spread < 0.01 (constant); RPDF `var` spread > 0.01 (input-dependent); subtractive-uniform `var ≈ 1/12` at every `x`.

**Conclusion:** OPH's `0.003`-nat bound is a *first-moment (unbiasedness)* certificate — correctly claimed, and it does hold under correlated/heavy-tailed noise — but it is **strictly weaker** than Schuchman's full error-independence. For `SiliQuant` block quantizers (2/3/4-bit weights & activations, `H_a = H + aI` covering-radius rounding), Schuchman-optimal **subtractive uniform** dither gives the strictly strongest error-decorrelation certificate; **TPDF** (non-subtractive) is the next-best white-error certificate (`E[e]=0`, `E[e²]=Δ²/4` constant); **Gaussian** dither decorrelates nothing beyond marginal symmetry.

### 1.4 PR candidates

- `Moissanite-Labs/siliquant`: add a `studies/dither-moment-hierarchy` study — exact-ℚ Schuchman CF gate + `bias(x)`/`var(x)` nulls for RPDF/TPDF/subtractive-uniform against the existing block-quantized rounding (`shape/certified.py`, `harness/tq.py`), targeting a deterministic-rounding-vs-dithering error-decorrelation certificate.
- upstream `FloatingPragma/observer-patch-holography`: issue/note clarifying that the fair gate is Schuchman-*first-moment*, not full-independence, and that the Gaussian split-contrast is not CF-zero.

---

## Transfer 2 — Hexagon Lemma 4.1 + Lemma 6.1 ↔ incentre-lattices / point-charges / siliquant

**Verdict: Lemma 4.1 PASS (genuine closest-vector isolation). Lemma 6.1's claimed dyadic obstruction REFUTED — the 1/3 is a construction artifact, not an obstruction.**

### 2.1 Verbatim statements (`portal_hexagon_2612_02490/raw_paper.txt`)

**Lemma 4.1 (Isolation):** "If `|i − C| ≤ (B^{k0} − 1)/2`, among all representations in (4.2) with unrestricted squared norm the unique shortest one is the balanced expansion, with `|x_j| ≤ (B−1)/2`. Every other one has squared norm larger by at least two."

**Lemma 6.1 (Common weights):** For `A ≥ 2` even, `B = A² + 1`, `N₀ = 4B`, `R(v,w) = ‖v‖² + ‖w‖²`, `a_j(z) = #{(v,w) ∈ Z^{2h} : v + Aw ≡ z mod B, R(v,w) = j}` — "Put `H_h = ⌊hN₀²/12⌋`. There are rational numbers `c₀,…,c_{H_h}` such that `Σ_{j=0}^{H_h} c_j a_j(z) = 1` for every `z`."

**Example 6.2:** `A=2, h=2 ⇒ B=5, H_h=66`. `c₀=1, c₂=−15, c₆₆=1/3`, zero elsewhere. Enumeration in `[−8,8]⁴` gives `(a₀,a₂,a₆₆)=(1,0,0)` for the zero label and `(0,1,48)` for all other labels.

**Construction (proof of Lemma 6.1):** `L_B` = zero-residue lattice, basis `(B,0),(−A,1)`, Gram matrix `G = 2B[[B,−A],[−A,1]]`, `det G = 4B²`. Theta column `θ_δ`, Weil matrices `U_T, U_S0` with `S₀⁴ = I` and `S₀² = (S₀T)³` ⟹ the **twelfth power of the character is trivial**, so a weight-`12hm₀` modular form is used; the valence formula gives the degree bound `≤ hm₀`, hence `H_h = ⌊hN₀²/12⌋`.

### 2.2 Exact-ℚ results

Verifier `verify_example_62` reproduces Example 6.2 exactly: `H_h = 66`; the `(a₀,a₂,a₆₆)` triples are exactly `{(1,0,0),(0,1,48)}`; and the paper's weights satisfy `Σ c_j a_j(z) = 1` for every `z ∈ (Z/5)²`.

**Key finding — the trivial dyadic solution.** The integer weights `c₀ = c₂ = 1` also satisfy the identity, because `a₀(z) + a₂(z) = 1` for every `z` (the 24 norm-2 vectors map bijectively to the 24 nonzero cosets). The verifier confirms `a₀(z)+a₂(z) = 1` for all 25 labels. This is a **dyadic (in fact integral) common-weight identity**, so the Turn-0 diagnosis "Example 6.2 has p-divisible denominators obstructing dyadic realization" is **refuted as an obstruction**: the identity itself has dyadic solutions; the `1/3` is a property of the *specific theta-series solution the paper exhibits*, not of the identity.

**Where the 3 actually comes from.** For `B=5`, `det = 4B² = 2²·5² = 100`, so `3 ∤ det`. The factor 3 enters through the modular-form **weight `12 hm₀`** (`12 = 2²·3`), forced by the `S₀⁴=I`, `S₀²=(S₀T)³` relations (the 12th power of the Weil character is trivial). Verifier `dyadic_denominator_analysis` checks `det = 100` and `3 ∤ 100`, `12 = 2²·3`. The honest obstruction theorem is therefore: **the theta-series construction produces denominators dividing `12·|D|^k`, and the `3` in `12 = 2²·3` — not any prime dividing `det` — is what admits the `1/3` in Example 6.2.** There is no arithmetic obstruction to dyadic common-weight identities; the paper's `1/3` is a *construction* artifact (and the paper itself flags it: "will also serve in characteristic three").

**Lemma 4.1 verified exactly** (`verify_lemma_41`, `B=5, k₀=2`, full digit enumeration `[−6,6]²`): for every balanced-representable `i`, the balanced expansion is the unique minimum-squared-norm representation and every other representation has squared norm larger by at least 2 (observed gaps ≥ 16). This is a genuine closest-vector isolation statement — the balanced signed-digit expansion is the unique lattice point minimizing `‖x‖²` on its value coset, with a rigid norm gap.

### 2.3 Braid verdicts

- **Lemma 4.1 (sphere isolation, norm gap ≥ 2):** genuine exact operator for `incentre-lattices` / `point-charges` nearest-point & covering work (unique closest vector + explicit gap). **PASS.**
- **Lemma 6.1 "p-divisible denominator" as an obstruction:** **REFUTED** (dyadic identity exists). The only surviving, honest statement is that the theta-series *method* carries the factor 3.
- **Common-weight identity as an operator:** genuine theta-series/monoid functional, but not (on current evidence) an obstruction to dyadic hardware.

### 2.4 PR candidates

- `Foundation-0/incentre-lattices`: formalize/verify the Lemma 4.1 balanced-expansion isolation (unique closest vector with `‖·‖²` gap ≥ 2) in its Pure-Init Lean 4.36 discipline, as a closest-vector uniqueness lemma for `D_n`/`E_8`-adjacent codebooks.
- `Foundation-0/point-charges`: record the *corrected* obstruction (the factor 3 arises from `12=2²·3` in the weight, not `3|det`) as an errata-grade note; do not port the "p-divisible denominator blocks dyadic" claim.

---

## Transfer 3 — Three-way bare-operator braid (Erdős #361 V_G / Schuchman / Hexagon)

### 3.1 Verbatim Erdős #361 operator (`portal_2612_28414/raw_paper.txt`)

```
μ_G(Ω;d) = (1/|G|) Σ_{g∈G} Leb(Ω_g ∩ [0,d]),
V_G(ν;d) = sup_{Ω admissible} μ_G(Ω;d)          (Ω closed additive submonoid of
                                                 [0,∞)×G with (1,ν) ∉ Ω)
B_G(ν;d) = max{ S(d),  d·δ_G(ν),  max_{p∈P_G(ν)} P_p(d) }
```

**Theorem 1.6:** `V_G(ν;d) = B_G(ν;d)` for every finite abelian `G`, every `ν ∈ G`, every `0 < d ≤ 1/2`. The extremal value is the max of **three explicit constructions** (subgroup ray `[0,∞)×H`, interval staircase `U_k×G`, prime staircase graded mod `p`).

Exact-ℚ checks (`verify_erdos_361`): `S(1/4) = P₅(1/4) = 1/20` (three-way zero-slack tie); `1/4 + 1/16 = 5/16` (Corollary 1.2, `4∤n`); `1/4 + 1/20 = 3/10` (`4|n`); `S(1/3) = 1/12`; minimal period `L(1/20) = 12`.

### 3.2 Matched-null comparison and verdicts

| Braid | Exact-ℚ calc | Matched null | Verdict |
|---|---|---|---|
| (a) Erdős `V_G(ν;d)` ↔ siliquant codebook avoiding one catastrophic zero/overflow codeword | `V_G = B_G` verified | none (packing/monoid ≠ covering/point) | **KILL** — surface analogy |
| (b) OPH Schuchman ceiling ↔ siliquant dithered/covering rounding | moment hierarchy verified | `bias(x)=0` (RPDF/TPDF) vs ≠0 (Gaussian) | **PASS** |
| (c) Hexagon isolation/common-weights ↔ incentre-lattices | Lemma 4.1 gap verified; dyadic identity found | norm-gap ≥ 2 matched | **Lemma 4.1 PASS; common-weight obstruction KILL** |

**Why (a) is killed.** `V_G(ν;d)` maximizes truncated area of an additive **monoid** under a forbidden **monoid-image** `(1,ν)` — a *packing* problem. SiliQuant codebooks solve *covering*-radius rounding (nearest point) and avoid a single **point** codeword (zero/overflow), not a generated monoid. The extremal dual (packing vs covering) and the avoidance object (monoid closure vs point) both differ. The exact-ℚ `V_G = B_G` fact is real and verified, but it is a standalone additive-combinatorics result; the direct braid to codebooks does not survive an exact operator match.

**Why (b) passes.** The dither moment-hierarchy is an exact, matched operator with a measurable null (`bias(x)`, `var(x)`); the Schuchman CF-zero condition is a crisp exact gate. This is the strongest transfer.

**Why (c) splits.** Lemma 4.1's unique-shortest-vector + gap is a genuine closest-vector operator with an exact null (gap ≥ 2). Lemma 6.1's claimed dyadic obstruction fails: a dyadic identity exists, so that half of the braid is killed.

### 3.3 PR candidates

- `Moissanite-Labs/siliquant`: dither-moment-hierarchy study (see 1.4).
- `Foundation-0/incentre-lattices`: Lemma 4.1 isolation formalization (see 2.4).
- `Foundation-0/point-charges`: corrected obstruction note (see 2.4).
- **No** PR for the Erdős `V_G` ↔ codebook braid (killed as surface analogy).

---

## Verification receipt

```
python3 -I -B            verify_lattice_dither_braid.py  -> ALL CHECKS PASSED (exit 0)
python3 -I -O -B         verify_lattice_dither_braid.py  -> ALL CHECKS PASSED (exit 0)
python3 -I -B -W error   verify_lattice_dither_braid.py  -> ALL CHECKS PASSED (exit 0)
__pycache__/*.pyc count: 0
```

Zero GitHub pushes, zero PRs opened, zero bare `assert` statements, zero third-party imports. All exact parts use `fractions.Fraction`; all empirical parts use stdlib `random` with fixed seeds.

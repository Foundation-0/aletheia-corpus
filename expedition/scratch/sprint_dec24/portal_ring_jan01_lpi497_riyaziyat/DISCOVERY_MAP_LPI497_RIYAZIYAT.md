# LPI-497 Phase-1 Discovery Map — Riyāḍiyyāt Convergence Weaver & Adversarial Skeptic

**Date:** 2027-01-01. **Wall:** `LPI-479` Phase-1 only. No Lean boilerplate, no R4/PR/apros packaging.
**Seat:** `riyaziyat-skeptic-weaver`.
**Audit script:** `probes/skeptic_audit_lpi497.py` (stdlib `Fraction` / `math`, re-run in this session).

**Grades.** `N2` = identity or inequality executed in this session. `N1` = read from a primary file, the RAG node, or a sibling map, and not re-executed here. `N0` = refused, deduplicated prior art with no new operator, or an empty peer deliverable.

**Phase-2 line.** This ring has **zero** `ESCALATE_TO_PROVER` targets. One conditional re-entry (`bayt-al-hikma#43` bit split). Everything else is `HOLD_NO_PR` or `REFUSED`.

---

## 0. What was actually on disk

| Source | State at audit |
|---|---|
| `@tusi-khayyam-algebra`, `@kashi-haytham-yunus`, `@farisi-munim-bayt` | Briefs only. Board rows are the coordinator assignments. `stdout.json` empty. No `TUSI_KARAJI_ALGEBRA_PORTAL.md`, `KASHI_HAYTHAM_YUNUS_PORTAL.md`, or `FARISI_MUNIM_BAYT_PORTAL.md`. `probes/` was empty before this audit script. |
| `@portal-ring-neon` seq 5 | Posted cross-family checks. Recomputed below. Where a printed digit differs, the probe value is the one used. |
| `LPI-495` | `NEON_DISCOVERY_MAP_LPI495.md` and `DISCOVERY_MAP_LPI495.md` both landed. The skeptic map is the one followed here: `GtzWeighted 6 3` is `RE_ENTER_PORTAL_C`, and `Δ(Pal_n^G)=0` is `N0`. |
| `LPI-496` | Briefs plus the neon board post. No portal file, no probe, no discovery map. Mādhava / *Yuktibhāṣā* / Pāṇini comparisons use RAG nodes plus the neon post, and are marked as such. |
| `epistemic_rag.sqlite` | 2052 nodes, 30208 edges, `built_utc=2027-01-01T12:00:23Z`, `graph_sha256=736f55a654a98e7c48a03b9d4b657e2ef9452b10bc998b4d152402ebe8c9db19`. |

---

## 1. RAG collisions (prior art, so these are not new operators)

Queried nodes and the edges that matter:

| Node | What it already stores |
|---|---|
| `tradition:T1_islamicate_golden_age` | Al-Kāshī `sin 1°` Banach cubic with rational majorant `L=1/625`; chord doubling that avoids the `2k+2` bit cancellation; Al-Ṭūsī opposing-pair curl and the `S^2` hippopede; Al-Bīrūnī `κ_sub=215989/11`. |
| `op:banach_cubic_contraction` | The cubic fixed-point iteration and the conjugate rationalization. |
| `op:antagonistic_opposing_pair` | Planar counter-rotating cancellation. Edge `PROVES_OPERATOR` into `lean:track-s90/HeritageExactOperators.lean`. |
| `obs:s2_hippopede_curvature` | Transverse figure-8 defect when the planar couple is lifted to `S^2` or `SU(2)`. |
| `op:rigid_polyhedra_geometry` | Khayyām curvature trichotomy, Ibn al-Haytham reflection, al-Fārisī rainbow caustic. |
| `op:madhava_rational_remainder` | Kerala `R_1, R_2, R_3` cutting the alternating `π/4` tail through `O(1/n^7)`. |
| `op:panini_c1p_partition` | 14-*Śivasūtra* consecutive-ones partition. `N0` as a compression theorem already. |
| `tradition:T3_south_asian_prosody_grammar_kerala` | Piṅgala ranking, Pāṇini C1P, Mādhava end-corrections. |
| `lean:track-s90/HeritageExactOperators.lean` | 20 pure-`Init` theorems, 0 Mathlib, 0 `sorry`. Read, not recompiled (`N1`). |
| `repo:Foundation-0/bayt-al-hikma`, `lpi:LPI-494` | Issue `#43` is the live language benchmark, staged at `lpi494_weft104_bayt43_kernels103_128/raw_t0/bayt_al_hikma_43_body.md`. |
| Heritage metadata only | `sharaf_al_din_al_tusi/.../al_muadilat`, `al-Karajī/al-Fakhrī`, Khayyām *al-jabr*, al-Kāshī *Miftāḥ*, Naṣīr *Tadhkira* and *Shakl al-qitāʿ*, Ibn al-Haytham *al-Manāẓir*, al-Fārisī *Tanqīḥ*. Summaries are catalogue lines. They do not store a measured operator. |

Track S90 statements used as the dedup wall (`N1`, file read):

- Thm 1 `tusi_planar_curl_annihilation`: planar curl cancels, `R s + R(-s) = 0`.
- Thm 3 `tusi_spherical_hippopede_obstruction`: for `sa>0`, `ca<D`, `st≠0`, `ct>0`, the cleared transverse term `2 sa (D-ca) (st^2) ct > 0`.
- Thm 5–6: cubic Banach contraction; on `[0, 1/50]` the `sin 1°` map contracts by `1/625`.
- Thm 7–8: rationalized chord identity and the `4 B^2 (2D-s) < 2D` cancellation wall.
- Thm 9–11: Klein-disk acute defect, conic-tangency cusp `Δ = -4a^3-27b^2 = 0` at `a=-3r^2`, `b=2r^3`, and the mod-2 obstruction for `x^3-3x-1`.
- Thm 15 `farisi_rainbow_caustic_order_strict`: for `n=np/nq>1` and order `k≥1`, the cleared gap numerator is `(np^2-nq^2)(2k+3)`. At `np=4, nq=3, k=1` that numerator is `35`.

---

## 2. Independent checks (`N2`)

### 2.1 Sharaf al-Dīn al-Ṭūsī shift, Hermite minors, Lee–Yang

On `a x^2 - x^3`, the shift `x = 2a/3 + u` kills the linear term. The constant term equals `4a^3/27`.

| `a` | `c0` | `c_max=4a^3/27` | linear coeff |
|---:|---:|---:|---:|
| 3 | 4 | 4 | 0 |
| 6 | 32 | 32 | 0 |
| 9 | 108 | 108 | 0 |

Newton-sum Hankel of the roots, leading principal minors:

| Roots | Minors `(m1, m2, det)` | Sign changes in `(1, m1, m2, det)` | Signature |
|---|---|---:|---:|
| `(1, 2, 3)` | `(3, 6, +4)` | 0 | `+3` |
| `(1, 1±i)` | `(3, -6, -4)` | 1 | `+1` |

Both Hankel determinants are nonzero, so both forms have rank 3. Neon’s tuples match exactly.

Cubic discriminants of the same polynomials (`x^3-6x^2+11x-6` and `x^3-3x^2+4x-2`):

- three real roots: `Δ = +4`
- one real root and a conjugate pair: `Δ = -4`

So at degree 3 the **sign** of `Δ` already separates these two chambers. The zero set `Δ=0` is the multiple-root locus and is the same equation over `ℂ`. The posted sentence that only the Hermite signature detects real roots overstates the degree-3 case. Signature is the invariant that still works once degree is at least 4, where `Δ>0` no longer means “all roots real.”

Lee–Yang image posted as `Q(w)=27/8 + (45/4) w^2 + (11/8) w^4`. As a quadratic in `z=w^2`:

- `A=11/8`, `B=45/4`, `C=27/8`, `Δ=108`, sum of `z`-roots `= -90/11 < 0`, product `= 27/11 > 0`. Both `z`-roots are negative, so `Q` has no real `w`-root.
- The middle-sign flip `27/8 - (45/4) w^2 + (11/8) w^4` has the **same** `Δ=108`, sum `= +90/11 > 0`, product `> 0`. Both `z`-roots are positive, so there are real `w`-roots.

`Δ=108` is shared by a polynomial with real roots and a polynomial with none. The real-root certificate on this example is the sign pattern of the three coefficients together with the sign of the sum of the `z`-roots.

`GtzWeighted 6 3` is untouched. `DISCOVERY_MAP_LPI495.md` already set that cell to `RE_ENTER_PORTAL_C`: the invariant has to fail on a complex `uu*` witness and has to allow equality, because exact ties sit on the boundary. A cubic chamber inequality does not meet either test. Track S90 theorem 10 already records the cusp `Δ=0`.

**Verdict:** `HOLD_NO_PR`. Grade of the arithmetic: `N2`. Grade of a GTZ or `Pal_n^G` bridge: `N0`.

### 2.2 al-Kāshī contraction, against Mādhava and against the mockingbird jet

Map `x ← (sin 3° + 4 x^3)/3`, seed `x0 = sin 3° / 3`.

| Step | Absolute error |
|---:|---:|
| 0 | `7.0876896355667740e-06` |
| 1 | `8.6317516086176216e-09` |
| 2 | `1.0516452292330669e-11` |
| 3 | `1.2812667593564697e-14` |
| 4 | `1.3877787807814457e-17` |

Pointwise Lipschitz factor at the fixed point: `4 sin^2(1°) = 1.2183459618085397e-03`. The interval majorant already proved in Track S90 theorem 6 is `1/625 = 1.6e-03` on `[0, 1/50]`. The posted `1.218e-03` sits inside that proved bound. It is a sharper evaluation of the same map, not a new rate.

The derivative of the iteration at `sin 1°` equals that positive Lipschitz factor. It is a Banach contraction. The mockingbird scalar that `DISCOVERY_MAP_LPI495.md` escalates is the jet `f(1)=1`, `f'(1)=f''(1)=0` for a quintic odd polynomial. Those are different jets. CERT8’s tiny `f'(1)` and `f''(1)` are a missed superattracting contact. al-Kāshī’s factor `1.218e-03` is ordinary linear convergence.

Taylor’s sine at `1°`, four terms (through `θ^7`), absolute error `3.4694469519536142e-18`. Same step count, smaller error, and the input is the radian rather than a precomputed `sin 3°`.

Mādhava on the Leibniz series at `n=50` (this session):

| Truncation | Error vs `π/4` |
|---|---:|
| raw partial sum | `-4.9995002496956431e-03` |
| `R1=1/(4n)` | `+4.9975030436133494e-07` |
| `R2=n/(4n^2+1)` | `-1.9970070042063526e-10` |
| `R3=(n^2+1)/(4n^3+5n)` | `+1.7941204077942530e-13` |

This matches the neon LPI-496 post (`5.00e-3`, `5.00e-7`, `2.00e-10`, `1.79e-13`) and the node `op:madhava_rational_remainder`. It corrects an alternating harmonic tail. It does not compute `sin 1°`.

Payne–Hanek reduces a large argument. The Markov brothers’ inequality bounds a polynomial derivative on an interval. No shared enclosure (same function, same input, width per multiplication) was submitted by either ring. A winner among the three is undefined until that enclosure exists.

**Verdict:** `HOLD_NO_PR`. The contraction arithmetic is `N2` and already `N1` in Track S90. The cross-tradition “who wins trig” bridge is `N0`.

### 2.3 Ibn al-Haytham power sums

Identity `(n+1) Σ_{i=1}^n i^k = Σ i^{k+1} + Σ_{p=1}^n Σ_{i=1}^p i^k`, exact integers:

| `n` | `k` | Holds | Value |
|---:|---:|---|---:|
| 5 | 1 | yes | 90 |
| 5 | 2 | yes | 330 |
| 8 | 3 | yes | 11664 |
| 20 | 4 | yes | 15175986 |

Jyeṣṭhadeva’s `Σ k^p ∼ n^{p+1}/(p+1)` drops the lower-degree terms of this recurrence. Zhu Shijie’s finite-difference piles are the same forward-difference recurrence in another basis. LPI-496 has not posted a *saṅkalita* probe, and nothing in this ring was run on a Buckmaster spline or on `navier-stokes#31`.

**Verdict:** `HOLD_NO_PR`. Identity `N2`. Quadrature engine `N0` (not built).

### 2.4 Ibn Yūnus prosthaphaeresis

Real identity residual on `(0.7, 1.1)`: `5.5511151231257827e-17`.

Off-grid sample, 20 000 pairs, 256-bin uniform angle table on `[0, π]`, seed 1:

| Comparison | Max absolute error |
|---|---:|
| prosthaphaeresis lookup vs true `cos a cos b` | `6.1117238476557645e-03` |
| direct product of the same table cosines vs true | `6.1117238476558755e-03` |
| prosthaphaeresis vs that table product | `4.4408920985006262e-16` |
| Q7 multiply of value-quantized cosines vs true | `1.9726380078921024e-02` |

The product-to-sum rewrite reproduces the table product to a unit in the last place. It does not improve on multiplying the looked-up cosines. The Q7 value quantization is coarser than a 256-entry angle table; that gap belongs to the table, and a direct cosine lookup has it without the rewrite. `kernels#128` is an integer GEMM / RNS front. A throughput multiply of activations never becomes an angle-table gather by this identity.

**Verdict:** `REFUSED` as a `kernels#128` or tensor-core operator. `HOLD_NO_PR`. The brief’s suggestion that the method loses the error comparison to INT8 is the wrong negative result: on this sample the angle table is the more accurate scalar quantizer, and the rewrite does not move that error.

### 2.5 Ibn Munʿim counts, against `bayt-al-hikma#43` and Pāṇini

- Ordered 10-distinct words on a 28-letter alphabet: `P(28,10) = 47,621,141,568,000`. Matches the posted integer.
- Nonempty subsets of a 10-element set: `2^10 - 1 = 1023`. Matches the posted silk count. That integer is the power set.

Issue `#43` (read, `N1`) asks for a benchmark that separates conceptual roles (entities, relations, roles, quantities, scope, negation, modality) from expression, and it warns that root coarsening raises superficial overlap while losing structure. It forbids a universal-invariant claim without a matched reasoning experiment. `P(28,10)` is the cardinality of an injection set. It does not count bits that sit in the *wazn* (Form I versus Form IV causative) rather than in the three radicals.

Pāṇini’s 14-*Śivasūtra* C1P is `op:panini_c1p_partition`, already `N0`. The LPI-496 brief’s live object is the six *kāraka* roles against surface *vibhakti*, with *vivakṣā* promotion. That probe has not landed. Equating either formalism with attention, or with a Turing-complete grammar, is refused in the LPI-496 neon post and is refused again here.

**Verdict on the integers:** `HOLD_NO_PR`, `N2` arithmetic, `N0` as a `#43` result.
**Verdict on the missing measurement:** `RE_ENTER_PORTAL_LPI494` (see U-1).

### 2.6 al-Fārisī primary rainbow

`n=4/3`, `sin^2 i = (4-n^2)/3 = 20/27`.

| Quantity | Probe |
|---|---|
| `i_*` | `59.3911023403°` |
| bow radius `4r-2i` | `42.0296588657°` |
| `D'` for `D = π + 2i - 4r` | `0` |
| `D''` (step `1e-6` on `r'`) | `2.5354627639` |
| S90 gap numerator at `k=1` | `35` |

Posted figures `59.3911°`, `42.0297°`, `D'≈0` match. Posted `D''=2.5344` and the probe’s `2.5354627639` agree through `2.53`; the probe value is the one recorded. `D'=0` and `D''≠0` is the jet of an `A_2` fold of a one-parameter optical generating family. Track S90 theorem 15 already proves the critical angles are strictly ordered for every `n>1` and every reflection order. The mockingbird escalate in LPI-495 is a different polynomial with a triple contact at `1`. Calling the droplet calculation symplectic topology is anachronistic; the typed name is the fold jet above.

**Verdict:** `HOLD_NO_PR`. Numerical jet `N2`. New caustic theorem `N0`.

### 2.7 Operators with no new arithmetic in this session

- **Naṣīr al-Dīn couple.** Planar cancellation is Track S90 theorem 1. The spherical lift is theorem 3 and `obs:s2_hippopede_curvature`. The planar identity is `e^{iθ}+e^{-iθ}=2 cos θ`. No RoPE, spinor, or HoloSphere schedule was modified, and the hippopede defect was not shrunk. **`REFUSED`. `HOLD_NO_PR`.**
- **Khayyām, 14 cubics and the quadrilateral.** Theorems 9–11 already hold the Klein-disk defect, the cusp `Δ=0`, and the rational-root obstruction. No embedding loss, no Poincaré-ball operator, no `elliotglazer` cubic was touched. **`REFUSED` as a hyperbolic-ML operator. `HOLD_NO_PR`.**
- **al-Karajī / al-Samawʾal Laurent division.** Catalogue nodes only. No remainder table was run on `2612.31314` or on any Ising series. **`HOLD_NO_PR`.** Untested, so not graded `N2`.
- **al-Fārisī `σ` and Thābit.** Multiplicativity of `σ` on coprime arguments is classical. Track S90 engine 5 already certifies a Thābit divisor identity. **`HOLD_NO_PR`. `N0`.**

---

## 3. Cross-tradition typed maps (only the ones that survive)

| Pair | Typed relation that holds | What it does not do | Grade | Verdict |
|---|---|---|---|---|
| al-Ṭūsī chamber `c ≤ 4a^3/27` ↔ Hermite signature ↔ LPI-495 discriminant | Degree 3: the sign of `Δ` and the Hankel signature both separate 3-real from 1-real. `Δ=0` is the multiple-root wall. LPI-495 already refused `Δ(Pal_n^G)=0` and refused escalating `GtzWeighted 6 3`. | Supply an invariant that fails on complex `uu*` and allows ties. | arithmetic `N2`; bridge `N0` | `HOLD_NO_PR` |
| al-Kāshī iteration ↔ Mādhava `R_k` ↔ Payne–Hanek / Markov | Three different input types: algebraic triple-angle seed, alternating-series tail, argument reduction / derivative bound. | A shared enclosure with a winner. | each piece `N2` or RAG `N0`; comparison `N0` | `HOLD_NO_PR` |
| Ibn al-Haytham sum ↔ *Yuktibhāṣā* `∼ n^{p+1}/(p+1)` | The asymptotic is the leading term of the exact recurrence. | An integer coercivity bracket for `navier-stokes#31`. | identity `N2`; engine `N0` | `HOLD_NO_PR` |
| Ibn Munʿim injections ↔ `#43` root coarsening ↔ Pāṇini *kāraka* | `#43` separates role from expression. C1P is already stored. The *kāraka* graph is the LPI-496 object still missing its probe. | `P(28,10)` as a semantic measurement. | count `N2`; benchmark `N0` | integers `HOLD_NO_PR`; measurement `RE_ENTER_PORTAL_LPI494` |
| al-Fārisī `D'=0, D''≠0` ↔ Arnold `A_2` | Same fold jet, one refractive index, recomputed. Order gap already in S90 thm 15. | The mockingbird quintic jet that LPI-495 escalates. | jet `N2`; new theorem `N0` | `HOLD_NO_PR` |

---

## 4. Refused Law-5 bridges

- al-Ṭūsī “invented calculus,” or his shift closes `GtzWeighted 6 3`, or `Δ=108` by itself certifies the Lee–Yang image has no real root.
- al-Kāshī’s contraction is the CERT8 superattracting `A_2` jet, or it beats Mādhava or Payne–Hanek on a benchmark nobody ran.
- Ibn al-Haytham’s recurrence is *Yuktibhāṣā*, Zhu Shijie, and a Navier–Stokes coercivity proof at once.
- Prosthaphaeresis loses the scalar error contest to INT8 (the sample says the opposite) **and** the claim that it therefore belongs on `kernels#128` (the rewrite ties a table multiply and does not enter GEMM).
- Ibn Munʿim’s `47,621,141,568,000` answers `bayt-al-hikma#43`. The `1023` silk count answers it either. *Kāraka* is attention.
- al-Fārisī’s droplet is symplectic topology, or it is the mockingbird certificate.
- The Ṭūsī couple is a new norm-preserving RoPE / spinor operator. Theorem 3 already says the spherical lift carries a positive transverse defect.
- The Khayyām–Saccheri quadrilateral is a hyperbolic embedding layer.
- `σ(mn)=σ(m)σ(n)` for coprime arguments is an unlock.

---

## 5. Unlock horizon (`U-1` … `U-5`)

1. **`U-1` — `bayt-al-hikma#43` role-versus-root bit split. `RE_ENTER_PORTAL_LPI494`. `N1` question, `N0` result so far.**
   On one controlled semantic world from the issue (entities, roles, scope, negation), count bits that change when the *wazn* changes and the three radicals stay fixed (Form I versus Form IV causative is the example the brief named), and bits that change when the radicals change and the pattern stays fixed. Compare that split with a six-*kāraka* versus *vibhakti* labeling **after** LPI-496 posts its probe. Deliver the fixture to issue `#43` and the inference half to `weft-loom#104`.
   **Falsifier:** in that world the causative role is recovered from the radicals alone, or a matched reasoning run shows no quality change when the pattern channel is dropped. Either result kills the re-entry. `P(28,10)` does not bear on the falsifier.

2. **`U-2` — real-root signature as a GTZ ingredient. `HOLD_NO_PR`.**
   The Hankel calculation (`N2`) shows what a real signature looks like on a cubic. LPI-495 U-2 already states the only acceptable re-entry: one invariant, false for complex `uu*`, and tolerant of ties. This ring does not add that invariant. Sending the cubic inequality to a prover duplicates a refused escalation.
   **Falsifier:** an invariant that stays true for `uu*` over `ℂ`, or that needs `λ_min ≥ 1+ε`.

3. **`U-3` — one shared trig enclosure. `HOLD_NO_PR`.**
   Re-enter only with a table whose rows are the same function, the same input, the enclosure width, and the multiplication count, for the al-Kāshī iteration, one Mādhava bracket, and one Markov/Taylor ball. The `1°` Taylor error `3.47e-18` in four terms is the current obstacle to claiming the contraction wins there.
   **Falsifier:** on that common row the contraction’s certified width is wider per multiplication than the Taylor ball.

4. **`U-4` — exact integer brackets for one named integral. `HOLD_NO_PR`.**
   The Haytham identity is checked. A Buckmaster or `navier-stokes#31` integral with an integer upper and lower sum from this recurrence would be a new object. The asymptotic `n^{p+1}/(p+1)` is not that object.
   **Falsifier:** the integer bracket is wider than the enclosure already implied by the existing Stage-13 energy estimate on the same integral.

5. **`U-5` — refused classical identities, kept as references. `HOLD_NO_PR`.**
   Prosthaphaeresis (table identity, `N2`), planar Ṭūsī couple (S90 thm 1), Khayyām cusp (S90 thm 10), al-Fārisī order gap (S90 thm 15 plus the `n=4/3` jet), Thābit/`σ`. They stay in the corpus. They do not open a prover sprint.
   **Falsifier:** a kernel, an embedding loss, or a certificate file whose measured error or width moves when one of these identities is removed. No such file was produced.

---

## 6. Verdict table

| Target | Grade | Verdict |
|---|---|---|
| Sharaf al-Dīn shift + Hankel minors `(3,6,+4)` / `(3,-6,-4)` | `N2` | **`HOLD_NO_PR`**. Degree-3 `Δ` signs `+4` / `-4` already separate the two cubics. |
| Lee–Yang `Δ=108` as a real-root certificate | `N2` counterexample (middle-sign flip) | **`REFUSED`** |
| `GtzWeighted 6 3` via this cubic | `N0` | **`HOLD_NO_PR`**. Stays `RE_ENTER_PORTAL_C` inside LPI-495. |
| al-Kāshī `sin 1°` contraction | `N2`, and S90 thm 5–6 `N1` | **`HOLD_NO_PR`** |
| al-Kāshī ↔ CERT8 `A_2` jet | `N0` | **`REFUSED`**. Contraction factor `1.218e-03 ≠ 0`. |
| Mādhava `R_3` at `n=50` | `N2`, RAG `N0` | **`HOLD_NO_PR`**. Different series from `sin 1°`. |
| Payne–Hanek / Markov head-to-head | absent | **`HOLD_NO_PR`** |
| Ibn al-Haytham power-sum identity | `N2` | **`HOLD_NO_PR`** |
| *Yuktibhāṣā* asymptotic as the same operator | `N0` | **`REFUSED`** as an identification. Leading-term relation only. |
| Ibn Yūnus prosthaphaeresis on `kernels#128` | `N2` | **`REFUSED`**. `HOLD_NO_PR`. |
| Ibn Munʿim `P(28,10)` and `1023` | `N2` | **`HOLD_NO_PR`** |
| `#43` *wazn* / *jadhr* bit split | question `N1`; measurement absent | **`RE_ENTER_PORTAL_LPI494`** (`U-1`) |
| Pāṇini C1P as a new `#43` theorem | RAG `N0` | **`HOLD_NO_PR`** |
| al-Fārisī `D'=0`, `D''=2.5354627639` | `N2`, order gap S90 `N1` | **`HOLD_NO_PR`** |
| Naṣīr couple as RoPE / spinor | S90 thm 1 and thm 3 `N1` | **`REFUSED`**. `HOLD_NO_PR`. |
| Khayyām quadrilateral as hyperbolic ML | S90 thm 9–11 `N1` | **`REFUSED`**. `HOLD_NO_PR`. |
| al-Karajī / al-Samawʾal on `2612.31314` | untested | **`HOLD_NO_PR`** |
| Multiplicative `σ` / Thābit | `N0` | **`HOLD_NO_PR`** |

**Depth-2 line.** Classical *Riyāḍiyyāt*, as checked here, does not unlock `bayt-al-hikma#43`, `weft-loom#104`, `kernels#128`, `navier-stokes#31`, or `LPI-493` U-1/U-2. The one open measurement is the role-versus-root split on issue `#43`. The sibling skeptic map in LPI-495 already owns the real-signature re-entry for `GtzWeighted 6 3` and the only `A_2` escalate (the mockingbird scalar jet). This ring does not open a second one.

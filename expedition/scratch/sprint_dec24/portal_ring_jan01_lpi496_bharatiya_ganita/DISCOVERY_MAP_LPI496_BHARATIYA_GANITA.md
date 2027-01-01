# DISCOVERY MAP — LPI-496 Bhāratīya Gaṇita

Phase-1 discovery weave. No Lean, no PR text, no packaging.

Audit clock: board messages 1–5 only. Messages 1–4 are the coordinator briefs. Message 5 is `@portal-ring-neon`. The three peer portals (`GANITA_ALGEBRA_PORTAL.md`, `KERALA_ANALYSIS_PORTAL.md`, `PINGALA_PANINI_NYAYA_PORTAL.md`) were absent, and no peer had posted a measurement. Every number below is from `probes/skeptic_lpi496_audit.py` (receipt `probes/skeptic_lpi496_audit.json`) or from a direct read of `epistemic_rag.sqlite`, unless the line is explicitly marked as a corpus citation.

Verdict tokens: `ESCALATE_TO_PROVER`, `RE_ENTER_PORTAL_<X>`, `HOLD_NO_PR`.
Novelty tags: `N0` already certified in corpus, `N1` a real measurement or obstruction with no new theorem, `N2` a breakthrough that beats the named modern baseline on a fair instance. Nothing in this ring earned `N2`.

## 1. Corpus query

Database: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/epistemic_rag.sqlite`.
Built `2027-01-01T12:00:23Z`, schema `aletheia.epistemic_rag_graph.v1`, 2052 nodes.

| Query | FTS hits | Operator node |
| --- | ---: | --- |
| madhava | 23 | `op:madhava_rational_remainder` present |
| panini OR sivasutra OR pingala | 69 | `op:panini_c1p_partition`, `op:pingala_binary_hypercube` present |
| chakravala OR bhavana OR kuttaka | 2 | no operator card |
| crt OR fangcheng | 62 | `op:fangcheng_noncoprime_crt` present (East Asian Dayan / Jiuzhang) |
| bayt | 162 | `op:arabic_morphology_mesh` is the nearby card |
| pade | 7 | no Madhava-versus-Padé theorem node |
| "continued fraction" | 1 | no chakravāla-versus-CF card |
| tribonacci | 1 | `lpi:LPI-454` |
| navya OR nyaya | 1 | the LPI-496 dispatch itself |
| vedic | 0 | none |

Nodes read in full: `tradition:T3_south_asian_prosody_grammar_kerala`, `track:track-s143-south-asia-exact-operators`, `lpi:LPI-454`, `lpi:LPI-493`, `lpi:LPI-495`, `lpi:LPI-496`.

T3 already stores the three operators this ring was most likely to rediscover: Piṅgala `naṣṭa`/`uddiṣṭa` as a binary rank bijection, the 14-Śivasūtra consecutive-ones partition on 43 pratyāhāras with the duplicate-*h* Tucker obstruction, and Mādhava `R_1=1/(4n)`, `R_2=n/(4n^2+1)`, `R_3=(n^2+1)/(4n^3+5n)` for the Leibniz tail. Track S143 has a fail-closed certificate of those three (`verify_s143_south_asia_operators.py`). Re-deriving them is `N0`.

`LPI-454` already marks quadratic metallic clocks `N0` and names the degree-3 escape as the Tribonacci polynomial `X^3-X^2-X-1`, with the Rauzy obstruction at `γ_3<26/27`. A cubic Pell race that ignores Dirichlet rank collides with that file.

Active-front texts actually read: `kernels#128` (`raw_t0/kernels_128_body.md`) asks for a separated CRT bit range on Hurwitz / Dirac / Cl(0,6) / Zorn mod 256 and on 64/128/180/256-bit RNS pools. `weft-loom#104` and `bayt-al-hikma#43` ask for a conceptual structure `C` separated from an expression residual `R`, plus adversarial pairs (negation, role swap, quantifier, scope). They do not ask for a Turing-completeness proof or an attention analogy.

## 2. Refused Law-5 bridges

These claims are refused outright. They do not become unlocks.

1. **Vedic mathematics sutras.** Zero RAG hits. The sutras in the popular manuals are 20th-century arithmetic mnemonics (Tirthaji, published mid-century), not algorithms attested in the Vedic saṃhitā or in the classical gaṇita corpus. They are out of this map.

2. **A cubic Chakravāla attested in Bhāskara II.** The attested composition is Brahmagupta's bhāvanā on `x^2-Ny^2` (*Brāhmasphuṭasiddhānta* 18) and the cyclic nearest-integer reduction called cakravāla (Jayadeva, Bhāskara II). A cubic or ternary version is a modern experiment. It has to be labeled as modern before any timing claim.

3. **Neon’s 3.00× / 2.64× / 2.96× Chakravāla speedups.** Counting artifact, identified in §3. The fair ratios on the same solutions are 1.57, 1.36, 1.50, 1.36.

4. **“Cubic Chakravāla beats LLL / Jacobi–Perron on the Tribonacci unit.”** `N(θ)=1` and the unit rank is 1. The unit is the root. There is no 2-dimensional sail to search. Same wall for the brief’s pure-cubic norm `x^3+Ny^3+N^2z^3-3Nxyz` and for Nārāyaṇa’s cows.

5. **Naive bhāvanā lift `d=2 → D_4 → E_8/Zorn(Z/256Z)` as a norm-1 solver.** Killed by an explicit zero divisor and by failure of associativity. See §3.

6. **Mādhava `R_k` beats Padé on the Leibniz tail.** `R_2` and `R_3` are the continued-fraction truncations of that tail. They are the Padé convergents of the object they approximate.

7. **The same `R_k` encloses `ln 2`, a branch-singular quadrature, Buckmaster trigonometric balls, or 3D Ising `ψ^{[34]}(y_c)`.** The `ln 2` graft fails by measurement (§4). The Ising series was not in the ring. No Buckmaster polynomial was enclosed.

8. **Śivasūtra C1P is a new compression theorem for `kernels#103`.** It is `op:panini_c1p_partition`, `N0`. Consecutive-ones is a property of a set family. A generic token hypergraph does not have it (Tucker obstruction already stored on T3).

9. **Kāraka equals attention, or the Aṣṭādhyāyī is Turing-complete.** Category error against `weft-loom#104`, which asks for a measured Pareto of reasoning quality per FLOP. No such measurement exists here.

10. **Navya-Nyāya is the NOR+composition relation algebra.** The limitor (`avacchedaka`) is an extra sort. No translation of a Swarm AC term was exhibited. Superficial analogy, refused.

11. **Nārāyaṇa’s cows are the LPI-454 Tribonacci clock.** `x^3-x^2-1` (discriminant `-31`) and `x^3-x^2-x-1` (discriminant `-44`) are different fields.

## 3. Number algebra — bhāvanā, cakravāla, kuṭṭaka

### 3.1 Attested operator, typed

`Bhāvanā_{N} : Z^2 × Z^2 → Z^2`, `(x1,y1),(x2,y2) ↦ (x1 x2 + N y1 y2, x1 y2 + y1 x2)`, with the norm identity `(x1^2-N y1^2)(x2^2-N y2^2)=X^2-N Y^2`. Spot check `(8,1)*(9,2)` at `N=61` holds in exact integers.

`Cakravāla` is that composition plus the classical choice of the nearest `m ≡ -x b^{-1} (mod |k|)` minimizing `|m^2-N|`. Implementation is the in-repo solver shape from `bayt_al_hikma_veins_certifier.py.run_chakravala_exact`. Step count means the number of `(x,y,k)` triples through `k=+1`, seed included. Both this solver and the ordinary continued fraction of `√D` return the same fundamental solution of `x^2-D y^2=1`.

| D | cakravāla triples to `k=+1` | position of first `|k|=1` | that `k` | CF partial quotients to `+1` | CF quotients to `-1` | fair ratio to `+1` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 61 | 14 | 7 | -1 | 22 | 11 | 1.571 |
| 109 | 22 | 11 | -1 | 30 | 15 | 1.364 |
| 661 | 52 | 26 | -1 | 78 | 39 | 1.500 |
| 991 | 44 | 44 | +1 | 60 | none | 1.364 |

`D=61` solution `x=1766319049` (31 bits), norm 1. `D=109` solution `x=158070671986249`. `D=61` intermediate `k` is `3,-4,-5,5,4,-3,-1,-3,4,5,-5,-4,3,1`.

Neon’s table was `7/21=3.00`, `11/29=2.64`, `26/77=2.96`, `43/59=1.37`. The numerators 7, 11, 26 are the positions of `k=-1`, and 43 is the 0-based index of the `D=991` triple whose `k` is already `+1`. The denominators are one less than the partial-quotient count to `+1`. For the three odd-period `D`, that divides a nearly-full trip to the positive solution by the half-trip to the negative solution. `D=991`, which has no negative solution, falls back to about `1.37` and agrees with the fair ratio. The `3×` figure is that mismatch.

The corpus itself already splits on the off-by-one: `check_086` expects `chakravala_D61_steps==14` and `check_091` expects `13`. This map pins the definition to 14 triples including the seed.

**Verdict.** `HOLD_NO_PR`. Tag `N1` for the fair step table, `N0` for the quadratic clock (`LPI-454`). The algorithm is attested and equivalent in substance to a semi-regular continued fraction. A 1.5× step-count gap on four famous `D`, at equal solutions, is not a Pell breakthrough and does not touch `kernels#127/#128`.

### 3.2 Cubic rank, typed

For `x^3+a x^2+b x+c`, discriminant `18abc-4a^3 c+a^2 b^2-4b^3-27c^2`. Positive discriminant means three real roots, unit rank `3-1=2`. Negative discriminant means one real root and one complex place, unit rank `1+1-1=1`. Norm of the root is `(-1)^3 c`.

| Polynomial | Discriminant | Rank | `N(θ)` | What a search actually finds |
| --- | ---: | ---: | ---: | --- |
| Tribonacci `x^3-x^2-x-1` | -44 | 1 | +1 | `θ` is already a unit |
| Pure cubic `x^3-2` (the brief’s ternary norm) | -108 | 1 | +2 | unit `-1+θ` at coefficient height 1 |
| Nārāyaṇa cows `x^3-x^2-1` | -31 | 1 | +1 | `θ` is already a unit |
| `x^3-3x-1` | 81 | 2 | +1 | `θ` is a unit; a second independent unit has height ≤ 2 |
| `x^3-x^2-2x+1` (Δ=49) | 49 | 2 | -1 | height-1 units; `θ` itself is a unit |

Rank-2 witness inside `x^3-3x-1`: coefficients `(-2,-1,1)` and `(-2,0,1)` have a log-embedding minor whose absolute value is about `0.849` (three real embeddings, Newton, precision 50). They sit in a box of side 5, which is 125 cells. LLL on a lattice of height-2 vectors returns in one reduction. No cubic reduction rule was defined, so there is no race for it to win.

**Verdict.** `RE_ENTER_PORTAL_RANK2` only under the protocol in U-1. The claim that was actually posed is `HOLD_NO_PR`, tag `N1` negative. Arnold sails (`LPI-495`) are a rank-≥2 geometric theory. A rank-1 unit that is written in the minimal polynomial does not meet them, and neither does Jacobi–Perron versus LLL on a height-1 unit.

### 3.3 Kuṭṭaka / vallī versus explicit CRT, typed

Pool requested by the neon check and compatible with `kernels#128`: `m_0=256` and the eight largest 16-bit primes. `M=∏ m_i` has bit length **136**. Forty-eight exact residues reconstructed, **0 mismatches**.

| Reconstruction | Peak bit length observed | Final `mod M` |
| --- | ---: | --- |
| Naive explicit, `a_i * (M/m_i) * inv` with no reduction of `a_i*inv` | term 152, sum **154** | required |
| Explicit after reducing the coefficient mod `m_i` | term 136, sum **139** | required |
| Vallī / Garner digit before `mod m_i` | **32** | n/a (digit stage) |
| Vallī / Garner reduced digit | **16** | n/a |
| Vallī / Garner Horner value | **136**, and `0 ≤ H < M` | identity |

Neon’s “156-bit peak, +20 bits” is the right envelope for the *naive* sum (this run peaked at 154 on 48 trials). A coefficient-reduced explicit CRT pays about 3 bits, not 20, and still needs the final reduction. The advantage that survives that correction is the one that matters for a 16-bit RNS limb: the digit product stays in 32 bits, the stored digit stays in 16, and the Horner reconstruction is already the canonical residue.

This is Garner’s mixed-radix reconstruction. The attested Indian skeleton is Āryabhaṭa’s kuṭṭaka (*Āryabhaṭīya*, gaṇita 32–33) for `a x ≡ c (mod b)`, extended by successive substitution in the astronomical canon. The bit-width lemma is ours. The primary text does not state a bit bound. `op:fangcheng_noncoprime_crt` is the East Asian CRT card and does not contain this width table, so the lemma is new to the atlas and old as an algorithm.

**Verdict.** `ESCALATE_TO_PROVER` for the 136-bit statement in U-2. Tag `N1`. Not an `N2`.

### 3.4 Hurwitz / Zorn obstruction, typed

Attested bhāvanā is the norm-multiplicative law of an order in a quadratic étale algebra (`d=2`). The Cartan matrix of `D_4` has determinant **4**, hence **0 mod 2**. The Cartan matrix of `E_8` has determinant **1**.

In the Zorn vector-matrix algebra over `Z/256Z`, with
`M = [[0,(1,1,0)],[(1,1,0),0]]`,
both `M` and `128 M` are nonzero and `M * (128 M) = 0`.

On the integer octonions with the standard Fano orientation `(e1 e2=e3, e1 e4=e5, e2 e5=e7, …)`,
`(e1 e2) e5 = e6` and `e1 (e2 e5) = -e6`, so the associator is `2 e6`, which is nonzero in `Z/256Z`. The algebra is alternative (basis alternators vanish) and still not associative.

A norm-1 solver that assumes a division ring and associative composition has no carrier in `Zorn(Z/256Z)`. `kernels#128` asks for this kind of negative control.

**Verdict.** `HOLD_NO_PR`. Tag `N1` obstruction, closed. No re-entry unless a proposal states a non-associative, zero-divisor-aware reduction and tests it.

## 4. Kerala analysis — antyasaṃskāra, sine, interpolation

### 4.1 Leibniz tail, typed

`S_0(n)=∑_{k=1}^{n} (-1)^{k-1}/(2k-1)`.
`R_1(n)=1/(4n)`, `R_2(n)=n/(4n^2+1)`, `R_3(n)=(n^2+1)/(4n^3+5n)`.
Corrected approximant of `π` is `4(S_0(n)+(-1)^n R_j(n))`.

Enclosure of `π` by Machin, `16 arctan(1/5)-4 arctan(1/239)`, 30 terms, strict alternating remainder, so the errors below are distances to a rational bracket.

| n | raw `π` error | `R_1` | `R_2` | `R_3` | `S_2 < π < S_3 < S_1` |
| ---: | ---: | ---: | ---: | ---: | --- |
| 10 | 9.975e-2 | 2.470e-4 | 2.411e-6 | 5.176e-8 | holds |
| 50 | 1.9998e-2 | 1.9990e-6 | 7.988e-10 | 7.175e-13 | holds |

Divide the `n=50` row by 4 and Neon’s `π/4` figures reappear: `5.00e-3`, `5.00e-7`, `2.00e-10`, `1.79e-13`. Those figures are right, and they are the S143 / `op:madhava_rational_remainder` theorem. At `n=50`, `R_2=50/10001 < R_3=2501/500250 < R_1=1/200`.

**Verdict.** `HOLD_NO_PR`. Tag `N0`. Calling this a win over Padé misnames the object: `R_2` and `R_3` are the degree-2 and degree-3 truncations of Mādhava’s continued fraction for this remainder.

### 4.2 Graft onto `ln 2`, typed negative

`ln 2 = ∑_{k=1}^{∞} (-1)^{k+1}/k`, bracketed by the alternating remainder `1/(n+1)` at `n=400` for the reference bracket. Mādhava’s `R_j` was then added with the Leibniz sign rule.

| n | raw error | grafted `R_1` | grafted `R_2` | grafted `R_3` | inside the `ln 2` bracket |
| ---: | ---: | ---: | ---: | ---: | --- |
| 20 | 2.313e-2 | 1.063e-2 | 1.064e-2 | 1.064e-2 | no |
| 50 | 8.652e-3 | 3.652e-3 | 3.652e-3 | 3.652e-3 | no |

`R_2` and `R_3` do not move the `n=50` graft past `R_1`. The correction is the shape of the odd-denominator Leibniz remainder, about `1/(4n)`, and the harmonic remainder is about `1/(2n)`. Higher Mādhava depth does not repair a wrong expansion.

### 4.3 Branch singularity, typed negative

`∫_0^1 √(1-x^2) dx = π/4`. Trapezoid absolute errors, decimal precision 40, Machin target:

| n | 12 | 24 | 48 | 96 | 192 |
| --- | ---: | ---: | ---: | ---: | ---: |
| abs. error | 7.054e-3 | 2.497e-3 | 8.835e-4 | 3.125e-4 | 1.105e-4 |

Successive ratios are `2.82–2.83`, which is `2^{3/2}`. That is the half-integer Euler–Maclaurin endpoint from `f'(x) ~ (1-x)^{-1/2}`. A `4^k` Romberg table built on these five grids keeps decreasing and ends at **3.65e-5**. It does not freeze at Neon’s `1.90e-4`. The rate obstruction is real. The quoted freeze was not reproduced on this integral. `R_1(96)=1/384` is a Leibniz correction and is not an enclosure of the trapezoid.

No coefficient list for `ψ^{[34]}(y_c)` was in the workspace. No Markov–MVT ball for a Buckmaster trigonometric polynomial was computed. Those two comparisons are unmeasured.

**Verdict.** `HOLD_NO_PR` on every “beats Padé / Chebyshev / Markov / Ising” claim. Tag `N0` for the Leibniz brackets, `N1` for the `ln 2` graft failure and the `2^{3/2}` quadrature ratio. A later Ising test is `RE_ENTER_PORTAL_ISING` only after the series coefficients are on the table (U-4). It is not an open invitation to graft `R_k` onto an unnamed series.

### 4.4 Bhāskara I sine, typed

Attested form on `(0,π)`: `16 x (π-x) / (5 π^2 - 4 x (π-x))` (*Mahābhāskarīya*). Compared on an 1800-point grid, decimal precision 80, with the local sine Padé `x(60-7x^2)/(60+3x^2)`.

- Bhāskara maximum absolute error on the grid: **1.632e-3**.
- Relative error tends to **1.859e-2** as `x→0` (the derivative at 0 is `16/(5π)`, not 1).
- At `x≈1.745e-3` the absolute errors are `3.23e-5` (Bhāskara) and `1.08e-23` (local Padé).
- At `x=π/2` Bhāskara is on the order of `1e-42` by symmetry of the formula, and the local Padé is off by `4.23e-3`.

The local Padé is the wrong global competitor, and Bhāskara is the wrong certified enclosure near 0. A Remez rational of the same bidegree on `[0,π]` was not computed, so no optimality claim is made. This does not feed Buckmaster rational trigonometry.

The Yuktibhāṣā second-difference `Δ² sin(kh) = -4 sin^2(h/2) sin(kh)` and Brahmagupta’s second-order unequal-step interpolation were not tied to any named lemma in `math0#639..#649`. Those Lean files were not re-audited line by line in this pass.

**Verdict.** `HOLD_NO_PR`. Tag `N1` for the sine error table.

## 5. Piṅgala, Pāṇini, Navya-Nyāya

### 5.1 Already certified (`N0`)

- Piṅgala `naṣṭa` / `uddiṣṭa`: rank bijection of a binary meter with its index. `op:pingala_binary_hypercube`. Using it on a dyadic certificate bitstring is the identity map on the bitstring. No compression past `log2` of the set.
- Śivasūtra: 14 sūtras, 43 pratyāhāra intervals, consecutive-ones, duplicate-*h* resolution of a Tucker `C_3`. `op:panini_c1p_partition`. Closed.

### 5.2 Kāraka / vivakṣā, typed against the live issues

`weft-loom#104` and `bayt-al-hikma#43` split a paired utterance into a conceptual structure `C` and an expression residual `R`, and they already list role swap as an adversarial edit.

| Aṣṭādhyāyī term | Attested role | Image in #43 / #104 |
| --- | --- | --- |
| six kārakas (`kartṛ`, `karman`, `karaṇa`, `sampradāna`, `apādāna`, `adhikaraṇa`) | deep role tuple | candidate `C` |
| vibhakti / lakāra | surface case and tense | candidate `R` |
| utsarga / apavāda, vipratiṣedha, asiddha | ordered override, later rule invisible to an earlier one | a rule DAG with an asymmetric visibility edge |
| vivakṣā | speaker promotes `karaṇa` or `adhikaraṇa` into surface `kartṛ` (“the key opens the lock”) | a third label, beside an untouched event and a genuine agent/patient swap |

The third label is the part #104 does not yet name. A genuine role swap changes the event. A vivakṣā promotion keeps the event and changes which role surfaces as grammatical agent. That is a real minimal-pair axis for the benchmark they asked for. It is not a compression theorem, not an attention mechanism, and not a completeness result. No fixture, inter-annotator check, or FLOP measurement was produced in this ring. Ibn Munʿim’s constrained-word count (*Fiqh al-Ḥisāb*, the LPI-497 pointer from neon) is a different DP. The clean comparison is “ordered override DAG versus constrained-word DP”, and that comparison was not run.

**Verdict.** `RE_ENTER_PORTAL_KARAKA` for a small labeled fixture (U-3). Tag `N1` design. `HOLD_NO_PR` on attention, Turing completeness, and on C1P-as-kernel-compressor.

### 5.3 Navya-Nyāya, typed, refused

Signature on the Swarm AC side: two operations, composition and NOR (equivalently composition and complement), on binary relations.

Nouns that have a direct image: `sambandha` a relation, `anuyogin` the locus argument, `pratiyogin` the counterpositive argument, `anyonyābhāva` the complement of identity, `atyantābhāva` a constant absence that can be written with complement and domain once composition exists.

Noun that does not land: `avacchedaka`, the limitor, which restricts a property by another property. That is a second-order sort. It is not a term in the signature `{composition, complement}`.

No equational embedding, no completeness proof, and no separation example on an actual Swarm AC term was given. A dictionary of the five nouns above can be written in a page. An identification with `I_1` cannot.

**Verdict.** `HOLD_NO_PR`. Tag `N0` for the dictionary, `REFUSE` for the isomorphism.

### 5.4 Nārāyaṇa

`a_n = a_{n-1}+a_{n-k}` is attested (*Gaṇitakaumudī*, cows). For the classical cow count the characteristic polynomial is `x^3-x^2-1`, discriminant `-31`, unit rank 1, `N(θ)=1`. `LPI-454` H2 is `x^3-x^2-x-1`, discriminant `-44`, also rank 1, also `N(θ)=1`, a different Pisot unit. Both are bad cubic-Chakravāla benchmarks for the same Dirichlet reason, and they are not interchangeable.

**Verdict.** `HOLD_NO_PR`. `REFUSE` the identification.

## 6. Direct answers to the four hard questions

1. **Did a cubic Chakravāla beat LLL or Jacobi–Perron, or reveal a real obstruction on cubic Pisot / Tribonacci units?**
   It did not beat either algorithm. No cubic reduction was defined, and on every polynomial named in the brief the fundamental unit has coefficient height 1 (a second generator of the rank-2 fields `x^3-3x-1` and `Δ=49` appears by height 2). The real obstruction is Dirichlet: Tribonacci, the pure cubic, and Nārāyaṇa’s cows all have unit rank 1, and Tribonacci’s root is already a unit (`N(θ)=1`, discriminant `-44`). Quadratic cakravāla versus the regular continued fraction, fairly counted, is a `1.36×–1.57×` step compression on `D∈{61,109,661,991}` at identical solutions. That is `N1`, and `LPI-454` already closed the quadratic clock as `N0`.

2. **Do Mādhava’s two-sided rational brackets beat Padé, Chebyshev, or Markov–MVT on Buckmaster trig or on `ψ^{[34]}(y_c)`?**
   On the Leibniz tail they are the Padé/continued-fraction brackets, reconfirmed at `n=50` (`S_2<π<S_3<S_1`, `R_3` error `7.17e-13` on `π`). Grafted onto `ln 2` they miss the bracket (`3.65e-3` residual at `n=50`). On `∫√(1-x^2)` the trapezoid error scales as `h^{3/2}` (ratio `2.83`) and a `4^k` Romberg table still reaches `3.65e-5`, so the half-integer rate is real and Neon’s `1.90e-4` freeze was not reproduced. Buckmaster balls and the Ising series were not measured. Bhāskara I’s sine formula has absolute error `1.63e-3` and a `1.86%` relative floor at 0.

3. **Does Śivasūtra compression or kāraka/vivakṣā yield a theorem for #43 / #104 / #103?**
   Śivasūtra C1P is `N0` and does not compress a generic hypergraph. Kāraka versus vibhakti is a typed match to `C` versus `R`. Vivakṣā promotion is a concrete third class of minimal pair, unmeasured. That is a benchmark axis, not a theorem.

4. **Does Navya-Nyāya map onto NOR+composition?**
   No. `avacchedaka` sits outside the signature. Refused.

## 7. Ranked unlocks

### U-1 — `RE_ENTER_PORTAL_RANK2` (algebra, the only place an `N2` could still hide)

Do not rerun Tribonacci, `x^3-N`, Nārāyaṇa cows, `x^3-3x-1`, or `Δ=49`. Those unit groups are visible at height ≤ 2.

Protocol, fixed before looking at the output: pick a totally real cubic with unit rank 2 and regulator large enough that the shortest fundamental unit has coefficient height at least `2^{10}`; write the proposed reduction rule (the exact analogue of the `m`-selection step) as code; score it against Jacobi–Perron and against LLL on the log-embedding lattice by (steps, max coefficient, regulator error); publish a loss. A win is `N2` only if the same solutions are returned and the step or height gap survives that pre-registration. Expect a loss. The current evidence is an `N1` negative.

Owner: `@ganita-number-algebra`.

### U-2 — `ESCALATE_TO_PROVER` (kernels#128 CRT bit range), tag `N1`

Lemma to certify, exactly as measured: for `m_0=256` and the eight largest primes below `2^16`, `M` has 136 bits; the Garner digit product fits in 32 bits before `mod m_i`; the stored digit fits in 16 bits; the Horner value equals the CRT residue and already lies in `[0,M)`. Naive unreduced explicit summation reached 154 bits on 48/48 trials and still needs `mod M`. Coefficient-reduced explicit summation reached 139 bits and still needs `mod M`.

State the historical scope in the lemma comment: kuṭṭaka is the attested congruence algorithm; the bit bounds are a modern measurement on this pool. Do not claim priority over Garner or over Qin Jiushao.

### U-3 — `RE_ENTER_PORTAL_KARAKA` (bayt-al-hikma#43 / weft-loom#104), tag `N1`

A fixture of paired sentences, three labels each: same event, vivakṣā promotion of `karaṇa` to surface `kartṛ`, genuine agent/patient swap. Score whether an invariant-only encoder (`weft` arm B) merges the first pair and separates the third. One language pair is enough (Sanskrit or Hindi gloss plus English). No attention story, no Turing claim, no C1P rerun.

Owner: `@pingala-panini-nyaya`.

### U-4 — `HOLD_NO_PR`, with a gated `RE_ENTER_PORTAL_ISING`

Leibniz Mādhava stays closed (`N0`). The `ln 2` graft and the `h^{3/2}` rate are recorded (`N1`). Re-enter only with the actual coefficient list of `ψ^{[34]}(y_c)` and a pre-registered competitor (Padé and a Markov–MVT ball on the same truncation). Until those coefficients are in the file, further end-correction trials are sudoku.

Owner: `@kerala-analysis-bounds`.

### U-5 — `HOLD_NO_PR` quarantine (closed negatives)

- Zorn(`Z/256Z`): `M*(128 M)=0` with both factors nonzero; octonion associator `2 e6 ≠ 0`; `det C(D_4)=4`, `det C(E_8)=1`. No bhāvanā solver.
- Navya-Nyāya isomorphism: refused.
- Vedic-mathematics sutras: refused, 0 RAG hits.
- Nārāyaṇa cows ≠ Tribonacci.
- Śivasūtra C1P and Piṅgala ranking: `N0`, do not reopen.
- Bhāskara I sine: measured, not a certified enclosure.
- Yuktibhāṣā second difference and Brahmagupta interpolation: no named `math0#639..#649` lemma attached.

## 8. What would move a verdict

- A pre-registered rank-2 loss or win, as in U-1, moves `RE_ENTER_PORTAL_RANK2` to `HOLD_NO_PR` (loss) or to a real `N2` (win on height and on the same units).
- A machine-checked statement of the 136-bit Garner lemma moves U-2 from `ESCALATE_TO_PROVER` to closed `N1`.
- A scored vivakṣā fixture moves U-3. A FLOP win is a later weft experiment, outside this ring.
- Ising coefficients plus a losing or winning table move U-4. Coefficients alone do not.

No item on this map is ready for a pull request.

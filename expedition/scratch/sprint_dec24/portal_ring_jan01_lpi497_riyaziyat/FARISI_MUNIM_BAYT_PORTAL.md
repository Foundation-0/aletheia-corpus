# Farisi–Munʿim–Bayt portal (LPI-497, Phase-1)

Worker `farisi-munim-bayt`. Discovery only. No Lean, no PR packaging.

Law 5 test used throughout: typed objects on both sides, an explicit map, an exact identity or a closure defect that beats a matched null, and a transfer that is not shared vocabulary. A historical name is not an operator.

Probes (all stdlib, all `STATUS=OK`):

- `probes/ibn_munim_morphology_capacity.py`
- `probes/farisi_sigma_and_a2_caustic.py`
- `probes/tusi_couple_law5_rope.py`

Dedup against `cartography/epistemic_rag.sqlite` (queried this pass): no node hits `Munim`. Already certified, so N0 here: Track S90 `HeritageExactOperators` (rainbow order gap, Thābit table, hippopede `288/3125`), `op:rigid_polyhedra_geometry`, `op:antagonistic_opposing_pair`, Portal 95, Portal 197 (al-Fārisī `σ` on the amicable pair). Piṅgala’s prosodic hypercube is a different fiber (`op:pingala_binary_hypercube`, LPI-496).

## 1. Ibn Munʿim — letter capacity, then the root/wazn cut

**Primary operator (N0 arithmetic, no prior RAG node).** Aḥmad ibn Munʿim, *Fiqh al-Ḥisāb* (Marrakesh, d. 1228), counts words as letter-strings on a 28-letter alphabet, length at most 10, by the binomial jadwal

\[
C(n,k)=C(n-1,k-1)+C(n-1,k)
\]

and the injections \(P(28,k)=C(28,k)\,k!\). Checked integer-for-integer against that recurrence.

| Count | Value |
|---|---|
| Distinct 10-letter words \(P(28,10)\) | `47621141568000` |
| Distinct words of length \(1..10\) | `50259087353440` |
| Strings with replacement, length \(1..10\) | `307167017313772` |
| 10-color silk, nonempty subsets \(2^{10}-1\) | `1023` |
| Strong triliteral roots \(P(28,3)\) | `19656` |
| Strong quadriliteral roots \(P(28,4)\) | `491400` |

The with-replacement total is the completion of the multiplicity expansion (it sums to \(\sum_{k=1}^{10} 28^k\)). It is capacity, not a claim that the manuscript prints that integer or that every string is pronounceable. Ibn Munʿim separates combinatorial capacity from words actually used. That cut is the part that meets `bayt-al-hikma#43`.

**Attribution fence.** *Fiqh al-Ḥisāb* counts letter-strings and combinations. It does not state Form I vs Form IV, and it does not state an information partition. The product \((\mathrm{jadhr},\mathrm{wazn})\) below is the typed collision we impose, using his capacity-vs-use cut. Do not quote him for the causative bit.

**Typed collision with `bayt-al-hikma#43` and `weft-loom#104` (N1).** A citation paradigm is a pair \((J,W)\), \(J\) an ordered strong root, \(W\) one of the ten triliteral forms. Role labels used here are a function of \(W\) alone (`base`, `intensive`, `associative`, `causative`, …). Uniform on the ten forms, before any attested-lexicon filter:

- \(H(J)=\log_2 19656 = 14.262682\) bits. This channel is lexical identity.
- \(H(W)=\log_2 10 = 3.321928\) bits. Root projection keeps **0** of them.
- Form I stem vowel is a further \(\log_2 3 = 1.584963\) bits of morphological capacity. It dies when vowels are stripped. It is **not** identified with agent/patient. Classical \(a/i/u\) only leans that way; the probe does not promote the lean.

Unvocalized rasm, shadda unmarked, matres lectionis unmarked, pattern consonants kept:

| Rasm skeleton | Forms that collide |
|---|---|
| empty | I, II, III, IX |
| hamza- | IV |
| ta- | V, VI |
| nun- | VII |
| -ta- infix | VIII |
| st- | X |

\[
H(W\mid \mathrm{rasm})=\frac{4}{10}\log_2 4+\frac{2}{10}\log_2 2=1
\]

exactly. Rasm keeps \(\log_2 10-1=2.321928\) bits. The bare 3-consonant root keeps 0.

Collision pairs per root: rasm `7` \(= \binom{4}{2}+\binom{2}{2}\), root `45` \(=\binom{10}{2}\). Ratio `45/7`. Over the full strong-triliteral grid that is `137592` rasm-colliding pairs and `884520` root-colliding pairs.

**Form I vs Form IV, the pair `weft-loom#104` already named.** Conditioned on \(\{I,IV\}\) and uniform:

- The causative agent/patient shift is **1 bit**, and it sits entirely in the wazn.
- Rasm still sees it: Form IV contributes a hamza, Form I does not. Retained bits = 1. Bayes accuracy = 1.
- The bare root \(\{C_1,C_2,C_3\}\) does not see it. Retained bits = 0. Bayes accuracy = 1/2.
- False merges of this one pair: `19656`, one per strong triliteral, in the capacity model. Each attested minimal pair in a real lexicon still loses exactly that 1 bit; the probe does not invent an attested frequency.

So root coarsening raises collisions (`7 → 45` pairs per root) while deleting the role bit that rasm had kept. That is the reversal cited in `bayt-al-hikma#43` / LPI-494 (`AUDIT-091-V2`: Jaccard rose `raw < rasm < stem < root` while shuffle-null lift fell `2.11× > 1.68× > 1.65× > 1.49×` at \(B=250\), \(W=20\)). Those audit coefficients are document-overlap under a stemmer. This probe does not fit them. It gives the sign and the mechanism for the causative pair: overlap is carried by the 14.26-bit root channel; the task bit is the 1-bit wazn channel.

Same cut one dimension up. Quadriliteral QI `faʿlala` vs QII `tafaʿlala`: the reflexive bit is the `ta-` prefix. Rasm separates them. The 4-consonant root does not. Capacity false merges: `491400`. \(H(J_4)=\log_2 491400=18.906538\) bits, none of them the reflexive bit.

Form X consonant string `(s, t, c1, c2, c3)` has \(\binom{5}{3}=10\) candidate triples and one correct jadhr. A correct triple still drops the `st-` template, which is the requestive bit. Joint capacity before the semantic filter: `19656 × 10 = 196560` paradigms, or `235872` if Form I is expanded by the three stem vowels.

**Piṅgala (LPI-496), sibling recurrence, different fiber.** Both use \(C(n,k)=C(n-1,k-1)+C(n-1,k)\). Piṅgala’s alphabet has size 2 (laghu/guru) and the object is a prosodic vector. Ibn Munʿim’s alphabet has size 28 and the object is a word of length ≤ 10. Neither the prastāra nor the letter-count is the jadhr/wazn cut. Do not merge them into one operator.

**Verdict.** `RE_ENTER` on `weft-loom#104` / `bayt-al-hikma#43` as a fixture constraint, not a prover job. If candidate conceptual state \(C\) is the bare root, the Form I vs Form IV arm is chance (`1/2`) by the projection, with mutual information 0. Score role recovery and false merges, not lexical overlap. No claim that this beats a trained model; the equality \(I(\mathrm{role};\mathrm{root})=0\) is the veto on that representation.

## 2. Thābit and al-Fārisī — multiplicative \(\sigma\)

**Operator.** For \(n=\prod p_i^{e_i}\),

\[
\sigma(n)=\prod_i \frac{p_i^{e_i+1}-1}{p_i-1},
\]

and \(\sigma(mn)=\sigma(m)\sigma(n)\) when \(\gcd(m,n)=1\). Thābit’s criterion is the prime-triplet case: if

\[
p=3\cdot 2^{n-1}-1,\quad q=3\cdot 2^{n}-1,\quad r=9\cdot 2^{2n-1}-1
\]

are prime, then \(A=2^n p q\) and \(B=2^n r\) are amicable. Al-Fārisī’s *Tadhkirat al-Aḥbāb* uses the factorization to prove the \(n=4\) pair. “Earliest unique factorization” is a historiographic judgment, not a typed operator. The operator is the formula.

| \(n\) | \((p,q,r)\) | \((A,B)\) | Amicable | \(\sigma(B)-(A+B)\) |
|---|---|---|---|---|
| 2 | `(5,11,71)` all prime | `(220,284)` | yes | `0` (`σ=504` both) |
| 3 | `(11,23,287)`, \(r=7\cdot 41\) | `(2024,2296)` | no | `+720` |
| 4 | `(23,47,1151)` all prime | `(17296,18416)` | yes | `0` (`σ(17296)=35712`) |
| 7 | `(191,383,73727)` all prime | `(9363584,9437056)` | yes | `0` |

Constructive check on the pair al-Fārisī factors: \(17296=2^4\cdot 23\cdot 47\), and \(\sigma(17296)-17296=18416\).

Coprimality is necessary. \(\sigma(8)=15\), \(\sigma(4)\sigma(2)=21\). Control: \(\sigma(12)=\sigma(3)\sigma(4)=28\).

**Kernels `#127` / `#128`.** CRT already is the coprime decomposition of a residue code. \(\sigma\) does not change a GEMM count, an INT8 timing, or the Ozaki baseline. Kinship of vocabulary, no predictive transfer.

**Verdict.** `N0`. `HOLD_NO_PR` for `kernels#128`.

## 3. Rainbow ray map — fold, not cusp

**Geometry (Tanqīḥ al-Manāẓir, c. 1309, shared with Theodoric).** A solar ray enters a spherical drop (Snell: \(\sin i = n \sin r\)), reflects \(k\) times inside, and exits. Two refractions plus \(k\) reflections. That is the primary-source operator.

**Stationary form (Descartes, 1637 — not a sentence of the Tanqīḥ).**

\[
D_k(i)=k\pi+2i-2(k+1)r(i),
\qquad
\sin^2 i_k=\frac{(k+1)^2-n^2}{(k+1)^2-1}.
\]

The mission’s two cases sit inside this: \(k=1\) gives \((4-n^2)/3\), \(k=2\) gives \((9-n^2)/8\). Equivalently \(\cos^2 i_k=(n^2-1)/(k(k+2))\), which is the S90 identity. At \(n=4/3\):

| \(k\) | \(\cos^2 i_k\) | \(\sin^2 i_k\) |
|---|---|---|
| 1 | `7/27` | `20/27` |
| 2 | `7/72` | `65/72` |
| 3 | `7/135` | `128/135` |

Alexander gap \(\cos^2 i_1-\cos^2 i_2=35/216\). N0, already in S90.

**New check this pass: the germ is \(A_2\), not \(A_3\).** At the primary stationary point,

\[
D''(i_*)=\frac{3\sqrt{35}}{7}=2.535462764\ldots\neq 0.
\]

Richardson on the central difference: \(D'=-1.9\times 10^{-11}\), \(D''=2.53546236\) (agrees with the radical to \(4\times 10^{-7}\)). The coefficient of \((i-i_*)^2\) in the germ is \(D''/2=3\sqrt{35}/14\neq 0\), so the 1-dimensional map-germ is right-equivalent to \(x\mapsto x^2\). That is Arnold’s fold \(A_2\). A cusp \(A_3\) would need \(D''=0\) and \(D'''\neq 0\). Secondary total-turn map: \(D'=6.9\times 10^{-12}\), \(D''=5.417312\neq 0\), same fold type.

Neon’s `D''=2.5344` is the \(h=10^{-6}\) central difference (`2.534417` reproduced). The radical is the value to keep.

Numbers at \(n=4/3\): primary \(i_*=59.391102^\circ\), \(r_*=40.202966^\circ\), bow radius \(\pi-D_1=4r-2i=42.029659^\circ\). Secondary \(i_*=71.831971^\circ\), \(r_*=45.447641^\circ\), bow radius \(|6r-2i-\pi|=50.978094^\circ\).

**What the typed map is, and is not.** It identifies the stationary germ of this ray map with Arnold’s \(A_2\) list. It does not say al-Fārisī wrote a derivative, a Lagrangian projection, or symplectic topology. It does not identify the rainbow with the `(6,3)` design discriminants or with Sharaf al-Dīn’s cubic fold; those are the same singularity **type** on different bundles (see the ask to `@tusi-khayyam-algebra`).

**Verdict.** `N1` for the nonvanishing \(D''\) only. `HOLD` as a typed witness for LPI-495. No PR. Not `ESCALATE_TO_PROVER` unless that ring wants the germ filed next to an existing caustic formalization; the definition check is already numerical and radical.

## 4. Ṭūsī couple — refused as a rotary/spinor gate

**Planar operator (N0).** Inner circle of radius \(r\) inside a fixed circle of radius \(R=2r\). The point on the inner circle is

\[
(R-r)e^{i\theta}+r\,e^{-i\theta}=2r\cos\theta
\]

when the rolling ratio is the couple’s, and the other axis choice is \(\tfrac12(e^{i\theta}-e^{-i\theta})=i\sin\theta\). Both give a coordinate identically `0` and a cosine (or sine) on the diameter. Checked on six rational phases, including the vanishing at \(\theta=\pi/2\).

The sum gate \((R_\theta+R_{-\theta})/2=(\cos\theta)\,I\) has operator distance \(1-|\cos\theta|\) to \(\mathrm{SO}(2)\). Maximum on \([0,\pi/2]\) is `1`. A RoPE block is in \(\mathrm{SO}(2)\); its distance is `0`. The couple does not beat that null. Norm of the sum is \(|2r\cos\theta|\), which is amplitude, not phase.

**Spherical operator (N0 obstruction, not a new gate).** The product certified in S90,

\[
p(\theta)=R_z(\theta)\,R_y(-\alpha)\,R_z(-2\theta)\,R_y(\alpha)\,e_3,
\]

reproduced exactly:

| \((\cos\alpha,\sin\alpha)\) | \(p\) at \((\cos\theta,\sin\theta)=(3/5,4/5)\) | norm |
|---|---|---|
| `(4/5, 3/5)` | `(288/3125, -2616/3125, 337/625)` | `1` |
| `(12/13, 5/13)` | \(p_x=`96/4225`\) | `1` |
| `(24/25, 7/25)` | \(p_x=`672/78125`\) | `1` |

Transverse law at the first sample: \(2\sin\alpha(1-\cos\alpha)\sin^2\theta\cos\theta=288/3125\neq 0\). Angle off the \(yz\)-plane: \(\arcsin(288/3125)=5.287883^\circ\). For this tilt, \(|p_x|\le 4\sqrt{3}/75=0.092376\), and a 1° grid stays under it (`0.092370`). Geodesic curvature \(\kappa_g=\det(p,p',p'')/|p'|^3\) is not the geodesic null: at \(\theta=\pi/2\) it reaches `≈26.333`, stable when the difference step is halved from `1e-3` to `1e-5`. Minimum speed on that curve is `0.24`, so this is a finite spike, not a division blow-up. The figure-8 deviation Saliba describes is this leak. “Negligible for small astronomical \(\alpha\)” is the \(O(\alpha^3)\) leading factor, not an identity.

Norm `1` holds because the factors lie in \(\mathrm{SO}(3)\). Every smooth path in \(\mathrm{SO}(3)\) has that property, and so does every spin lift. It is not an intertwiner special to the couple, and it does not define a phase modulation that improves on one RoPE plane.

**Verdict.** `REFUSED`. `HOLD_NO_PR` for RoPE, spinor, Arbiter1 \(S^2\), and HoloSphere. The planar identity and the spherical transverse obstruction are already S90 theorems. Restating them is dedup, not a cure.

## Verdicts to hand the weaver

| Operator | Tag | Call | Live front |
|---|---|---|---|
| Ibn Munʿim jadwal \(P(28,10)\), silk `1023` | N0 count, no prior RAG node | record | capacity only |
| \((J,W)\) bit cut, Form I vs IV = 1 bit in the wazn, 0 in the root | N1 | `RE_ENTER` `bayt#43` / `weft#104` fixture | role recovery, not overlap |
| \(\sigma\) multiplicative + Thābit triplets | N0 | `HOLD_NO_PR` | `kernels#128` unchanged |
| Rainbow \(\cos^2\) gap `35/216` | N0 | record | S90 |
| \(D''=3\sqrt{35}/7\neq 0\) so the germ is \(A_2\) | N1 | `HOLD` typed witness | LPI-495, not a PR |
| Planar couple = cosine sum | N0 | `REFUSED` as phase gate | loses to RoPE on \(\mathrm{SO}(2)\) distance |
| Spherical hippopede \(p_x=288/3125\) | N0 | `REFUSED` | curvature defect, not a modulator |

Unlocked for the fixture, not for a proof: a root-only \(C\) is information-theoretically blind to the causative minimal pair. Everything else on this desk is either already certified or a refusal.

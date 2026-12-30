# Prior art: rigorous ground-state energy lower bounds for 2D spin-1/2 Heisenberg antiferromagnets

Literature check made 2026-12-30 (arXiv, Zenodo, GitHub, web search). Energies are **per site**.
Convention: **S = σ/2**, J₁ = 1, H = Σ J S_i·S_j, so a singlet bond is −3/4. A paper that uses
σ_i·σ_j has energies four times larger; every number below is in the S·S convention.
"TL" means the thermodynamic limit.

Three kinds of number appear and must not be mixed up:

* **[E]** a lower bound with exact or rigorously error-controlled arithmetic (a proof, if the record is right);
* **[F]** a lower bound read off a floating-point SDP or diagonalisation (mathematically a bound,
  but not a verified certificate);
* **[V]/[≈]** a variational energy (an upper bound for the stated lattice) / an estimate or extrapolation (no bound).

Novelty tags: **N0** = a stronger or equal bound exists. **N1** = no rigorous number for this
object and parameter was found, so the certificate is new in that limited sense. **N2** = strictly
better than the sharpest bound found for the same object. Tags describe what this search found; it
cannot prove that nothing else exists.

What was read: for the arXiv papers, the text of the PDF, searched for the quoted numbers; for Zenodo
records and pull requests, **only the public description**. None of those third-party certificates was re-run.

## 1. Attributions that could not be confirmed

| Often-quoted statement | What was found |
|---|---|
| "Kull–Schuch–Bény 2024, PRL 132, 116501", as arXiv:2212.03014 | arXiv:2212.03014 is Kull, Schuch, **Dive, Navascués**, PRX 14, 021008 (2024). No paper matching the PRL reference was located. |
| A kagome value ≈ −0.4404 or −0.439 from that paper or from Wang et al. | Not found. Neither paper treats kagome. |
| A Barthel–Hübener kagome bound ≈ −0.446 | Not found. arXiv:1106.4966 (PRL 108, 200404) treats XXZ in 1D and on the square lattice, plus spinless fermions. Its 2D bounds appear only in a figure. |
| Baumgratz–Plenio 2012 as a 2D bound | arXiv:1106.5275 (New J. Phys. 14, 023027) restricts its numerics to 1D lattices. |
| Wang et al. 2024 as a TL bound | arXiv:2310.05844 (PRX 14, 031006) bounds **finite periodic** L×L lattices, L ≤ 10. |
| "Tarrataca" | No such reference found; probably Tarrach and Valentí, PRB 41, 9611 (1990), exact lower bounds for the square-lattice model by partition into sub-Hamiltonians. Only the abstract was available, and it quotes no number. |
| Hauru–Van Damme–Haegeman as a lower bound | arXiv:2007.03638 (SciPost Phys. 10, 040) is about optimising isometric tensor networks, a variational setting. It is not a lower-bound reference. |
| J₁–J₂ at 0.5: "DMRG −0.4976" in the TL | −0.497629(1) is the RBM+PP variational energy of Nomura and Imada (PRX 11, 031034) on the **10×10 torus**. TL estimates are −0.4968 and −0.4966(1). |

## 2. Square lattice J₁–J₂

### 2a. Thermodynamic limit, J₂ > 0
**No published or posted rigorous TL lower bound with a number was found for J₂ > 0.** Nearby items:

* Kull et al. (2212.03014) treat J₁–J₂ only on the **chain**; their 2D appendix covers the J₂ = 0
  Heisenberg and XX models, up to 13 spins without compression, with results shown in a figure [F].
* Zenodo 25586773 (Néel order for J₂/J₁ ≤ 1/20000) states no energy bound in its description.
* Zenodo 24872071 ("An exact lower bound for the periodic 8×8 frustrated Heisenberg model") was a
  finite-torus claim; the record has been removed by Zenodo.

Elementary baseline (proved in the report by splitting H into 2×2 plaquettes):
e₀ ≥ min(−1 + J₂/2, −3J₂/2), i.e. −0.875, −0.75, −0.825, −0.9, −1.5 at J₂ = 0.25, 0.5, 0.55, 0.6, 1.

### 2b. Thermodynamic limit, J₂ = 0

| Lower bound | Source | Kind |
|---|---|---|
| −0.6735290 | `lefttosolve2/open-math-agents` PR #411108 (2026-12-30, open) | arithmetic not checked here |
| −0.6735306 | same repository, PR #406080 (2026-12-29, open) | arithmetic not checked here |
| −0.673596411 | same repository, PR #344543 (2026-12-23, open) | [E] according to its description |
| −3/4 | Anderson, Phys. Rev. 83, 1260 (1951), 5-site star | [E] |

QMC [≈]: −0.669441857(7) (arXiv:2601.20189); earlier −0.669437(5).

### 2c. Finite periodic lattices, floating-point SDP

10×10 torus. SDP columns are [F]; both papers are by Wang and co-authors.

| J₂ | SDP 2024 (2310.05844) | SDP 2026 (2604.01555, Table 12) | variational or estimate, 10×10 |
|---|---|---|---|
| 0.2 | −0.603083 | −0.599399 | −0.59275 [V] |
| 0.4 | −0.537471 | −0.534018 | −0.52371 [V]; −0.5253 [≈] |
| 0.5 | −0.514628 | −0.510813 | −0.497629(1) [V, Nomura–Imada]; −0.4988 [≈] |
| 0.55 | −0.509309 | −0.504854 | −0.48277 [V]; −0.4880 [≈] |
| 0.6 | −0.511361 | −0.505984 | −0.47604 [V] |
| 0.8 | −0.599453 | −0.593420 | −0.57383 [V] |
| 1.0 | −0.724752 | −0.717637 | −0.69636 [V] |

The [≈] entries are DMRG energies **extrapolated** in the truncation error (arXiv:1311.5962, Table I);
that table's best non-extrapolated DMRG value at J₂ = 0.5, L = 10 is −0.495530.

For J₂ = 0 the 2026 paper gives −0.674768 (L=10) and −0.674580 (L=16). These are bounds for one torus
at a time and use the numerical output of an SDP solver; 2310.05844 names exact rational arithmetic as
a possible improvement. A cluster bound holds on every torus into which the cluster embeds, so it can be
compared with them directly. The converse fails: a bound for one torus is not a bound for the TL.

TL estimates [≈]: J₂=0.5: −0.4968 (1311.5962), −0.4966(1) (1806.07031); J₂=0.55: −0.4863, −0.4861(1)
(same papers).

## 3. Kagome

| Lower bound (TL) | Source | Kind |
|---|---|---|
| −0.446080 | PR #382474 (2026-12-27, open) | [E] error-controlled floating point, according to its description |
| −0.446095 | PR #359114 (2026-12-25, open) | arithmetic not checked here |
| −0.449032265 | PR #344906 (2026-12-23, open) | [E] exact integers, according to its description |
| −0.45188 | Zenodo 25721159 (2026-12-28), 19-site cluster | [E] interval + exact integer Cholesky |
| −0.452310 | Zenodo 25025685 (2026-12-09), 19-site cluster | [E] rational enclosure |
| −0.452432 | Zenodo 25262294 (2026-12-16), clusters up to 21 sites | certified according to its description |
| −0.454976 | Misguich and Bernu, PRB 71, 014417 (2005), 24 sites, as quoted by the records above | [F] |
| −0.4669 | Zenodo 25526038 (2026-12-22), 12-site star with a zero-sum gauge | [E] exact rational |
| −0.475194 | arXiv:2602.12998, 29-site Anderson bound | [F] |
| −1/2 | triangle Anderson bound | [E] |

DMRG [≈]: −0.4386(5) (Depenbrock, McCulloch, Schollwöck, PRL 109, 067201).

## 4. Triangular

| Lower bound (TL) | Source | Kind |
|---|---|---|
| −0.568440 | PR #382472 (2026-12-27, open) | arithmetic not checked here |
| −0.568445 | PR #380058 (2026-12-26, open) | arithmetic not checked here |
| −0.584281 | `ronak14p/triangular-lattice-heisenberg-ground-state-energy`, 18-site patch | [E] certified interval elimination |
| −0.5925, −0.594 | PRs #408042, #402886 (open) | certified according to their descriptions |
| −0.5967 | Zenodo 25643657 (2026-12-25), 13-site star | [E] |
| −0.631966 = (2√5−7)/4 | Zenodo 25526038, 7-site wheel | [E] |

Reference value [≈] quoted by the 18-site entry: −0.5513.

## 5. Chains
Majumdar–Ghosh (J₂ = 1/2): e₀ = −3/8 exactly, by the classical 3-site argument.
Nearest-neighbour chain: e₀ = 1/4 − ln 2 = −0.443147… exactly (Bethe, Hulthén). Kull et al. report
SDP lower bounds [F] with error about 3·10⁻⁴; Barthel–Hübener about 2·10⁻³ (both as quoted in 2212.03014).

## 6. Method lineage
Cluster lower bounds: Anderson 1951; Tarrach–Valentí 1990; optimised cluster couplings are credited to
Nishimori and Ozeki; decomposition bounds for finite spin systems: Bärwinkel, Schmidt, Schnack
(cond-mat/0210458). SDP duals of the same idea: Barthel–Hübener, Kull et al. Zero-sum multi-spin
counterterms with exact arithmetic are already used for pyrochlore (Zenodo 24618645, 18 sites), kagome and
triangular lattices. **The method used here is not new.** What appears to be new is the set of J₁–J₂
certificates on the square lattice.

## 7. This work against the above

| Object | This work (exact) | Sharpest found | Difference | Tag |
|---|---|---|---|---|
| square, J₂=0 | −0.6943678 | −0.6735290 | 0.0208388 weaker | **N0** |
| square, J₂=0.25 | −0.5906016 | none in the TL | – | **N1** |
| square, J₂=0.5 | −0.5101344 | none in the TL; 10×10 SDP [F] −0.510813 | 0.0006786 tighter than the 10×10 value | **N1** |
| square, J₂=0.55 | −0.5045335 | none in the TL; 10×10 SDP [F] −0.504854 | 0.0003205 tighter than the 10×10 value | **N1** |
| square, J₂=0.6 | −0.5043906 | none in the TL; 10×10 SDP [F] −0.505984 | 0.0015934 tighter than the 10×10 value | **N1** |
| square, J₂=1 | −0.7698361 | none in the TL; 10×10 SDP [F] −0.717637 | 0.0521991 weaker than the 10×10 value | **N1**, weak bound |
| kagome | −0.4577195 | −0.446080; exact-integer −0.449032265 | 0.0116395 and 0.0086872 weaker | **N0** |
| triangular | −0.58359 | −0.568440 | 0.015150 weaker (0.000691 tighter than −0.584281) | **N0** |
| chain, J₂=0 | −0.4473968 | exact value −0.4431472 | 0.0042496 weaker | **N0** |
| chain, J₂=1/2 | −3/8 | exact value −3/8 | equal | **N0** |

The comparison with the 10×10 SDP values is legitimate because the 16-site cluster embeds in every L×L
torus with L ≥ 5, so each bound also holds there. It is not a claim about the SDP method: a larger
relaxation could overtake these numbers.

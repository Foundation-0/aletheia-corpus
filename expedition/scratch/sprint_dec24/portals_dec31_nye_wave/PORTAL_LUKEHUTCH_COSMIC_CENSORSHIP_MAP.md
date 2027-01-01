# Portal map — lukehutch physical cosmic censorship

Phase-1 only. Author's terms first. Oracle: `oracle_lukehutch_cosmic_censorship.py` (21/21 PASS, 0.020 s, stdlib). Lean was counted, not built.

Tags: `[SURVIVED]` `[FALSIFIED]` `[PARTIAL/FRAGILE]`.
Dispositions: `ESCALATE_TO_PROVER`, `RE_ENTER_PORTAL_<X>`, `HOLD_NO_PR`.

## 1. T0 inventory

### Portal A — `lukehutch/no-naked-singularities`

- Created 2027-01-01. Default branch `main` only. Commits: `14cbd62592` initial; `a7d479a7f4` paper+Lean+Python; `75f40532d3` README LaTeX fix. Issues 0. PRs 0.
- Tree: `no_naked_singularities.tex` (747 lines, 29 numbered equations), PDF, bib (50 entries), `verification/no_naked_singularities_check.py`, `verification/bib.md`, Lean 4.36 modules. README cites `dag_check.py --strict`; that file is not in the git tree.
- Lean (raw `main`, not `lake build`): 1802 lines, 65 `theorem`/`lemma` tokens, 0 code `sorry`. The string `axioms):` on `TierIObstructions.lean:890` is prose, not an `axiom` declaration.
- alphaXiv `2701.physical-cosmic-censorship-vacuum-singularities` (fetched HTML, submitted 01 Jan 2027) repeats the TeX abstract. The slug is not an `arxiv.org` id; the TeX contains no `arXiv:` key.

Author's claim, verbatim in structure: Family 390 (OpenAI, Dec 2026, `ħ=0`) is accepted as a classical PDE theorem. Open set of smooth AF data for 4D `Ric(g)=0` with DSS echoes `R(n)=R_0 e^{-nL}`, metric `g=e^{-2τ}G`, Kretschmann `K(τ+L)=e^{4L}K(τ)`, wave-encoded UTM, visible Tipler blowup, `I^+` cut at finite Bondi time, `2^{ℵ₀}` vacuum extensions past a Cauchy horizon, unbounded horizon area for `B<b<C`. Physical claim: every one of those outcomes fails once `Φ_vac=ℓ_P² c=ħG/c²>0`. Tier I = QM+classical GR. Tier II = holographic capacity `η=1/(4ℓ_P²)`. Theorem 8 (`refute_f390_unconditional`) needs no UV-regularity and no complete `I^+`. Theorem 9 (`uv_regular_collapse_classification`) is conditional on `L_curv,min≥ℓ_P` and complete `I^+` without singular tips, and then asserts physical WCC+SCC plus a three-regime trichotomy.

Mechanism actually used: not trapped-surface formation, not the Penrose inequality, not NEC violation. It is a finite-`ħ` aperture. Pair creation at `λ̄_{C,e}` exits Paper I's stability ball because `δg∼(ℓ_P/λ̄)^2≈1.752×10^{-45}` while `h_l^{D_0}≤2^{-100 D_0}`. Graviton occupation `N_occ=κ_GW h^{3γ+1} R²/(64π² ℓ_P²)` drops below 1. Margolus–Levitin and `e`-fold counting kill the UTM calendar. Compton localization gives `R_s≥√2 ℓ_P`. Tier II adds LPI of proper `ℓ_P`, a shrinking-ball tape bound, Hawking–Hartle `δ_i S>0`, and a stretched horizon.

Bib hits censorship literature only as Penrose 1965/1969, Hawking–Penrose 1970, Christodoulou 1999 (instability, codimension ≥1, scalar field). No Christodoulou 1994 existence paper, no Choptuik, no Gregory–Laflamme / Lehner–Pretorius, no BKL, no Kerr overspinning.

### Portal B — `lukehutch/gr-qc` (Law-1 re-entry)

- Branch `main` only. 0 issues, 0 PRs. HEAD `c49d9242af` (2026-12-30), Paper VI subtitle line breaks. Recent substance is Paper VI (uncomputable intelligence, 3-body no-fast-forward, Glennie), not a new censorship theorem.
- Six-paper arc. Paper III states the same `R_{s,min}=√2 ℓ_P` and derives Einstein from three Planck-bandwidth axioms. Paper IV states the `2ℓ_P` stretched horizon. The new manuscript's Tier II cites `HutchisonFields2026` and `HutchisonHorizons2026`, i.e. that arc. Tier I's Compton floor is proved in the new TeX from `R_s/λ̄_C=2(M/m_P)²` without those axioms; the tape, LPI, and relay theorems are not independent of them.
- Of 100 public `lukehutch` repos, the only GR/censorship hits are `gr-qc` and `no-naked-singularities`.

### Portal C — local operators

`GROK_PHYSICS_NS_EQUILIBRIUM_MAP.md`: flag generator `L_ν=-νA+σN`, `ω(L)>0` iff `ν<3/4`, `ν·K_entry=1/3`, shell identity `∂_t ρ+div_σ Π=-2ν e^{2ασ}ρ` with `source_free_iff ν=0`. `repos/gravity/CLAIMS.md` is galactic Jeans/`σ_*=185.59 km/s`, not a censorship operator. `physics0` is a project hub. `continuum/README.md` is one sentence. No shared symbol with Hutchison's `Φ_vac`.

## 2. Scoreboard

| Claim | Tag | Oracle lock | Disposition |
|---|---|---|---|
| Scale identities `Φ_vac=ħG/c²`, `λ̄/ℓ_P=m_P/m_e`, `ln(m_P/m_e)=51.527840` | `[SURVIVED]` | rel `1.5×10^{-8}` vs quoted `ℓ_P` | `ESCALATE_TO_PROVER` |
| `ρ_pair/ρ_geom=8π(m_e/m_P)²=4.403×10^{-44}` does not stop collapse; `δg/2^{-200}=2.815×10^{15}` leaves the stated ball | `[SURVIVED]` as ball-exit; `[FALSIFIED]` as a general naked-singularity killer | same run | `ESCALATE_TO_PROVER` (ball only) |
| Year point values `N_sun=2.047×10^{-47}`, `N_H(l=1)=0.0443`, `N_H(l=2)=1.714×10^{-122}`, `h_3 R_H/ℓ_P=4.171×10^{-30}`, `N_tot(h_5)=1.755×10^{-30}` | `[SURVIVED]` | `h_l=2^{-100 l}` | `ESCALATE_TO_PROVER` |
| "122 decades" is the uniform theorem | `[PARTIAL/FRAGILE]` | eq. `year2` only proves `<10^{-18}` after `κ≤10^{100}` and a `10^{-120}` envelope | `HOLD_NO_PR` |
| Kugelblitz `M≥m_P/√2`, `A≥8π ℓ_P²`, `S/k_B≥2π` | `[SURVIVED]` | `A/ℓ_P²=8π` | `ESCALATE_TO_PROVER` |
| Horizon Kretschmann of that minimal hole is a curvature cap on the interior | `[FALSIFIED]` | `K(r=R_s)=3 ℓ_P^{-4}` finite; `K=48M²/r^6→∞` as `r→0` | `HOLD_NO_PR` |
| DSS law `K(τ+L)=e^{4L}K` | `[SURVIVED]` iff every length, including `M`, scales; fixed-mass `r^{-6}` is a different law (ratio `2.69×10^4` vs `e^{4L}=897.8` at `L=1.7`) | exact | `ESCALATE_TO_PROVER` |
| Vacuum NEC focuses rays into trapped surfaces | `[FALSIFIED]` | `Ric(k,k)=0`; `σ=0` keeps `θ=0.4` to `λ=5`; `\|σ\|²=0.25` focuses at `λ=1.456<1.6` | `ESCALATE_TO_PROVER` |
| Kerr `a≤M` area ceiling `A≤16π(GM/c²)²` | `[SURVIVED]` for horizons | Schw ratio 1; `a=0.9M` ratio `0.7179` | `HOLD_NO_PR` |
| Compton floor forbids `a>M` naked Kerr | `[FALSIFIED]` | discriminant `1-1.21=-0.21`, no horizon, so `A≥8πℓ_P²` never applies | `HOLD_NO_PR` |
| Shell rate `≤½ ν̃_max`, test clock `≤2/(3√3)ν̃_max` | `[SURVIVED]` | maxima `0.500000`, `0.384900` | `ESCALATE_TO_PROVER` |
| Stretched root `r̄³(r̄-1)=1/2` in `(1.253,1.254)`; Tolman `T_Tol=(T_P/4π) r̄²` | `[SURVIVED]` | `q(1.253)=0.4977`, `q(1.254)=0.5009`; identity exact at `r̄=1.2535` | `ESCALATE_TO_PROVER` (under A4) |
| LPI countermodels | `[SURVIVED]` as algebra | `f(0)=-15/16`, `α_*=0.695415`, `W=α^{-1}` never hits `α=0` | `ESCALATE_TO_PROVER` (conditional) |
| `δ_i S` integral `λ₀²/2` and Hawking budget coefficient 480 | `[SURVIVED]` | integral rel `<10^{-8}`; `(3/4)*640=480` | `ESCALATE_TO_PROVER` |
| Physical WCC+SCC for all collapse | `[PARTIAL/FRAGILE]` | Thm 9 assumes the UV floor and complete `I^+` it then reports | `HOLD_NO_PR` |
| Classical vacuum GR forbids naked singularities | `[FALSIFIED]` | author denies it; `ħ=0` control leaves `Ric(g)=0` untouched | `HOLD_NO_PR` |
| README `197/197` and `dag_check.py` | `[PARTIAL/FRAGILE]` | Python file not re-run here; `dag_check.py` absent from tree | `RE_ENTER_PORTAL_no-naked-singularities` |

Minimal counterexamples, each outside the proved ball-exit:

- Christodoulou 1994: naked singularities for a massless scalar in spherical symmetry. Not vacuum. 1999 instability (the only Christodoulou item in the bib) says the set is thin. It does not touch 4D vacuum, and it is not killed by an electron Compton floor.
- Choptuik 1993: DSS critical collapse, echoing period `Δ≈3.45`. Stellar `ln(R_{s,⊙}/ℓ_P)/Δ≈25.6` echoes before a Planck floor. That caps a physical continuation. It does not falsify the classical critical solution.
- Gregory–Laflamme / Lehner–Pretorius: classical vacuum Einstein in `D≥5`, black-string pinch-off to a naked singularity. The manuscript's area law is 4D `πR²` and `8πℓ_P²`. The argument does not transfer.
- Kerr `a>M`: stationary vacuum, naked ring, no event horizon. The area floor is silent. Dynamical overspinning is a different conjecture and is not proved here either.
- BKL / Kasner mixmaster: oscillatory spacelike curvature blowup, typically behind a horizon. Not a monotone `e^{4τ}` tower, so `N_echo^pair` does not bound it.

## 3. Why-peel

### P1. "Physical cosmic censorship rules out vacuum naked singularities"

- **T1.** Positive `Φ_vac` makes every visible vacuum singularity impossible.
- **T2.** What is proved unconditionally is exclusion of Family 390's infinite DSS tower, its `h_l=2^{-b_Y l}` packets (`b_Y≥100`), its calendar (`6·2^{1024}` plate `e`-folds, `log10=309.033` vs `ln(R_H/ℓ_P)≈140.29`), and its frequency-space tape, plus a Compton lower bound on horizons that actually form.
- **T3.** Pair density at the Compton curvature is `4.4×10^{-44}` of the geometric density. The author says so. The kill is `δg` versus a ball of radius `≤2^{-200}`, not Raychaudhuri focusing and not backreaction. Leaving that ball is not the same statement as leaving every open set of naked data.
- **T4 that survives.** An infinite exactly self-similar classical-wave computer whose stability ball is smaller than `∼10^{-45}` cannot stay both classical and pure-vacuum once `ħ>0`. A localized horizon cannot have `R_s<√2 ℓ_P` if formation requires `R_s≥λ̄_C(M)`.
- **T4 that is false.** "The classical vacuum Einstein equation has no naked singularities." False by the author's own boundary, and false in `D≥5` vacuum (Gregory–Laflamme) and for stationary Kerr `a>M`. "Incompleteness is removed." Penrose 1965 still fires once a trapped surface forms; the manuscript reinterprets the incomplete end as a UV boundary only inside Definition 2.

Silent assumptions, separated from sloppy phrasing:

- `ħ>0` is not silent. It is the hypothesis. Calling Tier I "classical GR" is the sloppy phrase: pair creation, graviton occupation, and Margolus–Levitin are quantum.
- Global hyperbolicity and complete `I^+` are hypotheses of Theorem 9, not conclusions of Theorem 8. The README table compresses them into one "physical WCC/SCC" row. That compression is prototype friction.
- Spherical `u_max` classifies the trichotomy. Family 390's data are non-spherical gravitational waves. The trichotomy does not inherit the open set.
- Horizon stability is assumed when the stretched-horizon quartic uses the Schwarzschild lapse. It is not proved for the Family 390 metric.
- Holography is labeled Tier II. It is not smuggled into the Compton algebra. It is smuggled into any reading that treats Theorem 9 as unconditional.

### P2. "Shear entropy is a geometric censorship identity"

- **T1.** `δ_i S>0` censors the singularity.
- **T2.** The integral `∫_{-λ_0}^0 (-λ)dλ=λ_0²/2` is exact. The author writes that the same term does not invalidate `Ric(g)=0` at fixed macroscopic `R`.
- **T3.** Raychaudhuri `∇_k θ=-θ²/2-|σ|²-Ric(k,k)` has a source `-|σ|²` whether or not one multiplies it by `η=1/(4ℓ_P²)` and calls it entropy.
- **T4.** Positive shear focuses. It does not by itself produce a horizon, and the entropy rewrite needs Axiom A4.

## 4. Repaired theorem

Steelman, no larger than the proofs:

In any 4D theory with `ħ,G,c,m_e>0`, an infinite DSS vacuum cascade of the Family 390 type (`h_l≤2^{-100 l}`, stability ball `≤ h_l^{D_0}`, frequency-space tape `c_S h^{-α_S}`) cannot persist as a pure classical vacuum solution: occupation, Compton pair amplitude, Margolus–Levitin, and (if A4 is granted) holographic capacity each fail after finitely many echoes `N≤⌊L^{-1} ln(R_0/ℓ_P)⌋`. Independently of A4, a horizon formed by localizing a rest mass obeys `A≥8π ℓ_P²`. Neither clause is weak or strong cosmic censorship, and neither clause constrains `Ric(g)=0` at `ħ=0`.

## 5. Operator cross-pollination

Coordinate-free collision with the equilibrium map, and nowhere else:

1. **Source on the null ray.** Herbert `∇_μ J^μ=0` along a congruence is the source-free truncation `∇_k θ=0`. Vacuum GR still has `∇_k θ=-θ²/2-|σ|²`. Oracle: that source focuses (`λ=1.456`); the truncation does not. Same split as `source_free_iff ν=0` on the viscous shell `∂_t ρ+div Π=-2ν e^{2ασ}ρ`. Hutchison's `δ_i S∝η|σ|²` is this source times the Bekenstein factor `η`, not a new operator. `L_ν=-νA+σN` does not appear in the TeX. Do not identify `σ_shear` with the flag nilpotent `N`.
2. **Profile continuation versus a floor.** DSS `K∝ e^{4τ}` continues for all `τ` at `ħ=0`, just as `s_crit²(α)` stays finite through `α=5/4` (`s_crit²(5/4)=1.043…`) while the `L²` weight `γ_E` hits 0. The Planck echo cap is an external floor on `τ`, analogous to that weight wall. It does not cancel the blowup ODE. Fixed-mass curvature `∝ r^{-6}` is a different continuation and is the wrong comparison (oracle ratio `2.69×10^4` vs `e^{4L}`).
3. **No merger with Foundation-0 gravity / continuum / physics0.** Those trees do not contain `Φ_vac`, Raychaudhuri, or the Penrose inequality. Galactic `σ_*` is a different scale. Joint paper: `HOLD_NO_PR`.

## 6. Dispositions

| Item | Order |
|---|---|
| Algebra of `Φ_vac`, occupation, kugelblitz, DSS `e^{4L}`, redshift maxima, stretched quartic, Tolman identity, LPI `f`, shear integral, budget 480 | `ESCALATE_TO_PROVER` |
| Ball-exit reading of Family 390 Prop. 5.1(4), with the open-set gap stated | `ESCALATE_TO_PROVER` |
| Theorem 9 as physical WCC/SCC | `HOLD_NO_PR` |
| `dag_check.py` missing; Python `197/197` not re-executed here; Lean not built | `RE_ENTER_PORTAL_no-naked-singularities` |
| `gr-qc` Papers III–IV as the actual home of A4 and `√2 ℓ_P` | `RE_ENTER_PORTAL_lukehutch_gr-qc` |
| Christodoulou / Choptuik / Gregory–Laflamme / Kerr `a>M` / BKL as targets of this manuscript | `HOLD_NO_PR` |
| One operator across Hutchison × Herbert × Buckmaster × Foundation-0 | `HOLD_NO_PR` |

## 7. Close

`PORTAL_LUKEHUTCH_COSMIC_CENSORSHIP_MAP.md`. Oracle 21/21 in 0.020 s.
1. `[SURVIVED]` Finite-`ħ` arithmetic against Family 390's own ball, calendar, and tape.
2. `[FALSIFIED]` Any reading that this is a classical vacuum censorship theorem (`ħ=0` and `D≥5` vacuum survive; interior `K→∞` at `r=0` survives the area floor).
3. `[PARTIAL/FRAGILE]` Physical WCC+SCC: Theorem 9 assumes UV regularity and complete `I^+`.

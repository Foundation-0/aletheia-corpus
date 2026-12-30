# VERDICT: PR102_PR104_EXCAVATED

CPU/network-only excavation (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`). No GPU workloads, no `lake build`, no Lean, no GitHub comments, no pushes. All raw evidence is preserved in this directory: `raw/` (GitHub API JSON, full `.diff`, commit patches), `heads/` (full raw T⁰ text of every file of `#102` and `#104`), `stripped_operators*.txt`, `sop19_interpose*.json`. No `tmp_repos/` clone was needed — 16 full file texts were fetched directly at exact HEAD SHAs via `gh api -H "Accept: application/vnd.github.raw"`, so `tmp_repos/` was never created and disk headroom is unchanged.

Excavation timestamp: 2026-12-29T09:36Z–09:40Z (CST UTC-06). Snapshot baseline for the `#102` delta: `pr102_snapshot/pr102_meta.json` HEAD `8cb9d1d5629f5f013a378db04c78407b7c027111` (3 commits, 6 files, 2026-12-29T08:31:51Z).

---

## 1. Executive table

| PR | HEAD SHA | Draft | Title / author | Files | Lines (+/-) | Commits | CI check runs at HEAD | Comments (issue / review) |
|---|---|---|---|---:|---:|---:|---|---|
| `Foundation-0/continuum#101` | `5cc964c906658bd801d3234088987227ef74d7a8` | false (open, non-draft) | Research intake: entropic Madelung equilibrium and rotating horizons — `orda-aska` | 2 | 1593 / 0 | 1 | 35: 34 success, 1 skipped (`deploy`) | 1 / 0 (`orda-aska` 07:33:43Z: auxiliary `Tr X` mismatch, local `Λ` variation, slow-rotation IFT obstruction) |
| `Foundation-0/continuum#102` (UPDATED) | `23d10fdedf290dfa219c106ba48f50eebbea3189` | **true** | Entropic Madelung follow-up: repaired wall smooths a spherical inner horizon, but fails beyond first order in spin — `orda-aska` | 13 | 2571 / 0 | **12** | **38: 37 success, 1 skipped** (`deploy`); includes new 3× `Symbolic Verification (Python 3.11/3.12/3.13)` all success | **8 / 0** (all by `orda-aska`, 08:31:51Z–09:32:14Z) |
| `Foundation-0/continuum#103` (OURS) | `59ac112127e00874a3e67aa5a82d2c02b6858431` | true | Work-in-progress Draft: entropic Madelung obstructions, finite-resolution identities and Lean blueprint — `ahrazzle` | 30 | 11377 / 0 | 3 | 35: 34 success, 1 skipped (`deploy`) | 0 / 0 |
| `Foundation-0/continuum#104` (NEW) | `91db554abb6b3e499e2761423319954106349c2e` | **true** | Work-in-progress Draft: entropic Madelung connections, a saturation exponent for the wall, and a sharper coarse-graining bound — `orda-aska` | 3 | 826 / 0 | 2 | 35: 34 success, 1 skipped (`deploy`); **no CI for its own two scripts** (PR body states "Neither is wired into CI yet") | 0 / 0 |
| `Foundation-0/gravity#41` (OURS) | `089a17d158cd360a79828fd733f6bc7d3295cdf6` | true | Log-curvature vacuum stability, auxiliary action and Kerr obstructions — `ahrazzle` | 5 | 706 / 0 | 2 | 0 check runs (no workflow on this repo/branch) | 0 / 0 |
| `Foundation-0/physics0#25` (OURS) | `fc5c684d302676770aca7c9613de56cad747232f` | true | Finite-resolution equilibrium identities and exact obstructions — `ahrazzle` | 4 | 547 / 0 | 2 | 0 check runs (no workflow on this repo/branch) | 0 / 0 |

Sibling PR/branch activity check across `Foundation-0/{continuum,gravity,physics0,definition,math0}` in the last 24 h:
- `orda-aska` opened **only `#104`** as a new PR; `#101`, `#102` are his other PRs in this window. Branch refs: `#101` = `research/entropic-madelung-session-20261229`, `#102` = `bayan/amazing-sagan-la2z5w`, `#103` = `wip/entropic-madelung-obstructions-and-peel`, `#104` = `bayan/hopeful-maxwell-dx5lud`. No new `orda-aska` PR or branch in `gravity`, `physics0`, `definition`, or `math0` in the last 24 h. Public events show him actively reviewing `Foundation-0/silic0n` and `Moissanite-Labs/weft-loom` at 09:19–09:25Z, outside the five target repos. All four continuum PRs are `mergeable: true`, `mergeable_state: clean`.

---

## 2. Lossless T⁰ summary of updated `#102`

### 2.1 Exact delta from prior snapshot (`8cb9d1d` → `23d10fd`)

Full compare diff saved at `raw/pr102_update_delta.diff` (1770 lines, 106,604 bytes). **9 new commits** (of 12 total), **7 new files**, **4 modified files**, **0 deletions**:

| Commit SHA | Time (Z) | Message |
|---|---|---|
| `45d6c2daa0a7` | 08:08:08 | Resolve the entropic-Madelung inner-horizon question from PR #101 |
| `812444da857b` | 08:23:22 | Add working draft of a repaired logarithmic wall |
| `8cb9d1d5629f` | 08:29:31 | Compute the inner horizon with continuous crossing fluxes *(snapshot HEAD)* |
| `6fba5f5d0590` | 08:35:14 | Prove linear mass growth and a smooth inner horizon for the repaired wall |
| `14cdaf69310f` | 08:36:01 | Credit earlier work on slower mass growth in regular black holes |
| `f50f816655bc` | 08:43:10 | Cross-check the vacuum modes of PR #103 and state the 2-form normalization |
| `214f01f31d3f` | 09:02:59 | Add rotation, steps 1 and 2: covariant action and first order in spin |
| `6973c073e2cb` | 09:06:45 | Rotation, step 3: a curvature-bounding wall breaks the non-spherical modes |
| `4c5270bc731d` | 09:07:05 | Remove bytecode committed by mistake |
| `0d70228c127c` | 09:14:20 | Rotation: a no-go for any covariant theory with second-order twist modes |
| `45cd9480f913` | 09:25:26 | Compare particles and black holes under the repaired wall |
| `23d10fdedf29` | 09:32:11 | Act on the review in PR #104 |

**Exact final commit `23d10fd` delta** (`raw/commit_23d10fd.diff`, 138 lines) responding to `#104` review (`91db554`, read at `4c5270b`):
- `PARTICLES.md:78-82` (+5): new CHECKED charge-weighted soft-wall exponent `d ln T/d ln r = 1 − σ(3 − Q²/(2mr − Q²))` wherever `H > 0`; conclusion: charge only relaxes `σ ≤ 1/3`, and bound returns as local mass grows.
- `REPAIRED_WALL.md:81` (+2): flags that table ray starts below `r₋`, outside theorem rectangle; adds trapped-from-start ray result (ratios 0.9945, 0.9999, 0.9999).
- `THEOREM.md:129` (+2): adds Brihaye–Herdeiro–Radu `arXiv:1605.08901` citation next to Theorem 3(a).
- `THEOREM.md:181` (1 line changed): records `#104` second vacuum `βλ = 0.7153` and its instability in §7 open items.
- `inner_horizon.py:12-14,109-111,117-118,137-138,149,159-161` (+12/-3): new `inside` ray index, `trapped` flag, `own` prediction, enforced `trapped and below < 0 and abs(inner_ratio - 1) < 2e-2`.
- `verify_particles.py:66-73,171` (+9): new CHECK `soft_wall_exponent` verifying `d ln T/d ln r = 1 − σ(3 − Q²/(2Mr − Q²))` symbolically; added to `CHECKS`.

### 2.2 Full 13-file inventory (exact line counts, HEAD `23d10fd`)

| File | Lines | Kind | Content |
|---|---:|---|---|
| `.github/workflows/verify-entropic-madelung-equilibrium.yml` | 72 | CI | Python 3.11/3.12/3.13 matrix, `sympy==1.14.0`, `numpy==2.3.5`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`; runs `verify.py \| cmp - CERT.json` in 3 modes, `vacuum_modes.py`, `verify_wall.py`, `inner_horizon.py`, `verify_rotation.py`, `verify_particles.py`; all `-I -B -W error` |
| `studies/entropic-madelung-equilibrium/CERT.json` | 91 | cert | Canonical JSON of `verify.py`, 14 check groups, `verdict: PASS`, `failed: []` |
| `THEOREM.md` | 207 | proof | Original 4×4 wall refutation (Theorems 1–4, Corollaries 1.1–1.3) |
| `REPAIRED_WALL.md` | 118 | draft | Spherical logarithmic repaired wall + 10 numbered claims + numerical comparison |
| `REPAIRED_WALL_PROOF.md` | 118 | proof | 6-step written proof of linear mass growth + `C^∞` extension + algebraic-wall corollary |
| `ROTATION.md` | 192 | proof | Covariant 4D Horndeski action, first-order spin, Theorems 3.1–3.4, negative rotation result |
| `PARTICLES.md` | 123 | proof | Charged black holes vs point particles, `g = 2` theorem, `R³ > 6βM` |
| `verify.py` | 402 | sympy | 14 symbolic checks behind `THEOREM.md` + negative controls |
| `verify_wall.py` | 227 | sympy | 11 symbolic checks of field equations, identities, angular coupling, de Sitter limit |
| `vacuum_modes.py` | 87 | sympy | 5 cases of momentum-space 6×6 Hessian, independent cross-check of `#103` §1.5 |
| `verify_rotation.py` | 566 | numpy | 15 numerical checks of full covariant field equations via truncated Taylor series + dual numbers |
| `verify_particles.py` | 188 | sympy/numpy | 9 checks: `g=2`, charge threshold, soft-wall exponent, electron numbers |
| `inner_horizon.py` | 180 | numpy | RK4 continuous crossing-flux comparison of `gr`, `hay`, `log` |

### 2.3 Exact equations, theorems, and obstructions in updated `#102`

**A. `THEOREM.md` (original wall refutation; algebra checked by `verify.py`, 14 checks)**
- §0 setting: `X = (αM − βRic)g⁻¹`, `M_{μν} = Re(∇_μφ∇_νφ*) + m²|φ|²g_{μν}`, `W = G̃g⁻¹ = I + X`, `S = ℓ_P⁻⁴∫√−g[−Tr ln W − 2βΛ]`, `Λ` fixed.
- §0 corrections table (lines 28–35): printed `(H−I)X` → `HX` (elinearization to `−Tr ln(I+X)`); local `Λ` variation forbidden; Bohm coefficient `1` not `½`, no remainder; mass limit `2m` not `m`; `det G̃ > 0` insufficient, spectrum of `W` must avoid `(−∞,0]`; `κ₋ = 0` needs root order ≥ 3 not 2.
- **Theorem 1** (embedding): `β(R_{μν} − ½Rg_{μν} + Λ'g_{μν}) = α(Re∇_μφ∇_νφ* − ½g_{μν}|∇φ|²)`, `□φ = 0`, `βΛ' < 1` ⇒ exact toy solution with `Λ = −(2/β)ln(1−βΛ') − Λ'/(1−βΛ')` and `W = (1−βΛ')I`; conversely `W = wI` constant gives this GR branch.
- **Corollary 1.1**: Kerr (`0<a<M`, `φ=0`, `Λ=0`) solves with `W = I`; `|κ₋| = √(M²−a²)/(2Mr₋) = M/a² − 3/(4M) − a²/(16M³) + …`, `r₋ = M − √(M²−a²)`; diverges as `a→0`, vanishes only at `a=M`; ring singularity + `g_φφ < 0` while `det W = 1`.
- **Corollary 1.2** (rigidity): formal power series `g = g₀ + βg₁ + …` with `φ=0, Λ=0` ⇒ `Ric(g)=0` to all orders; no de Sitter core; `Λ_𝒢 ≡ 0`.
- **Corollary 1.3**: every vacuum GR evolution is a toy evolution with `W=I`; Luk / Luk–Sbierski weak null singularities unchanged.
- Kasner–scalar exact example: `ds² = −dt² + Σ t^{2p_i}dx_i²`, `p=(½,⅓,⅙)`, `φ = √(11β/18α) ln t`, `X = 0` with `βRic → −11/(18t²)`.
- **Theorem 2**: Newman–Janis `m(r)` Ric has double eigenvalues `λ₁ = (r m″Σ + 2a²cos²ϑ m′)/Σ²`, `λ₂ = 2r²m′/Σ²`, invariant under `m → m + δM`; odd multiplicity `k ≥ 3` needed for `κ₋=0`; example `a=1`, `m₀ = (7r²−10r+13)/(2(r²+4))`, `Δ₀ = (r−1)³(r−4)/(r²+4)`; shifts `δM = ±1/100` give `r₋ = 0.7279 / 1.4005`, `κ₋ = −0.0620 / −0.0280`, max Ricci eigenvalue `1.77 / 0.38`.
- **Theorem 3(a)**: any metric theory, smooth bifurcate Killing horizons with `κ_± ≠ 0`, `Ω₊ ≠ Ω₋`, smooth `φ` ⇒ `φ` and all derivatives vanish on at least one horizon (Rácz–Wald coordinate proof `χ_j = c V^{j−iσ/κ}`); synchronized `ω = nΩ₊` kills it at inner horizon. **(b)**: Newman–Janis `a≠0`, `K = (r²+a²)ω − an`, `d²R/dy² + [K² − Δ(λ+μ²r²)]R = 0`, flux conservation ⇒ bound `C¹` solution is `R ≡ 0`. Line 129 credits Brihaye–Herdeiro–Radu `1605.08901`.
- **Theorem 4**: adding Riemann sector does not restore implication. **(a)** locally AdS₄ rotating BTZ string `ds² = dχ² + cosh²(χ/ℓ) ds²(rot BTZ)`, `κ₋ = −(r₊²−r₋²)/(ℓ²r₋) ≠ 0`, wall `(1+β/ℓ²)` on 2-forms, `(1+3β/ℓ²)` on vectors. **(b)** pp-waves `ds² = −2dudv + h(u)(x²−y²)du² + dx² + dy²`, `Riem²` as 2-form operator `= 0`, `det(I−b·Riem) = 1` for arbitrary `h`.
- §5 stability: `P(1 + ½βP) = 0`, `P = ω²−k²`; spin-2 `m² = −2/β`, scalar `m² = +1/β`; three-block `-6/(5β)`, `+3/(5β)` (credits `#103` scalar mode and Pereira). `β = ℓ_P²/(16π)`, growth `√(2/β) ≈ 10/ℓ_P`.
- §7 open items updated at line 181 by `23d10fd` to include `#104`'s second vacuum `βλ = 0.7153`.

**B. `REPAIRED_WALL.md` + `REPAIRED_WALL_PROOF.md` (spherical repaired wall)**
- `ψ = (1 − (∇r)²)/r²`, `W = 1 − βψ`, `−ln W = 2βM/r³`, `h(ψ) = −ln(1−βψ)/β = ψ + βψ²/2 + β²ψ³/3 + …`, `1/h′(ψ) = W = e^{−2βM/r³}`.
- Static `f = 1 − (r²/β)(1 − e^{−2βM/r³}) = 1 − 2M/r + 2βM²/r⁴ + O(β²)`; centre de Sitter radius `√β`; `f″, f′/r, (1−f)/r² = (1/β)·functions of y = 2βM/r³`, limits `(−2,−2,1)` at `y→∞`, curvature bound independent of `M`.
- First law: `M = −(r₊³/2β)ln(1−β/r₊²)`, `S = πr₊² + πβ ln(r₊²−β) + const`.
- Homogeneous cosmology: `H² + k/a² = (1 − e^{−8πβρ/3})/β` (HAND).
- Reduced double-null system: `ds² = −e^{2σ}dudv + r²dΩ²`; `r_uv = −e^{2σ}(r/4h′)(3h − 2ψh′)`; `∂_v(e^{−2σ}r_v) = −L e^{−2σ}/(rh′)`; `∂_u(e^{−2σ}r_u) = −K e^{−2σ}/(rh′)`; first-order `M_v = La`, `M_u = KF/2p`, `p_v = q_u = f_r pq/F`, `(ln a)_u = K/(rph′)`.
- Proof setting: `H = 2M/r³`, `y = βH`, `W = e^{−y}`, `F = (r²/β)(1−W)−1 = −(∇r)²`, `g = ∂F/∂r|_M = (r/β)(2−2e^{−y}−3ye^{−y})`, `∂F/∂M = 2W/r`; bracket positive zero at `y ≈ 0.763`, increasing for `y>1/3`.
- Hypotheses (A)–(D): nondegenerate inner horizon `F(r₋,m)=0`, `g=2κ>0`, `r₋²(1−W₋)=β`, `r₋>√β`; `c v^{−P} ≤ L ≤ C v^{−P}` with `P>2`; `K≥0`, `∫K du>0`; first ray starts just outside inner horizon in trapped region. `F₀ = (2W₋/κr₋)L(1+o(1))`, `p₀ ≍ e^{−κv}`.
- **Theorem (PROVED)**: `M_v → (κr₋/2W₋)(r₋²/β − 1)` (independent of `u`, `K`); `r → r_∞(u) > √β`, `p → p_∞ > 0`; `V = ∫dv/2a`, `ds² = −4p(a*/a)dudV + r²dΩ²`, `r_V = −(r²/β−1)+𝓔`, `(ln p)_V = −2r/β+𝓔`, `C^∞` across `V_*`, continuation de Sitter radius `√β`. `I → ln[(r₋²−β)/(r_∞²−β)]`, `Fe^I → r₋²/β−1`.
- **Corollary**: if `w(H) ≥ cH^{−N}` and `P>N`, then `R_VV = 2L(2a*)²w/r² ≥ c v^{P−N} → ∞`; Hayward `w=(1+βH)^{−2}` has `N=2`, fails for every `P>2`; logarithm `e^{−βH}` beats every power.
- Numerical comparison (`inner_horizon.py`, `M=1, Q²=0.9, β=0.5, L=v^{−4}, K=0.05, V_START=12`): GR exponential rate `0.5873` vs `0.5873` expected, final `M_v/pred = 0.9945`; Hayward linear `0.9999`, `R_VV` exponent `1.55→1.79` toward `2`; logarithm linear `0.9999`, `R_VV ≈ 10⁻⁷¹` by `v=240`. `23d10fd` adds trapped-from-start ray (same ratios).

**C. `ROTATION.md` (covariant extension and no-go)**
- Scalar `X = −½(∇φ)²`, `W = 1−2βX`, `t = 2βX`; full 4D Horndeski functions: `G₂ = (2/β)[2t/W² − 5t/W − 3ln W]`, `G₃ = −2[2t/W² − 1/W]`, `G₄ = 1/W`, `G₄′ = 2β/W²`, `G₅ = −2β[ln|X| + t/W − ln W]`, `G₅′ = −t/W²`. Flat/planar: full logarithm CHECKED; round spheres: orders 1–2 CHECKED, orders 3–4 IMPOSSIBLE ⇒ spherical logarithmic BH is not a solution of this covariant action.
- First-order frame dragging action `−¼√−g₂ h′(ψ)r⁴F²`; `F = 6JW/r⁴`, `A = −aψ dt` (`a=J/M`), NJ metric to first order, `Ω_± = a/r_±²`, `κ₋` unchanged; `F_{uV} = ±12J·p(a*/a)·W/r⁴ → 0` with all `V`-derivatives, `C^∞` extension proved given coupling rule.
- ℓ≥2 twist action `−¼√−g₂ h′r⁴F² − ½(ℓ−1)(ℓ+2)√−g₂ r²𝒢^{ab}A_aA_b`, `𝒢^{ab} = h′g^{ab} + h″[(2/r)(∇^a∇^b r − g^{ab}□r) − 2ψg^{ab}]` (`∗`); static `𝒢^{ab} = T′g^{ab}`, `T = rh′(ψ)`; `(∗∗)`: `−∂_t²Q/f + T′r²∂_r(f∂_rQ/T′r²) = (ℓ−1)(ℓ+2)(T′/h′)Q/r²`.
- **Theorem 3.1** (PROVED): `T′ ≥ 0 ⇒ f′ > 0` (uses `ψ < 3M/(r²T) = −rψ′/2`); at most one horizon; general `T = r^{D−3}h′`.
- **Theorem 3.2** (PROVED): with `P = f/(T′r²)>0`, `S = 1/(h′r⁴)>0`, `(PQ′)′ = λSQ`, `d²Q/dτ² = λPSQ`, `Q ≥ cosh(c√λ)` ⇒ ill-posedness in every Sobolev norm.
- **Theorem 3.3** (PROVED): bounded curvature (`ψ < ψ_∞`) ⇒ `h′ − 3hh″/h′ < 0` at arbitrarily large `H`; with crossing flux `𝒢^{uu}𝒢^{vv}/(𝒢^{uv})² = 4β²a²LK/(p²r⁴(3y−1)²)` grows like `v^{P−2}`; elliptic in `(u,v)` for every `ℓ ≥ 2` when `K>0, P>2`.
- **Theorem 3.4** (PROVED, theory-independent): for any covariant 4D theory with `t → t+vφ` symmetry and twist action `(†)` with arbitrary `Z`, `𝒢^{ab}`, `(√(B/A)Zr⁴(A/r²)′)′ = −2√(A/B)𝒢^t_t` (`‡`); two neighbouring simple horizons + `Z>0` ⇒ `𝒢^t_t < 0` somewhere between; RN/Kerr escape because electric field / background rotation changes under `t→t+vφ`.
- Numbers: `T′/h′ = 1−3y`, bad region `y>1/3`; `y₋ > 0.763`; BH exist for `M > 0.978√β`; for `M < 1.104√β` bad region outside event horizon; `M=1, β=0.5`, ℓ=5,10,20 growth `10^{5.2}, 10^{10.0}, 10^{19.3}` 2% outside `r₋`. Pontryagin `*RR` partial way out (HAND).

**D. `PARTICLES.md`**
- `h(ψ) = H(r) = 2M/r³ − Q²/r⁴`, `T = rh′`.
- **Theorem 1** (PROVED): `h′r⁴ω′ = 4Qα − 6J`, `(fα′)′ = 2α/r² + Qω′`, solution `ω = aψ`, `α = aQ/r`, `a=J/M` ⇒ `g = 2` for every wall; uniqueness by positive-definite integral. Scalar Madelung wave has `g = 1` (HAND), spin in whole `ħ` ⇒ matter must be spinor.
- **Theorem 2** (PROVED): monotonic `H` near `r=0` with `∫₀r|H′|dr = ∞`, bounded `ψ` ⇒ `T′ < 0` arbitrarily close to `r=0`, with or without horizon. Logarithm one-sided: `ψ = −(e^{βQ²/r⁴−2βM/r³}−1)/β`; `atanh` two-sided wall bounds both.
- `T′/h′ = 1 − β(6M/r³ − 4Q²/r⁴) > 0 ∀r ⇔ Q⁶ > (2187/1024)βM⁴ ≈ 2.14βM⁴`; example `M=1, Q=0.9, β=0.2`: horizons `0.758, 1.285`, min `T′/h′ ≥ 0.196`; infalling mass `> r₋³/(6β) + 2Q²/(3r₋) = 1.076` (8% rise) breaks it. Charge-modified soft-wall exponent (added in `23d10fd`): `d ln T/d ln r = 1 − σ(3 − Q²/(2mr − Q²))`. Electron as point charge healthy for `√β < ≈ 4000 km`.
- Spread-out ball `R³ > 6βM`; Compton size ⇒ `M < (6β)^{−1/4} ≈ 0.64 m_P` for `β = ℓ_P²`; uncharged BH always fails (`M > 0.978√β`).

**E. `#102` PR comments (8, all `orda-aska`) — exact ledger**
| ID | Time (Z) | Key content |
|---|---|---|
| 8179553010 | 08:31:51 | Three-theory numerical table (GR exponential `0.5873`, Hayward linear but null singularity, log linear + smooth); asks for independent check of `REPAIRED_WALL.md` |
| 8179654131 | 08:36:05 | Proof written in `6fba5f5`; `1/h′` decay rate distinguishes log from Hayward (`M⁻²`); asks to break steps 1–3, 5 |
| 8179828250 | 08:43:23 | Ran `#103` at `24ac825`: 110/110, 21/21 mutants; `vacuum_modes.py` confirms 4 masses `−2/β, +1/β, −6/(5β), +3/(5β)`; **flags `#103` §1.4 vs §1.5 2-form normalization** (`2z,−z,−z` vs `4z,−2z,−2z`; pair-sum gives `−5/(2β), +10/(17β)`); overlap map `1.1↔§0, 1.6↔Thm1, 1.11↔§2, 1.13↔Cor1.1, 2.1↔Thm3` |
| 8180013091 | 08:51:05 | Rotation plan (Horndeski Fernandes `2504.07692`, spin 1, spin ≥2; De Felice–Tsujikawa `2507.11803`) |
| 8180420018 | 09:07:39 | Rotation result: covariant action works planar all orders, spheres only to order 2; frame dragging `h′=1/W`; ℓ≥2 twist modes; asks to check Theorems 3.1/3.3 and Peng–Tao–Zhu–Cai `2611.06460`; repeats `#103` §1.4 normalization flag |
| 8180599070 | 09:14:40 | Read/ran `gravity#41` (`76/76`) and `physics0#25` (`42/42`); **flags physics0#25 REPORT.md:9 misstatement**; repeats Kerr normalization; states Theorem 3.4 `(√(B/A)Zr⁴(A/r²)′)′ = −2√(A/B)𝒢^t_t` and that `(1,−4,1)` Gauss–Bonnet weights lead into Lovelock wall-failure class |
| 8180875978 | 09:25:38 | `PARTICLES.md` results: `g=2` for every wall, point sources fail, `Q⁶ > 2.14βM⁴`, `R³ > 6βM`; Theorem 3.4 does not cover static charged holes; announces Dirac-field next step; saw `#103` `59ac112` but not built/reviewed |
| 8181041317 | 09:32:14 | Responded to `#104`: fixes `inner_horizon.py` trapped ray, `1605.08901` citation, `βλ=0.7153`; notes Theorem 3.4 answers `#104` first open item for uncharged holes; adds charged soft-wall exponent; claims Dirac field, leaves t-step bound, soft-wall proof, de Sitter version |

---

## 3. Lossless T⁰ summary of new `#104`

HEAD `91db554abb6b3e499e2761423319954106349c2e`, 2 commits (`857d9b6542ee` 09:06:42 "Map the entropic Madelung packages onto open problems, with eight tested bridges"; `91db554abb6b 09:23:50 "Second pass: build on the rotation result and the two new peer packages"`), 3 files, 826 lines, 0 comments/reviews, no CI for its scripts.

| File | Lines | Checks | Status |
|---|---:|---|---|
| `studies/entropic-madelung-equilibrium/connections/CONNECTIONS.md` | 315 | 25 symbolic/exact (`check_connections.py`), 3 numerical (`regularity_ladder.py`) | PR body: 25/25 + 3 numerical pass; **not wired into CI** |
| `.../connections/check_connections.py` | 320 | 25 checks (B1a–B1d, B2a–B2c, B3a–B3c, B4a–B4d, B5a–B5b, B6, B7, B8, B9a–B9d, B10a–B10b) | sympy 1.14.0, ~15 s |
| `.../connections/regularity_ladder.py` | 191 | 3 numerical tests (algebraic ladder, exponential tails, soft walls) | numpy, ~2 min on 4 cores |

### 3.1 Exact equations and claims in `CONNECTIONS.md`

**§1 Notes for other packages (7 items, all verified against live files):**
1. `physics0#25 REPORT.md:9` Theorem 1.1 misstated: `H(Πμ)−H(μ) = D(Φμ‖Πμ)` should be `D(μ‖Πμ)`, equality `μ=Πμ`; counterexample (point mass, pairs blocks, Φ swaps 0↔2) gives `ln 2` vs `∞` (checked in `check_connections.py` B10b).
2. `gravity#41 REPORT.md:15`: "extra `Tr X` is twice the relative entropy" should refer to whole on-shell value `Tr X − Tr ln(I+X)`; `Tr X` alone has no sign.
3. Driven ring: `#103` §3.3 current `1/3` vs `physics0#25` §5 `1/9` — per-edge vs total over three edges (both right).
4. Kerr on 2-form block: correct Lorentzian domain is "no eigenvalue in `(−∞,0]`", not positivity; Kerr meets it except on measure-zero surfaces.
5. `#102 ROTATION.md` Theorems 3.1, 3.3 checked by hand, no error; `d ln T/d ln r = 1−3σ` CHECKED.
6. `#102 inner_horizon.py` reported ray started below `r₋` (`r=0.7188` vs `r₋=0.7387` in log run); fixed in `23d10fd`.
7. Missing citation Brihaye–Herdeiro–Radu `arXiv:1605.08901` added in `23d10fd`.

**§2 Inner horizons — the new saturation-exponent ladder:**
- §2.2: `w = dψ/dH = 1/h′`, log `w = e^{−βH}`; along outgoing ray `d(βH)/dv → κ₋(r₋/r_∞)³`, so `W ≈ exp[−κ₋(r₋/r_∞)³ v]`; measured ln W rate `0.885` vs `0.886` predicted (B7 checks `d(βH)/dv = κ−γ` exactly when `r_∞=r₋`).
- §2.3 algebraic ladder `ψ = H/(1+(βH)ⁿ)^{1/n}`, `w ~ H^{−N}`, `N=n+1`, `P=4, β=0.5`: `n=1,2,3,4` ⇒ predicted `R_VV ~ v^{P−N}` exponents `2,1,0,−1`; measured `1.57→1.80`, `0.82→0.91`, `−0.22→−0.11`, `−1.26→−1.13`. `V_*−V ~ v^{1−P}` ⇒ `R_VV ~ (V_*−V)^{−s}`, `s=(P−N)/(P−1)<1`, integrable divergence, radius `C¹` Hölder `1−s` (HAND).
- §2.4 exponential tails `L=L₀e^{−γv}` (outside `#102` hypothesis B): `F₀ = 2W₋L/(r₋(κ−γ))`, `γ<κ`; `M_v → (1−γ/κ)μ₀`, `d ln W/dv → −(κ−γ)c`, `d ln R_VV/dv → γ−(κ−γ)c` with `c=(r₋/r_∞)³`; for `γ>κ` bounded mass and `d ln R_VV/dv → (2−γ)κ`. Bounded window `γ/κ < c/(1+c)` (just above `1/2`) or `γ/κ > 2`; 7 rates agree to 4 digits (table shows `0.20, 0.50, 0.65, 1.50, 2.50`).
- §2.5 **one exponent `σ(H) = −d ln w/d ln H`**: `d ln T/d ln r = 1 − 3σ(H)` (B9a CHECKED), wave health `σ ≤ 1/3`, bounded curvature needs `σ > 1/3` on average (indeed `σ > 1` on average since `ψ=∫w dH` converges), `C²` horizon needs `σ ≥ P`. Seven-row master table from `σ=0` (GR) to `σ=∞` (logarithm), with **new middle rows** `0 < σ ≤ 1/3` and `1/3 < σ < 1`: `M ~ v^{1/σ}`, `R_VV ~ v^{P+(2−3σ)/σ}`, Cauchy horizon "continuous only" (same class as GR). Numerical charged soft-wall test (`P=4`, σ=1/4, 1/3, 1/2, 2/3): predicted M exponents `4,3,2,1.5`, measured at `v=600` `4.17, 3.15, 2.15, 1.69`; R_VV exponents `9,7,5,4`, measured `9.24, 7.18, 5.12, 4.10`. Interpretation: best wave-healthy wall slows mass inflation to `M ~ v³` but keeps curvature singular.
- §2.6: Christodoulou SCC formulation fails on geometric grounds for any bounded-curvature wall (metric ≥ C¹); `w → 0` degeneracy question open (OPEN).

**§3 Repaired wall vs Bianconi operator:**
- `R^{θφ}_{θφ} = (1−(∇r)²)/r² = ψ` in ANY spherical spacetime (B1a, B1b eigen-2-form); `W = 1−βψ` is one eigenvalue of `I−βRiem` in pair-sum normalisation (`β→2β` in double-sum).
- Static eigenvalues `−f″/2, −f′/2r (×2), (1−f)/r²`; Schwarzschild `(2,−1,−1,2)M/r³`, domain fails at `r³=2βM`.
- Repaired solution: `βK = 1−e^{−y}q(y)` with `q = 1+9y²/2, 1+3y/2, 1+3y/2, 1`; `q ≥ 1` ⇒ `βK < 1` ∀r>0, wall eigenvalues `1−βK ∈ (0,2.58]`, peak `2.5804` at `y=1+√7/3`; satisfies full 2-form domain although only one eigenvalue imposed.
- Kerr background: eigenvalues `(2z,−z,−z)` + conjugates, `z = M/(r−ia cosϑ)³`; `1 − ρ₀³/(r−ia cosϑ)³` zero set shrinks from sphere (`a=0`) to equatorial ring `r=ρ₀` for any `a≠0`, eigenvalue winds once; determinant of conjugate pairs never negative, vanishes only on rings; Kerr meets "no eigenvalue in `(−∞,0]`" except measure-zero equatorial disc/cones (HAND).

**§4 Healthy vs active wall:**
- §4.1 third independent derivation of `m₂² = −2A/(β(w₁+4w₂))`, `m₀² = A/(β(3w₀+w₁+w₂))`, `A=w₀+w₁+w₂` (8 weight triples; credits Pereira/Gohar via `#103`/`gravity#41`).
- §4.2: scalar-block-only `f(R)=−ln(1−βR)/β` is full nonlinear healthy `f(R)` (`m₀²=1/(3β)`, `f′=1/(1−βR)>0`, `f″>0`, `G/f′=G(1−βR)`); **Palatini form**: `q = G̃/√det(G̃g⁻¹)`, `√−q q⁻¹ = √−g G̃⁻¹` (B5b), `X(I+X)⁻¹ = cI ⇒ X = (c/(1−c))I` (B5a) ⇒ GR with massless scalar + cosmological constant for `m=0`, wall inert; effective coupling equals wall function in every row (Markov–Mukhanov limiting curvature).
- §4.3 **second de Sitter vacuum**: `βΛ(λ) = −x/(1−x) − 2ln(1−x)`, `x=βλ`, max `(2ln2−1)/β` at `x=1/2`, two-to-one; for `Λ=0` second root `x*=0.715332`, `βλ*=0.7153`, `W=0.2847I`, outside power series in β (answers `#102 THEOREM.md` §7 item 1). Lapse-constraint scalar perturbation `δ̈+3Hδ̇+m²δ=0`, `m² = (1−2βλ)/β` (Ricci block), `m² = (1−2βR)/(3β)` (scalar block), negative on second vacuum; scalaron potential `(e^χ−1−χ)e^{−2χ}/(2β)` hilltop at χ=−ln(1−x*); spin-2 `m₂² = −2(1−βλ)/β` (HAND).

**§5 Divergence vs action:** `Tr Y − n − ln det Y` split matches Jacobson entanglement equilibrium / Lashkari–Van Raamsdonk / Faulkner first law of entanglement; quadratic remainder is Fisher information = canonical energy; in Lorentzian signature along `#103` Theorem 1.9 rotation path `Tr Y − 2 − ln det Y = 2cos p − 2 ≤ 0` (B6), so divergence property is Riemannian only.

**§6 Finite-resolution identities:**
- §6.1 **sharper one-step bound**: `Rμ = πΦ(Π_∨μ − Πμ)`, `‖Rμ‖₁ ≤ √(2D(Π_∨μ‖Πμ)) ≤ √(2D(μ‖Πμ))`, where `Π_∨` averages over cells `B_i ∩ Φ⁻¹B_j` of `P ∨ Φ⁻¹P`; chain rule `D(μ‖Πμ) = D(μ‖Π_∨μ) + D(Π_∨μ‖Πμ)`; 300 exact-rational cases, mean `D_join/D_full = 0.45`. Point mass: refined bound uses `ln(|B_i|/|B_i∩Φ⁻¹B_j|) = 0` when block maps into one block ⇒ coarse law exact although all entropy hidden. t-step refinement `P∨Φ⁻¹P∨…∨Φ^{−t}P` = Kolmogorov–Sinai partitions (t-step statement OPEN).
- §6.2 known-results map: observational entropy (Šafránek–Deutsch–Aguirre), Mori–Zwanzig/Koopman, Loschmidt–Zermelo, GENERIC/Visser/Carney, B-free systems (Sarnak–Peckner), Sorkin third-order interference.

**§7 Vortex theorems:** Wallstrom (1994) objection; Brihaye–Herdeiro–Radu `1605.08901`; fuzzy dark matter vortices (Hui et al.).

**§8–§9 Next priorities / limits / sources:** 6 ranked open items; `regularity_ladder.py` reuses `#102` integration scheme; arXiv unreachable, sources confirmed via search summaries or memory (explicitly flagged).

---

## 4. Four-part exact-operator comparison matrix

### A. Independent convergences (`#102`/`#104` ↔ `#103` / `gravity#41` / `physics0#25` / Track A / Track B / Lean)

| # | Exact object / formula | `#102` / `#104` location | Our location | Verdict |
|---|---|---|---|---|
| A1 | Repaired auxiliary term `−Tr[HX]` eliminates `Tr X`; on shell `L_r = −Tr ln(I+X)`, `L_p = Tr X − Tr ln(I+X)`; `H⁻¹=I+X` | `#102 THEOREM.md:28-35`, `verify.py:75-97` | `#103 REPORT.md:23-42` Thm 1.1; Track A §1.1; `gravity#41 REPORT.md:13`; Lean `AuxiliaryAction.repaired_entry_zero`, `printed_trace_eq` | Exact match, independent derivations |
| A2 | `Λ(λ) = −λ/(1−βλ) − (2/β)ln(1−βλ)`; `Λ=0 ⇒ Ric=0` exact with `H=I`, Kerr exact, `κ₋ ≠ 0`, ring + CTC | `#102 THEOREM.md:39-76` Thm 1, Cor 1.1–1.3; `verify.py` | `#103 REPORT.md:80-82` Thm 1.6, `:116` Thm 1.13; Track A §1.2/§1.4; `gravity#41 REPORT.md:27-31,51` | Exact match (`#102` Cor 1.2 rigidity and explicit Kasner case add to it) |
| A3 | Lorentzian log domain: `det>0` insufficient, spectrum must avoid `(−∞,0]`; determinant-1 rotation path `I→−I` | `#102 THEOREM.md:34`, `verify.py:82-84,93-94` | `#103 REPORT.md:86-99` Thm 1.7–1.9; Track A §1.3; `gravity#41 REPORT.md:35-39`; Lean `Mat2.culver_negative`, `negOne_on_rotation_group` | Same theorem; `#102` uses weaker `diag(-1,-1,1,1)` control (see C5) |
| A4 | Odd-order inner root (`κ₋=0 ⇒ order ≥3`) + slow-rotation root shift `r₋(a)=r₀−a²Δ₂(r₀)/Δ₀′(r₀)+O(a⁴)` | `#102 THEOREM.md:96,106` + `#101` comment 8178194690 | `#103 REPORT.md:105-114` Thm 1.10–1.12; Track A §1.4; `gravity#41 REPORT.md:43-49`; Lean `root_shift_iff`, `inner_multiplicity_odd`, `degenerate_inner_ge_three` | Exact match; `#102` independent explicit triple-root example `(r−1)³(r−4)/(r²+4)` |
| A5 | Stationary vortex cannot be regular at inner horizon (synchronization `E=nħΩ₊`, flux argument) | `#102 THEOREM.md:108-131` Thm 3(a,b) | `#103 REPORT.md:166-172` Thm 2.1; Track A §2; Lean `winding_obstruction` | Independent convergence; `#102` Thm 3(a) Rácz–Wald proof is stronger (any metric theory) |
| A6 | Barnes–Rivers flat-space masses: 4×4 `m₂²=−2/β, m₀²=+1/β`; three-block `−6/(5β), +3/(5β)` | `#102 THEOREM.md:151-159`; `vacuum_modes.py:55-68` | `#103 REPORT.md:126-152` Thm 1.14; Track A §1.5; Track B §S0; `gravity#41 REPORT.md:59-74`; Lean `QuadraticInstability.three_block_masses`, `ricci_masses` | **Three+ independent methods** (direct variation, momentum-space 6×6 Hessian, 10-component `Fraction` Fourier Hessian + `P₀/P₂`); `#102` explicitly credits `#103` scalar mode |
| A7 | General weight formula `m₂²=−2c/[β(y+4u)]`, `m₀²=c/[β(3x+y+u)]`, opposite signs for nonnegative weights | `#102 vacuum_modes.py:66-67`; `#104 CONNECTIONS.md:169-173, B3` (8 triples) | `#103 REPORT.md:141-146`; Track B §S0; `gravity#41 REPORT.md:61-74`; Lean `pole_product_neg`, `nonneg_dichotomy` | **Third independent confirmation**; all credit Pereira/Gohar for physics (Law-4 N2) |
| A8 | Kerr 2-form block eigenvalues `2z, −z, −z` + conjugates, `z = M/(r−ia cosθ)³`, equatorial ring `r³=4βM` (double-sum) | `#102 THEOREM.md:137`; `#104 CONNECTIONS.md:159`, `check_connections.py:219-228` | `#103 REPORT.md:122`; `gravity#41 REPORT.md:57`; Track A §1.4 | Same exact object (normalization caveat C3/C7) |
| A9 | Entropy identity `H(Πμ)−H(μ)=D(μ‖Πμ)`, chain rule, defect bound `‖Rμ‖₁ ≤ √(2D(μ‖Πμ))`, Mori–Zwanzig identity | `#104 CONNECTIONS.md:224-232, §6.2` | `#103 REPORT.md:194-226` Thm 3.1–3.2; `physics0#25 REPORT.md:9-39`; Track A §3; Track B §M1; Lean `FiniteResolutionEquilibrium` (`coarse_gap`, `pythagoras`, `defect_telescope`, `mori_zwanzig`) | Exact match; `#104` sharpens the bound (see B4) |
| A10 | Winding `½` hydrodynamic solution, integer circulation as extra condition; GENERIC/gradient-flow no-cycle; squarefree entropy `(6/π²)ln2` | `#104 CONNECTIONS.md:254-258`, `§6.2` | `#103 REPORT.md:230-257` Thm 3.3–3.5; `physics0#25 REPORT.md:53-78`; Track A §3; Lean `gradient_flow_no_cycle`, `winding_invariant` | Exact match; `#104` correctly identifies Wallstrom |
| A11 | Driven ring current `1/3` (sum of 3 edges) = `3 × 1/9` (per edge) | `#104 CONNECTIONS.md:44` | `#103 REPORT.md:206,237`; `physics0#25 REPORT.md:29,62`; Track A §Layer 1 | Reconciled exactly; convention needs stated (C8) |

### B. New high-value territory in `#102`/`#104` NOT yet in `#103` (immediate why-peel targets)

Ranked by exact-operator value; each has zero path collision with `#103` if placed under `analysis/peel/` or `analysis/connections_audit/`.

| Rank | New exact object | Source | Why-peel assignment (Opus 5.6 pure math / Astra ML) |
|---|---|---|---|
| B1 | **Repaired spherical logarithmic wall + full written 6-step proof**: `f = 1 − (r²/β)(1−e^{−2βM/r³})`, `M_v → (κr₋/2W₋)(r₋²/β−1)`, `C^∞` extension to de Sitter `√β`, `R_VV = 2L(2a*)²w/r²` criterion `w ≥ cH^{−N}, P>N ⇒ no C²` | `#102 REPAIRED_WALL.md`, `REPAIRED_WALL_PROOF.md`, `verify_wall.py`, `inner_horizon.py` | **Opus 5.6**: attack Steps 1–3 (transition layer) and Step 5 (derivative bounds `∂_v^k λ = ∫μ(∂_v+B)^{k−1}B du`, polynomial × `e^{−cv}` induction); check Step 4 dominated convergence `I → ln[(r₋²−β)/(r_∞²−β)]`; verify `C^∞` vs `C^{k}` gap; identify Law-4 prior art (Bueno–Cano–Hennigar `2403.04827`, Ori/Bonanno `2010.04226,2507.03581`, Borissova `2611.04618`, Di Filippo–Kubizňák–Srinivasan `2604.27980`). **Astra**: reproduce `inner_horizon.py` + `regularity_ladder.py` at 2× resolution and independent RK4/implicit integrator; perturb flux exponents `P`, `β`, `Q²`. |
| B2 | **Rotation no-go Theorems 3.1–3.4**: `T = rh′`, `T′ ≥ 0 ⇒ f` strictly increasing; `(PQ′)′ = λSQ` ⇒ `Q ≥ cosh(c√λ)`; `h′−3hh″/h′` negative at large H; relabelling identity `(√(B/A)Zr⁴(A/r²)′)′ = −2√(A/B)𝒢^t_t` | `#102 ROTATION.md:69-172`, `verify_rotation.py` (15 checks) | **Opus 5.6**: independent derivation of Theorem 3.4 (highest-leverage, ~10 lines, theory-independent); check sign of `𝒢^t_t` against Takahashi–Soda `1008.1385` and Peng–Tao–Zhu–Cai `2611.06460`; test `(∗)` in non-polynomial 4D theories (the one remaining loophole per `#104` §8.1). **Astra**: independent numerical verification of `verify_rotation.py` dual-number Taylor engine and mode-growth factors `10^{5.2},10^{10.0},10^{19.3}`. |
| B3 | **Saturation exponent σ(H) master ladder**: `d ln T/d ln r = 1−3σ`, `M ~ v^{1/σ}`, `R_VV ~ v^{P+(2−3σ)/σ}`, exponential-tail bounded window `γ/κ < c/(1+c)` or `γ/κ > 2`, algebraic Hölder `1−s` | `#104 CONNECTIONS.md:60-141`, `check_connections.py` B7/B9, `regularity_ladder.py` | **Opus 5.6**: prove soft-wall law `M ~ v^{1/σ}` from `#102` Steps 0–4; derive `R_VV` exponent analytically; check exponential-tail predictions; assess Christodoulou SCC reading (§2.6). We independently re-derived both `M ~ v^{1/σ}` and `R_VV ~ v^{P+(2−3σ)/σ}` by exact algebra — they are correct. **Astra**: reproduce the 3 numerical tests at 2 resolutions and on non-last outgoing rays (all diverge from single ray/single resolution). |
| B4 | **Sharper coarse-graining bound**: `Rμ = πΦ(Π_∨μ−Πμ)`, `‖Rμ‖₁ ≤ √(2D(Π_∨μ‖Πμ))`; t-step refinement ↔ Kolmogorov–Sinai; quantum conditional-expectation version | `#104 CONNECTIONS.md:222-239`, `check_connections.py` B10a | **Opus 5.6**: formalize in Lean 4.36.0 (`FiniteResolutionEquilibrium.lean` already has `pythagoras`, `coarse_gap`, `defect_telescope`, `mori_zwanzig`); prove t-step statement and sharpness constant. **Astra**: direct ML bridge — test `D(Π_∨μ‖Πμ)` as a tightened projection-error diagnostics in M1/M3 Stage-2 ML bridge (Track B M1 uses KL(softmax true ∥ softmax decoded) and Pinsker). **Exact operator verified**: `πΦΠ_∨μ = πΦμ` and chain rule are exact. |
| B5 | **Second de Sitter vacuum `βλ*=0.715332` + hilltop instability**: `Λ(λ)` two-to-one, max `(2ln2−1)/β` at `βλ=1/2`, `m²=(1−2βλ)/β` (Ricci), `(1−2βR)/(3β)` (scalar), scalaron potential `(e^χ−1−χ)e^{−2χ}/(2β)` | `#104 CONNECTIONS.md:194-208`, `check_connections.py` B4 | **Opus 5.6**: check spin-2 mass `m₂²=−2(1−βλ)/β` (HAND), nonlinear endpoint of tachyonic branch, and `βλ*` root to higher precision; independent confirmation of lapse-constraint derivation. Answers `#102 THEOREM.md` §7 open item 1. |
| B6 | **`ψ` as Riemann 2-form eigenvalue + Kerr ring zero set**: `R^{θφ}_{θφ}=ψ`; repaired `βK=1−e^{−y}q(y)` inside full domain; `1−ρ₀³/(r−ia cosθ)³` winds once around equatorial ring | `#104 CONNECTIONS.md:143-163`, `check_connections.py` B1/B2/B8 | **Opus 5.6**: check `r⁻⁴` coefficient `2βM²/r⁴` against Thattarampilly–Zheng–Kakkat `2602.13694`; check Kerr domain exception surfaces; connect to `#103` §1.9 Lorentzian domain. |
| B7 | **Palatini form of 4×4 model**: `q = G̃/√det(G̃g⁻¹)`, `√−q q⁻¹ = √−g G̃⁻¹`, `X(I+X)⁻¹=cI ⇒ X=(c/(1−c))I` ⇒ GR with massless scalar + `Λ`, wall inert | `#104 CONNECTIONS.md:186-192`, `check_connections.py` B5 | **Opus 5.6**: derive full Palatini field equations for `m≠0` (explicitly open in `#104` §9) and check Born–Infeld–Einstein / Eddington-inspired prior art (Deser–Gibbons 1998, Bañados–Ferreira 2010). |
| B8 | **`g = 2` for every wall + charged threshold + point-particle spread criterion**: `Q⁶ > (2187/1024)βM⁴`, `R³>6βM`, `M<(6β)^{−1/4}≈0.64m_P`, `d ln T/d ln r = 1−σ(3−Q²/(2mr−Q²))` | `#102 PARTICLES.md`, `verify_particles.py` | **Opus 5.6**: verify first-order spin equations and uniqueness; check `g=1` scalar vs `g=2` Dirac claim; Dirac-fluid formulation (orda-aska's announced next step — avoid duplicating). **Astra**: exact-numerical check of threshold `2187/1024` and growth-rate limits `3.81→3.95`, `62.96→65.25`. |
| B9 | **Horndeski covariant tower coefficients** `G₂..G₅` for `W=1−2βX` and impossibility beyond order 2 on spheres | `#102 ROTATION.md:18-39`, `verify_rotation.py` | **Opus 5.6**: compare against Fernandes `2504.07692` and De Felice–Tsujikawa `2507.11803`; produce Lean-polynomial witness for planar sector. |

### C. Discrepancies, potential bugs, sign/factor issues, Law-4 prior-art gaps (exact file:line + equation)

| ID | File:line | Exact issue | Severity / disposition |
|---|---|---|---|
| C1 | `physics0#25 REPORT.md:9` | `H(Πμ) − H(μ) = D(Φμ ‖ Πμ) ≥ 0`, equality `Φμ=Πμ` — **wrong**. Correct identity is `H(Πμ)−H(μ) = D(μ‖Πμ)`, equality `μ=Πμ`; `H(ΠΦμ)−H(μ) = D(Φμ‖ΠΦμ)` is also true. Counterexample: `μ=(1,0,0,0)`, pairs blocks, Φ swaps 0↔2 ⇒ LHS `ln 2`, printed RHS `∞`. | **Confirmed real bug** in our PR (`#104 §1.1`, `check_connections.py` B10b, `orda-aska` comment 8180599070). Fix in next `physics0#25` commit. `#103 REPORT.md:196` and Track A §3.1 are correct. |
| C2 | `gravity#41 REPORT.md:15` | "The extra `Tr X` is twice the relative entropy of the Gaussian with covariance `Y = I + X` to the standard one, so it is nonnegative and vanishes exactly at `X = 0`." `Tr X` alone is **not** nonnegative; the full on-shell printed value `Tr X − Tr ln(I+X) = Tr Y − 4 − ln det Y` is the divergence. | **Confirmed real imprecision** in our PR (`#104 §1.2`, `#103 REPORT.md:44` Thm 1.3 correct). Fix in next `gravity#41` commit. |
| C3 | `#103 REPORT.md:122`; `gravity#41 REPORT.md:57`; vs `#102 THEOREM.md:137`, `#104 CONNECTIONS.md:151,159` | Kerr 2-form eigenvalues listed as `2z, −z, −z` (pair-sum) while `#103 REPORT.md:141-144` §1.5 and `verify_flat_space_instability.py` use full double-sum `V ↦ R_{mn}^{rs}V_{rs}` for which Kerr eigenvalues are `4z, −2z, −2z`. Pair-sum quadratic action gives `m₂² = −5/(2β)`, `m₀² = +10/(17β)` (`#102 vacuum_modes.py:62-64`), not `−6/(5β), +3/(5β)`. | **Confirmed normalization inconsistency** in `#103 §1.13`/`gravity#41 §4` flagged 3× by `orda-aska` (comments 8179828250, 8180420018, 8180599070). Conclusion "not real off equator" unaffected; fix by adding explicit normalization note + `4z,−2z,−2z` in §1.5 convention. |
| C4 | `#104 CONNECTIONS.md:45` vs `#103 REPORT.md:122` and Track A §1.9:140 | `#104`: "Both say positivity 'already fails' because the eigenvalues are not real. See section 3: the right condition is that no eigenvalue lies on `(−∞,0]`, and Kerr meets it except on surfaces of measure zero." `#103` states GfE's positivity requirement fails; Track A §1.9 already states the weaker correct Lorentzian domain `{Y : no eigenvalue in (−∞,0]}` and that GfE asks for more. | **Nuance, not a contradiction**: `#103` applies GfE's positivity rule; add cross-reference to Track A §1.9 and `#104` §3 to avoid implying Kerr violates the minimal domain everywhere. |
| C5 | `#102 THEOREM.md:34`; `verify.py:82-84,93-94` | Control named `control_det_positive_does_not_imply_log_domain` uses `two_neg = diag(−1,−1,1,1)` with `det=1`, `min eigenvalue < 0`. For a self-adjoint operator in Lorentzian signature with metric `diag(−1,1,1,1)`, `diag(−1,−1,1,1)` **does** have a real logarithm (rotation `π[[0,1],[−1,0]]` in the `(t,x)` block). Culver's criterion requires *distinct* negative eigenvalues (`diag(−1,−2,1,1)`, our `#103 REPORT.md:86` Thm 1.7 / Lean `Mat2.culver_negative`). | **Label overstatement** (the intended claim "det>0 does not give positive spectrum / analytic log branch at I" is correct). Recommend renaming control to `det_positive_does_not_imply_positive_spectrum` or using `diag(−1,−2,1,1)`; no numerical failure. |
| C6 | `#102 THEOREM.md:151-159`; `vacuum_modes.py:1-12` | Credits Pereira for `−6/(5β)` and `#103` for scalar mode, but **does not explicitly cite Stelle (1977, 1978), Barnes (1965), Rivers (1964), or Gohar (arXiv:2610.19106)** for the quadratic pole structure / confirmation. `#104 CONNECTIONS.md:173` credits Pereira/Gohar via `#103`, and §9 line 308 mentions "Stelle (1977) on quadratic gravity" from memory, not main text. | **Law-4 prior-art honesty gap** relative to `PRIOR_ART_BIANC_STABILITY.md` (N0 for Stelle/Barnes/Rivers; N2 for Pereira + Gohar). Not a novelty claim (`#102` says "no novelty is claimed"), but full attribution should be requested. Our `#103`, `gravity#41`, `physics0#25` already comply. |
| C7 | `#104 CONNECTIONS.md:159` vs `check_connections.py:219` | `CONNECTIONS.md` uses pair-sum `ρ₀³ = 2βM`; `check_connections.py:219` comment says `rho0^3 = 4 beta M` (double-sum, `#103` §1.5 / Track A §1.4). The symbolic check B8 is normalisation-independent, but the comment does not state which convention it uses. | **Minor documentation mismatch**; add normalisation tag in B8 comment. |
| C8 | `#103 REPORT.md:237` vs `physics0#25 REPORT.md:62` vs `#104 CONNECTIONS.md:44` | Driven-ring current `1/3` (`#103`) vs `1/9` (`physics0#25`). Both correct: `1/9` per edge, `3 × 1/9 = 1/3` total over 3 edges (flows `2/9` forward / `1/9` backward per `#103 REPORT.md:206`). | **Convention ambiguity**; state in both PRs. |
| C9 | `#102 REPAIRED_WALL_PROOF.md:29`; `REPAIRED_WALL.md:81`; `inner_horizon.py:12-14,109-111` | Hypothesis (D) requires ray starting "just outside the inner horizon, in the trapped region"; original reported ray started at `r=0.7188 < r₋=0.7387` (`#104 §1.6`, `CONNECTIONS.md:47`). | **Already fixed** in `23d10fd`: second ray trapped from start checked (`0.9945, 0.9999, 0.9999`), text explicitly flags original ray. |
| C10 | `#104 CONNECTIONS.md:279-285`; `regularity_ladder.py:85,135-138` | §2.3–2.5 numerics at one parameter set (`M=1, β=0.5`, `P=4`), one resolution (`dx=0.05`), on the last outgoing ray only; §2.4 exponential tails violate `#102` hypothesis (B); §2.5 charge added by analogy with `#102` GR run. | **Stated limitation** (HAND/COMPUTED, not theorem). Independent resolution/ray sweep is top Astra task. |
| C11 | `#102 ROTATION.md:125-137` | Theorem 3.4 `𝒢^{ab}` sign convention: `(√(B/A)Zr⁴(A/r²)′)′ = −2√(A/B)𝒢^t_t`; `𝒢^t_t < 0` ⇒ growth, with `S̃ = r²√(A/B)|𝒢^t_t|/|A| > 0` in `(P A_t′)′ = λS̃ A_t`. Uses `t → t+vφ` relabelling with `λ=-2` axis-singular mode `S=1/sin²ϑ`. | **High-value audit target, no error found** by `#104` hand check. Verify mixed-vs-raised index sign against `verify_wall.py:116-117` and Takahashi–Soda `1008.1385`; compare to Peng–Tao–Zhu–Cai `2611.06460`. |
| C12 | `#102 PARTICLES.md:13,47` | Scalar Madelung wave has `g=1` (HAND), while black holes with any wall have `g=2` (PROVED), matching electron `g≈2`. Matter field must be spinor; not derived. | **Physical mismatch / open**, not a bug. Avoid duplicating orda-aska's announced Dirac-fluid work. |
| C13 | `#104 CONNECTIONS.md:196-208` | Second vacuum `βλ*=0.715332`, `W=0.2847I` is a **hilltop** (`m²<0`), not a de Sitter core; spin-2 `m₂²=−2(1−βλ)/β` on it is HAND. | Correctly flagged by `#104`; do not cite as a healthy core. |
| C14 | `#102 verify_rotation.py:489` | `THEORIES["log"]`: `ψ = 2(1 − e^{−x/2})`, `w=e^{−x/2}` with `x=2M/r³` ⇒ `β=1/2`, consistent with `h=−ln(1−βψ)/β` and `W=e^{−βH}=e^{−x/2}`. `#102 REPAIRED_WALL.md` uses `β=0.5`, `y=βH`. | **Consistent**; recorded to rule out factor-of-2 suspicion. |
| C15 | `#104 CONNECTIONS.md:120` & `PARTICLES.md:80` (independently re-derived here) | `d ln T/d ln r = 1 − σ(3 − Q²/(2mr − Q²))` with `T=r/w(H)`, `H=2m/r³−Q²/r⁴`. Exact: `d ln H/d ln r = (−6mr+4Q²)/(2mr−Q²)`, so `1+σ·dlnH/dlnr = 1−σ(6mr−4Q²)/(2mr−Q²) = 1−σ(3−Q²/(2mr−Q²))`. `R_VV ~ v^{P+(2−3σ)/σ}` from `a ~ F/F₀ ~ v^{P+(1−σ)/σ}`, `w ~ M^{−σ}`. | **Verified exact by us**; no bug. |

### D. Path-collision & collaboration check; concrete next update plan for `#103`

**Exact path sets** (computed programmatically in `path_collision.py`): 48 distinct paths, **0 collisions across all 6 pairwise combinations** of `#101`, `#102`, `#103`, `#104`:
- `#101`: 2 files at `studies/entropic-madelung-equilibrium/{README.md, sources/2026-12-29-google-ai-mode.md}`
- `#102`: 13 files at `.github/workflows/verify-entropic-madelung-equilibrium.yml` + `studies/entropic-madelung-equilibrium/` root (`.md`, `.py`, `CERT.json`)
- `#103`: 30 files exclusively under `studies/entropic-madelung-equilibrium/analysis/`
- `#104`: 3 files exclusively under `studies/entropic-madelung-equilibrium/connections/`

**CI-glob interaction (non-collision risk):** `#102`'s workflow triggers on `studies/entropic-madelung-equilibrium/**`, so once `#102` merges, its PR workflow will also trigger on future `#103` commits touching `analysis/`. The workflow only executes `#102`'s six root-level scripts, so our `analysis/` files do not interfere; conversely `#104`'s scripts are not in CI and will not be exercised by `#102`'s workflow.

**Commit #4 plan for `#103` — zero-collision, maximum-value, in order:**
1. **Fix the two confirmed in-PR bugs first** (small, high trust): in `physics0#25` `REPORT.md:9` replace `D(Φμ‖Πμ)` with `D(μ‖Πμ)` and equality `Φμ=Πμ` → `μ=Πμ`; in `gravity#41` `REPORT.md:15` attribute "twice the relative entropy" to `Tr X − Tr ln(I+X)`. Add the driven-ring current convention note (`1/9` per edge, `1/3` total) in `#103 REPORT.md:237` and `physics0#25 REPORT.md:62`.
2. **Normalization note in `#103 REPORT.md:122` + `gravity#41 REPORT.md:57`**: explicitly state pair-sum `(2z,−z,−z)` vs §1.5 double-sum `(4z,−2z,−2z)`; add `#104` §3 domain nuance (`no eigenvalue in (−∞,0]` vs GfE positivity) citing Track A §1.9. This closes all three of `orda-aska`'s review flags without touching his paths.
3. **Ship Commit #3 Lean 4.36.0 package as the collaboration anchor**: it is already at `#103` (`59ac112`, 153 main + 162 witness = 315 theorems, 0 `sorryAx`, 0 custom axioms, 87 `[]`, `lake build --wfail` + `leanchecker --fresh` + I3 claims-lock PASS). Propose exact Lean targets mirroring `#102`/`#104`: (i) `#104` §6.1 `Rμ = πΦ(Π_∨μ − Πμ)` and `‖Rμ‖₁ ≤ √(2D(Π_∨μ‖Πμ))` + Bregman chain rule (fits existing `FiniteResolutionEquilibrium.lean`); (ii) `#104` B9a `d ln T/d ln r = 1−3σ` as algebraic polynomial identity on `w(H)`; (iii) `#102 ROTATION.md` Thm 3.1 `T′ ≥ 0 ⇒ f′ > 0` and Thm 3.3 `d ln h′/d ln H ≤ 1/3 ⇒ ψ` unbounded, as ordered-field statements in `RotatingHorizon.lean` / new `SaturationExponent.lean`. All under `analysis/lean4/` → zero collision.
4. **Add `analysis/PEEL_PR102_PR104.md` + `analysis/verify_peel_pr102_pr104.py`** (new files, zero collision): pure-math independently verified operators from B1–B9 with exact `Fraction`/`sympy` checks, specifically: (a) `Λ(λ)` second root `βλ*=0.715332` and `m²` signs; (b) `d ln T/d ln r = 1−3σ`, charged `1−σ(3−Q²/(2mr−Q²))`, `M ~ v^{1/σ}`, `R_VV ~ v^{P+(2−3σ)/σ}`; (c) `βK = 1−e^{−y}q(y)` and Kerr ring zero set; (d) refined coarse-graining bound; (e) independent sign audit of Theorem 3.4 `(‡)` with explicit index conventions. Keep Law-4 attribution (Stelle 1977/78, Pereira `2607.18518`, Gohar `2610.19106`, plus `#102`/`#104` citations for the spherical wall and rotation no-go) and no priority claim.
5. **M1/M3 Stage-2 ML bridge (Astra)** as `analysis/ml_bridge/` (zero collision): use `#104`'s refined divergence `D(Π_∨μ‖Πμ)` as a tightened projection-error diagnostic for Track B M1 (H64 LUT + MZ-1/MZ-2, 718/720 primary passes) and M3 deferred Qwen2.5-1.5B prefill experiment; explicitly note `#104`'s `0.45` mean ratio is finite-state 300-case evidence, not a universal constant.
6. **Response notes to post only when authorized** (we do NOT post): on `#102` — request explicit Stelle/Gohar citation and Culver control rename; on `#104` — confirm physics0#25/gravity#41 fixes are in flight, offer Lean 4.36.0 formalization of `Rμ = πΦ(Π_∨μ−Πμ)` and `d ln T/d ln r = 1−3σ`, and coordinate to avoid duplicating orda-aska's Dirac-fluid work.

---

## 5. SOP-19 domain-stripped interposition (bare operators only)

Command run exactly as specified with `--title "Foundation-0/continuum PR #102 update + PR #104"` and `--json` on `stripped_operators.txt` (3,543 bytes of pure operator primitives, all domain vocabulary stripped: no "black hole", "gravity", "Madelung", "Kerr", "entropic", "Bianconi", "Horndeski", "Cauchy", "de Sitter", "GfE", "Pereira", "Stelle", etc.). Result saved at `sop19_interpose_hits.json`.

**Primary result: `pillars_hit = 1 / 7`, `law5_guard = TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`.**
- HIT `pure_math_formal`, score 1, primitive `spectral_inertia_duality` (term `self-adjoint`), archive nodes `track-s204-gemma4-farkas`, `track-s21h-point-charges-lean-compiler`, `track-s21d-point-charges-n7-n8-frontier`, `track-s105-dual-chow-matroid-tomography`.
- 6 pillars MISS (`architecture_silicon`, `bio_connectome`, `historical_heritage`, `optimization_quantization`, `physical_engineering`, `verification_swarm`), `required_action = CONFIRM_NA_OR_CHECK_DEEPER_PRIMITIVE`.
- RAG top hits (`EXACT_OPERATOR_VERIFIED`): `Foundation-0/ramanujan` (`ppr 1169/200000`, `rrf 2/17`), `track-s85-mesh-transformations-unlock` (`333/62500`, `1/9`), `track-s208-cmhc-kashi-crt` (`4147/1000000`, `4/41`), `track-s82-vpvnp-cross-field-propagation` (`1023/250000`, `4/43`), `track-s76-circular-pc-loop-schur-holonomy` (`1971/500000`, `4/45`), `track-s176-vixhal-math-stage1`, `track-s226-ddlog-zset-mean-lean`, `track-s228-hexagon-echelon-lean`.

**Genuine Law-5 exact-operator cross-pillar seams (no vocabulary smuggling):**
1. **`spectral_inertia_duality` (pure_math_formal) — REAL seam.** The indefinite self-adjoint spectrum / Krein-inertia / determinant-one rotation path (`I → −I`, Culver distinct-negative-eigenvalue criterion, `Tr Y − 2 − ln det Y = 2cos p − 2 ≤ 0`) in `#102 THEOREM.md:34`, `#104 CONNECTIONS.md:200-218`, and our `#103` Thm 1.7–1.9 / Lean `AuxiliaryAction` is the *same exact operator* as `Track S76` (Krein inertia & loop-Schur metric tensor) and `Track S21d/S21h` (Sylvester inertia certification). Action: `AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION` — compare the Lorentzian log-domain condition `{no eigenvalue in (−∞,0]}` with S76's Krein-inertia obstruction.
2. **KL divergence / Pinsker / conditional-expectation projection — REAL operator seam, not a pillar claim.** `#104 §6.1` `‖Rμ‖₁ ≤ √(2D(Π_∨μ‖Πμ))` uses the exact same `(D, Pinsker, projection)` triple as Track B M1 (`KL(softmax true y ∥ softmax decoded y)`, `P=sπ`, Pinsker bound in `ASTRA_LPI421_TRACK_B_REPORT.md` §M1 "Finite laws and a sharp bound") and our `#103` Thm 3.1 / Lean `coarse_gap`. A sensitivity pass (`sop19_interpose_sensitivity.json`) that named these operators explicitly hit `verification_swarm` (`reward_hacking_robustness_stability` via `kl divergence`) and `architecture_silicon` (`recurrent_loop_state_transport` via `contraction`, `fixed point`) and `optimization_quantization` (via `asymptotic`) — **these extra pillar hits are keyword coincidences, not genuine Law-5 cross-pillar seams**; they are reported here only to document that no vocabulary smuggling was used to manufacture cross-pillar hits.
3. **No genuine seam to bio_connectome, historical_heritage, or physical_engineering** was found from the bare operators; RAG hits above are generic `EXACT_OPERATOR_VERIFIED` retrieval candidates and are not asserted as `#102`/`#104` operator matches.

---

## 6. Cleanup and disk headroom

- `tmp_repos/`: **never created** (no branch clone was required); confirmed absent with `ls -la tmp_repos` → `No such file or directory`.
- Raw T⁰ evidence retained directly in `peer_pr_excavation/raw/` and `peer_pr_excavation/heads/` (16 full files, ~200 KiB; negligible disk impact).
- `df -h /home`:
```
Filesystem        Size  Used Avail Use% Mounted on
/dev/mapper/root  952G  918G   26G  98% /home
```
No GPU workloads, no `lake build`, no Lean execution, no GitHub comments, and no commits/pushes were performed.

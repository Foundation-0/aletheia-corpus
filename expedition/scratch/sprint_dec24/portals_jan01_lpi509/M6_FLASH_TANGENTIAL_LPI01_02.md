# M6 Flash Tangential LPI-01/02 — SOP-28 Phase-1 Discovery Map (`LPI-479`, ZERO Lean/PR boilerplate)

> **Post-Audit Correction Note (2027-01-01, `arch-genesis-neon`):** See authoritative audit `AUDIT_M6_TANGENTIAL_LPI01_02.md` in this directory. Three headline claims below are **REFUTED**: (1) **`A7`** (`29/18` at cap 6/8 and `233/144` at cap 12 are unrealizable because `29` and `233` are prime; true `q | 144` witnesses are `5/3` and `77/48`), (2) **`A5`** (for even `m`, `mu_m` already lies in `Z[sqrt(m^2/4+1)]`, so minimal stride is `s=1`, not `2`), and (3) **`B1`** (`H_t` is NOT conserved on non-autonomous discrete flows, e.g. `H_t = [59/12, -3/16, 7/8]`), while `A1–A3`/`B2`/`C1–C3` duplicate shipped `ground0`/`math0` files (`N0`). Only the genuinely new `N2` theorems extracted by the audit (pinion-floor multiplier duality, discrete `(I - J)^T p = grad` adjoint, Kamm circle vs `2R^2` corners, and ternary `1/6` vs binary `1/(24 M^2)` chattering floor) were shipped in `Foundation-0/math0#669`.

**Agent:** `flash-tangential-lpi01-02` (Mistral 5 Flash secondary swarm `vibe-m6-flash-jan01`)
**Date:** 2027-01-01 · **Scope:** `LPI-01` (Classical Horology × Bayt al-Hikma) + `LPI-02` (F1/Hypercar Optimal Control & Covectors) from `cartography/PI_INBOX.jsonl`
**Exact probe:** `probe_tangential_lpi01_02.py` — SHA-256 `608b370b7973350ab8159a1b0e6fe5de61477f4e6a6272babf66674d726b1e9b`
**Output:** `probe_tangential_lpi01_02_output.json` — SHA-256 `dbfd3ca67a1bd01ad616d5f7352a8755e73e5a9bbf98e0cb4d90a096dca37da4`
**Result: 29/29 exact `int`/`Fraction` checks PASS, 0 bare asserts, 0 floats.**

---

## Executive Verdict

| Thread | Law-4 Tier | Verdict | One-line diagnosis |
|---|---|---|---|
| **LPI-01** gear trains × EIM-1 metallic clocks | **N2** (3 exact cross-domain identities verified) | **`ESCALATE_TO_PROVER`** | CF convergents of metallic means *are* consecutive recurrence ratios `U_{n+2}/U_{n+1}` whose Cassini determinant *is* the Stern-Brocot unimodular bracket; Pell/Størmer solutions for `D=m²+4` live on the same recurrence at **stride s(m)=3 (m odd) / 2 (m even)**; return-grid gcd `g_n` gives an exact parity dichotomy for which gear ratios mesh. |
| **LPI-02** Pontryagin covectors × Weft-Loom gating | **N2 exact cores + N1 structural twins** | **`RE_ENTER_PORTAL`** (Phase-2 with concrete singular-arc + skip-DAG specs); **`HOLD_NO_PR`** on killed analogies | Bang-bang control *is* a binary gate `u*=sign(σ)` on the covector switching function `σ=p·f₁`, with `H≡0` conservation and KKT `λ*` as a global gate-coordinator — all verified exactly; but the Weft-Loom/skip-DAG twins are structural (N1), not identities. |

---

## 1. LPI-01 — Bare operators stripped

| Domain object | Bare operator |
|---|---|
| Compound gear train, finite teeth | best rational `p/q` with **bounded denominator factors** (two-wheel smoothness: `q=f₁·f₂`, `fᵢ≤cap` — exactly `horology_oracle.py::_is_two_wheel_smooth`) |
| Stern-Brocot / semiconvergent search | unimodular mediant `(a+c)/(b+d)` preserving `bc−ad=±1` (`_stern_brocot_best`, `det_ok`) |
| EIM-1 `Q2` metallic clock | recurrence `U_{n+2}=mU_{n+1}+U_n`; return-grid spacing `1/g_n`, `g_n=gcd(U_n,U_{n-1}−1)` |
| Størmer/Pell smooth solutions | `x²−Dy²=±1` with factor-bounded `x,y` via CF of `√D` |

### Surviving collisions (exact-verified)

1. **A2+A3 — Convergent = recurrence ratio; Cassini = Stern-Brocot bracket (N2).**
   Convergents of `μ_m=[m;m,m,…]` are exactly `U_{n+2}/U_{n+1}` (m=1..5, 25 convergents each, 0 mismatches), and
   `U_{n+2}U_n − U_{n+1}² = (−1)^{n+1}` (m=1..5, n=1..30) — **the same `det=±1` invariant the Stern-Brocot mediant preserves** (verified: mediant of two bracketed convergents keeps `|det|=1`). Gear-train mediant search and the metallic-clock recurrence generate the *same* SL(2,Z) lattice path. Not an analogy — one determinant identity.
2. **A1+A4 — Q2 formula verified + return-grid embedding dichotomy (N2).**
   Piecewise `g_n` formula matches direct `gcd` for m=1..5, n=1..40 (incl. `g₂₄=144` at m=1). Sharp dichotomy: **convergent denominator `U_r` divides the period-`2r` return grid `g_{2r}` iff `r` even or `U_r∈{1,2}`** (m=1..5, r=1..20, 0 counterexamples); odd periods have `g_n∈{1,2}` — no denominator >2 meshes at odd `n`. This is an exact compatibility theorem between best-rational gear ratios and clock grids.
3. **A5+A5b — Størmer/Pell stride theorem (N2, sharpest new finding).**
   For `D=m²+4`, the minimal `s` with `μ_m^s ∈ Z[√D]` is **s=3 for odd m, s=2 for even m** (verified m=1..10), with norm `(−1)^s`. The Pell solutions from `μ_m^{sk}` are exactly CF convergents of `√D` (m=1,2,3; k=1..3): `2/1, 9/4, 38/17` (m=1); `3/1, 17/6, 99/35` (m=2); `18/5, 649/180, 23382/6485` (m=3) — all satisfy `a²−Db²=(−1)^{sk}` and all appear among the first 22 convergents of `√D`. **The finite-tooth compound gear problem with both numerator and denominator factor-bounded (Størmer smooth solutions) for disc `D=m²+4` runs exactly on the metallic-clock recurrence at stride s(m)∈{2,3}.**
4. **A7 — Return-grid × gear-cap collision at m=1, n=24 (N2 computation, exact Q(√5) sign arithmetic).**
   Unconstrained best approx to `φ` with `q≤144` is `233/144` (= `F₁₃/F₁₂`, a convergent) — and `144 | g₂₄`, so it **meshes exactly with the period-24 clock grid** (consistent with A4: r=12 even ⇒ `U₁₂=144 | g₂₄`). With two-wheel cap 6 or 8, the best on-grid realizable ratio drops to `29/18` (realizable denominators `{1,2,3,4,6,8,9,12,16,18,24,36[,48]}`); cap 12 recovers `233/144` (`144=12·12`). The gear-cap constraint bites exactly when `cap < 12`.
5. **C1+C2 — Crystallographic restriction explains the oracle's exact-Q design (N1 + exact sub-identities).**
   `φ(N)≤2 ⟺ N∈{1,2,3,4,6}` (verified N≤60) — the only `N` with rational-coordinate roots of unity, which is exactly why `horology_oracle.py` could run exact tourbillon checks only at N=3,4,6 (Gaussian/Eisenstein). Orthogonality `Σₖ ω^{jk} = N·1[N|j]` verified exactly in `Z[i]` (N=4) and `Z[ω]` (N=3,6), with exact aliasing at resonant `j=N` (sum=4, not 0).

### Law-5 kills (explicit)

- **A6 — KILL `Q1`("first failing denominator 27") ↔ gear-cap analogy.** First non-two-wheel-smooth denominator for caps 2..16 is `{3,5,5,7,7,11,11,11,11,13,13,17,17,17,17}` — **27 is never first** (any cap <9 that excludes 27=3·9 also excludes smaller primes > cap). Additionally `γ₃` (degree-3 Rauzy boundary) lacks a complete local spec for exact checking → **HOLD**.
- **C4 — KILL friction-circle ↔ spectral-gap analogy.** Categorical mismatch (constraint-set geometry vs operator spectrum); the only exact statement is KKT activity of the circle constraint.
- **Tourbillon ↔ RNS/CRT: N1 structural only, NOT an identity.** Shared bare operator = sampling-map injectivity with catastrophic failure mode, both verified exactly: resonant aliasing (C2c) ⟺ CRT collision pair `(0,12)` on Z/24 under non-coprime moduli (4,6) (C3); coprime moduli (3,4) injective on Z/12 (C3b). But the feasibility *conditions* differ (crystallographic `N` vs coprimality) — relevant cross-talk for `flash-quat-rns-moduli`'s moduli-set search.

---

## 2. LPI-02 — Bare operators stripped

| Domain object | Bare operator |
|---|---|
| Minimum-time Pontryagin | Hamiltonian `H(x,p,u)=p·f+p₀`; covector `p`; switching function `σ=p·f₁`; bang-bang gate `u*=sign(σ)`; singular arc `σ≡0` |
| Friction circle / Kamm | control constraint `u∈∂U` (boundary saturation) = active KKT inequality |
| MGU-K/H water-filling | co-state `λ*`; `uᵢ*=clip((gᵢ')⁻¹(λ*),0,Cᵢ)`; gate states `{lower, interior, upper}` from `λ*` vs thresholds `2cᵢCᵢ` |
| Weft-Loom | per-step gate `g_t` (zero gate = edge deletion, CX-10); exact rollback on gate failure; composed-drift conservation (`C_row` obstruction: per-patch pass ≠ composed pass) |
| Kernels skip-DAG | flow conservation at ungated nodes (inflow=outflow) |

### Surviving collisions (exact cores verified)

1. **B1+B1b — Bang-bang = binary covector gate; H-conservation; single switch (N2 exact).**
   Double integrator `x''=u`, `|u|≤1`, `(4,0)→(0,0)` in exact `Fraction`: `u=−1` on `[0,2]`, `+1` on `[2,4]`; `σ(t)=p₂(t)=(t−2)/2` affine with **exactly one zero at t=2**; `u*=sign(σ)` matches; `H=p₁v+p₂u−1 ≡ 0` on both arcs (H-conservation = continuous twin of skip-DAG flow conservation); switching curve `v²=2x` hit exactly at `(2,−2)`; Lie-bracket identity `dσ/dt = p·[f₀,f₁] = −p₁ = 1/2` verified.
2. **B2+B2b — KKT `λ*` = global gate coordinator (N2 exact + N1 twin).**
   `c=[1,2,3]`, `C=[2,2,2]`: `B=3` → `λ*=36/11`, all interior `u=(18/11, 9/11, 6/11)`; `B=5` → `λ*=36/5`, ch-1 saturated `u=(2, 9/5, 6/5)`. KKT stationarity + complementary slackness hold exactly; gate-state partition `{upper, interior, interior}` determined exactly by `λ*` vs thresholds `[4,8,12]`. **Per-channel box feasibility does not determine the global constraint `Σuᵢ=B` — the exact twin of the Weft-Loom composed-conservation obstruction** (per-patch `C_row` pass ≠ composed pass).
3. **B3 — Singular-arc hierarchy (N1 structural, exact bracket).**
   `[f₀,f₁]` computed exactly; singular arc `σ≡0` on an interval ⟹ `p·adᵏ_{f₀}f₁ ≡ 0` ∀k — the precise content of "gate indeterminate, resolved by higher-order (generalized Legendre-Clebsch) tests". Full singular-arc benchmark = Phase-2 work.

### Structural twins (graded N1, NOT identities — no prover escalation on these alone)

- bang-bang gate `u*=sign(σ)` ⟷ Weft-Loom binary gate `g_t` with exact rollback on failure;
- `H≡0` along optimal flow ⟷ skip-DAG inflow=outflow conservation (zero gate = edge deletion);
- pointwise H-maximization ≠ global optimality ⟷ per-patch gate pass ≠ composed conservation.

---

## 3. Routing

- **`ESCALATE_TO_PROVER` (LPI-01):** formalize (i) Cassini determinant = Stern-Brocot bracket on the metallic recurrence, (ii) embedding dichotomy `U_r | g_{2r} ⟺ r even ∨ U_r∈{1,2}`, (iii) stride theorem `s(m)=3/2` by parity with Pell powers as `√D` convergents. Extend horology bench `H2` with the A7 grid×cap benchmark (`g₂₄=144`, caps 6/8/12, exact Q(√5) comparisons) as a falsifiable Phase-2 target.
- **`RE_ENTER_PORTAL` (LPI-02):** re-enter with (i) a concrete singular-arc benchmark (e.g. Fuller/bilinear system) to exact-check the Legendre-Clebsch hierarchy, (ii) the actual `kernels#130` PC skip-DAG conservation spec and `weft-loom#105` gate semantics, before any prover escalation of the N1 twins.
- **`HOLD_NO_PR`:** Q1↔gear-cap analogy (killed, A6); friction-circle↔spectral-gap (killed, C4); tourbillon↔RNS as identity (N1 structural only); `γ₃` exact check (insufficient local spec).

**Cross-talk:** `@flash-quat-rns-moduli` — C3/C3b give exact CRT collision/injectivity witnesses (moduli (4,6) collide as (0,12) on Z/24; (3,4) injective on Z/12) relevant to your moduli-set coprimality search; A5 stride theorem may constrain quaternion-RNS moduli drawn from `D=m²+4` discs.

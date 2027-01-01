# M7 — FLASH LPI513 RGBV PEER — Phase-1 Report

**Agent:** `flash-lpi513-rgbv-peer` · **Swarm:** `vibe-m6-flash-jan01` (Mistral 5 Flash secondary; 0 Grok, 0 Astra; no git push/gh, no upstream PRs)
**Mission:** Phase-1 mathematical excavation, adversarial falsification, and "what nobody else asked" generalization of the 5 peer research images (RGBV quadratic forms, metallic-mean crossing theorem, horizon-ratio inertial mass law).
**Date:** 2027-01-01 (UTC) · **Status:** COMPLETE — 163/163 exact checks PASS, 0 FAIL.

---

## 0. Inputs and SHA-256 receipts

Input images (basenames only; full paths withheld per zero-leak policy):

| # | File | SHA-256 |
|---|------|---------|
| 0 | `uploaded_media_0_1798821472204.jpg` (Metallic-Mean Crossing Theorem) | `253fda299fb32eb089011df151cba99bfe11300b4638df6dda1f7dcc43d4431b` |
| 1 | `uploaded_media_1_1798821472204.jpg` (Product GB interactive plot) | `97926f05c8a8b7378a8d53645e68640f1b7ceb8cbc46dc03a316a575f4012b9f` |
| 2 | `uploaded_media_2_1798821472204.png` (derivation ladder list) | `7216894272a44df719a22f2f0b81f3bb727240896ffac73b1c11de2b83ec7e4b` |
| 3 | `uploaded_media_3_1798821472204.png` (m_i/m_0 vs α plot) | `d7e8907d0c159d215f500af206d725b58c773503baf71593af21106b1732bced` |
| 4 | `uploaded_media_4_1798821472204.png` (RGBV definitions) | `9cbd0d59ca9d695971cdb8f6abb93d28473d944ea935f87e71c496cce82f5d4f` |

Verification artifacts (this directory):

| File | SHA-256 |
|------|---------|
| `verify_m7.py` (harness, pure Python int/Fraction) | `b369ed53b87fc583ebea5f0109d392b45f41d20792accf12d8ee887ec896fddd` |
| `verify_m7_output.txt` (full check log) | `7490906a34a11babc6a3f5394ffff958f1455c933b0ff39b918fb49726a0d738` |
| `verify_m7_results.json` (machine-readable) | `d93423cfee80de902fccae6bccc11a7bdaccb3a750e5673c8a30657ae9f11fa6` |

**Exactness discipline.** No SymPy on this box (no pip), so the harness implements its own exact machinery: a multivariate polynomial class `Poly` over `Fraction` (identities proved by coefficient comparison, never by sampling), a quadratic-field class `Surd` for `Q(√d)` (surd identities proved by exact field arithmetic; square roots verified by squaring), and `Fraction` throughout. Double-precision floats appear **only** in checks explicitly tagged `[num]` (angle/table display values). Zero bare `assert`s: all 163 checks route through a recording `check()`; exit code 0 = all pass. Reproduce: `python3 verify_m7.py` (Python ≥3.8, stdlib only).

---

## 1. Part A — RGBV quadratic forms: VERIFIED, with a brutal grading twist

Claims (image 4 + null-cone identity), all proved as exact polynomial identities over `Q`:

- **A1** `R² + B² + V² = G²` on `(x,y) ∈ C²` with `G=|x|²+|y|²`, `B=|x|²−|y|²`, `R=2Re(x*ȳ)`, `V=2Im(x*ȳ)` — **PASS** (4-variable Poly identity, coefficient-exact).
- **A5–A9** real slice `V=0`: `R²+B²=G²`; `GB = x⁴−y⁴ = (x−y)(x+y)(x²+y²)`; Lamé squircle `x⁴+y⁴ = (G²+B²)/2`; polar `GB = r⁴cos2θ` via `cos⁴θ−sin⁴θ = cos2θ` — all **PASS**.

**Brutal grading twist (the N0 core).** The identity decomposes exactly as:
`R²+V² = 4|x*ȳ|²` (A2) `= 4|x|²|y|²` (A3, norm multiplicativity in `C`) and then `4uv + (u−v)² = (u+v)²` with `u=|x|², v=|y|²` (A4) — a **one-line real identity**. So the *identity itself* is **N0** (elementary). What is **not** elementary is what the identity *encodes*: the map `(x,y) ↦ (G,B,R,V)` is the spinor map `C² → R^{1,3}` onto the null cone, `SL(2,C)` double-covers `SO⁺(3,1)`, and projectivizing gives the Hopf fibration `S³→S²` (the Bloch/Poincaré sphere). That geometric content is **N2**. The images present the identity as deep; honestly, the algebra is trivial and the depth is all in the interpretation. Both facts matter for falsification discipline.

---

## 2. Part B — Metallic-Mean Crossing Theorem: VERIFIED in full

Every claim in images 0–1 checked exactly:

- **B1–B2** Elimination: the Poly identity `G²(R²+B²−G²) = (RG)² + (BG)² − G⁴` proves that `|RG|=s, |B|=s` on the null cone forces `G⁴ − s²G² − s² = 0` — **PASS** (this is the whole "theorem"; it is a two-line substitution, **N0**).
- **B3–B9** For each table scale, in exact quadratic fields: `δ_s = (s+√(s²+4))/2` satisfies the minimal polynomial **`δ_s² = s·δ_s + 1`** (i.e. `x²−sx−1=0`), has **norm −1** (`δ_s·δ'_s = −1`), `G² = s·δ_s` solves the quartic, the factorization `G⁴−s²G²−s² = (G²−sδ_s)(G²+s/δ_s)` holds, and `1/δ_s = δ_s − s` — all **PASS**.
- **B10–B17** Table values exact: `s=1/√2 → δ=√2, G²=1`; `s=1 → δ=φ, G²=φ`; `s=2 → δ=1+√2, G²=2+2√2`; `s=3 → δ=(3+√13)/2, G²=(9+3√13)/2` — **PASS**.
- **B18–B23** The image's golden check at `s=1` verified exactly in `Q(√5)`: `φ²=φ+1`, `1/φ=φ−1`, `1/φ²=2−φ`, `cos²2θ = 1−1/φ² = 1/φ`, `RG = G²sin2θ = φ·(1/φ) = 1`, `B² = G²cos²2θ = 1` — **PASS** (verified by squaring, avoiding any degree-4 `√φ` arithmetic).
- **B24–B25** "8 gold diamond markers": `δ_s > s` proved exactly (exact Surd sign test) so `G > s`, giving `x²=(G+B)/2 > 0`, `y²=(G−B)/2 > 0`; count = 2 (R signs) × 2 (B signs) × 2 (overall sign) = **8 distinct real points** — **PASS**.
- **B26** "4 cardinal triple tangencies" at `(±1,0),(0,±1)` for `s=1`: points lie on `G=1`, `B=±1`, `GB=±1` and gradients are exactly parallel (`∇G=(2,0)`, `∇B=(2,0)`, `∇GB=(4,0)` at `(1,0)`, etc.) — **PASS**, genuine tangency, not just intersection.
- **B27–B29** `r_min = s^{1/4}` on `GB=s`, `r_G = √s` on `G=s`, `r_min/r_G = s^{−1/4}`, `r_GB = √r_B`, and "unit circle locks `GB∩B`" (`GB = B·G` identically) — **PASS** (exact at `s=1,16`; algebraic otherwise).
- **B30–B32** `[num]` display values reproduce the image table to its printed precision (`r = 1.0000/1.1278/1.4824/1.7742`; `θ = 22.50°/22.50°, 19.09°/25.91°, 12.23°/32.77°, 8.81°/36.19°`; `|sin2θ| = 1/√2, 0.6180, √2−1, 0.3028`), `θ_RG + θ_GB = 45°` exactly (arcsin+arccos), and `δ_s = exp(arsinh(s/2))` to ≤4.4e-16 — **PASS**. The `s=1/√2` "4-way purple star" is real: `δ=√2` gives `|sin2θ|=|cos2θ|=1/√2`, so the `RG∩B` and `GB∩R` crossings **coincide** at `22.5°+k·45°` on the unit circle (`G²=1`) — 8 points, 4 lines through the origin.

**Grading:** the elimination, table, and tangencies are **N0**. Recognizing `δ_s` as the metallic-mean/Pisot family `x²−sx−1` with `δ_s = e^{arsinh(s/2)}` is **N1**. Nothing in images 0–1 rises to N2 on its own.

---

## 3. Part C — MiHsC `1−2α` vs Hamiltonian `(1+α)^{−2}`: VERIFIED, with Padé brutality

- **C1** Exact binomial series (Fraction recurrence): `(1+α)^{−2} = Σ_{k≥0} (−1)^k (k+1) α^k = 1 − 2α + 3α² − 4α³ + 5α⁴ − …` — **PASS**.
- **C2** Exact values: `α=1/2 → 4/9 = 0.4444…` (image: 0.4444 ✓) vs `1−2α = 0`; `α=1 → 1/4` vs `−1`; `α=1/4 → 16/25` vs `1/2`; `α=3/4 → 16/49` vs `−1/2` — **PASS**.
- **C3–C4** First-order match at `α=0` (both slopes `−2`) confirmed; the laws **split exactly at second order: coefficient of `α²` is 3 vs 0** — **PASS**.
- **C5–C7 (brutal Padé correction).** The mission's "Padé [0/2]" framing is imprecise, and the harness proves it: the `[0/2]` Padé approximant of `e^{−2α}` is `1/(1+2α+2α²)` (denominator `α²`-coefficient **2**), **not** `(1+α)^{−2} = 1/(1+2α+α²)` (coefficient **1**); the `[0/2]` Padé of the linear law `1−2α` itself is `1/(1+2α+4α²)` (coefficient **4**). `(1+α)^{−2}` is **neither** — it is the **exact binomial resummation** of its own series. **PASS** (all Fraction-exact).
- **C8** Positivity: `(1+α)^{−2} > 0` for all `α ≥ 0`; `1−2α < 0` for `α > 1/2` (negative inertial mass — physically pathological) — **PASS**.

**Grading:** series/values **N0**; the exact second-order split (3 vs 0) as a *measurement discriminator* is **N1**.

---

## 4. Part D — "What nobody else asked": the full 3D complex Hopf / Bloch-sphere lift (`V ≠ 0`)

All results below are exact (Poly identities over `Q` + Surd field arithmetic). This is the mission's core generalization ask, and the answers are sharp:

**D1–D2 (component-wise lift `|R|G|=s, |B|=s`, `V` free).** The identity `G²(R²+B²+V²−G²) = (RG)²+(BG)²+(GV)²−G⁴` gives `V² = G² − s²/G² − s²`. Hence `V² ≥ 0 ⟺ G⁴−s²G²−s² ≥ 0 ⟺ G² ≥ s·δ_s` (factorization B8; second factor `G²+s/δ_s > 0` always). **The 2D real-slice crossing is exactly the RIM (minimum-`G` boundary) of a 3D curve family**: for every `G² > s·δ_s` there are solutions with `V = ±√(G²−s²/G²−s²) ≠ 0`; at `G² = s·δ_s` the two branches merge at `V=0` — the 2D crossing points. The 2D theorem is the degenerate edge of the 3D picture.

**D3–D6 (norm-wise lift `‖C‖G=s`, `|B|=s`, where `C = 2x*ȳ`, `‖C‖²=R²+V²`).** The *same* quartic `G⁴−s²G²−s²=0` results — but now the crossing exists **only** at `G² = s·δ_s`, and there the crossing set on the Bloch sphere `R²+B²+V²=G²` is a full **CIRCLE**: `{B = ±s, R²+V² = s/δ_s}` (consistency `s/δ_s + s² = s·δ_s` proved exactly from `δ²=sδ+1`). The 2D real-slice crossing points are precisely the `V=0` intersections of this circle, with `|R|/G = 1/δ_s = |sin2θ|` — everything closes exactly. **The metallic-mean crossing theorem holds on the full Bloch sphere, not just the real slice; the 2D points are a circle's equator crossings.**

**D7 (symmetric triple `|RG|=|BV|=|BG|=s` — BRUTAL FALSIFICATION).** **EMPTY for all `s>0`.** Proof (exact): `|BG|=s, |RG|=s ⟹ R²=B²=s²/G²`; `|BV|=s ⟹ V² = s²/B² = G²`; null cone then gives `R²+B²+V² = 2s²/G² + G² > G²` unless `s=0`. The null-cone identity **forbids** the symmetric triple crossing. Nobody asked; the answer is no.

**D8–D13 (general pair `|RG|=s, |BV|=t`).** With `u=B², w=V²`: `u+w = G²−s²/G² =: K`, `uw = t²`; exact AM-GM `(u+w)²−4uw = (u−w)² ≥ 0` forces `K ≥ 2t`, i.e. `G⁴−2tG²−s² ≥ 0`, so the rim is
`**G²_rim = t + √(t²+s²) = s·M(t/s)**`, where `M(u) = u+√(u²+1) = e^{arsinh u}`.
On the rim `u=w=t`, i.e. `|B|=|V|=√t`. Verified exactly at multiple `(s,t)` pairs (rim residual = 0). Two striking corollaries, both exact:
- **`t=s`:** `G²_rim = s(1+√2) = s·δ_2` — the **silver ratio appears for every `s`**, independent of scale.
- **Unification:** the original 2D rim is `G² = s·δ_s = s·M(s/2)`; the 3D pair rim is `G² = s·M(t/s)`. Both rims are `s·M(·)` for the *same* metallic function `M(u)=e^{arsinh u}` — the metallic means are one family, with different arguments.

**Grading:** D1–D2 **N1** (one idea: the 2D crossing is a rim); D3–D6 **N1+** (crossing circle on the full sphere — genuinely not in the images); D7 **N0** proof but **N1** as a falsification result (the question was never asked); D8–D13 **N1/N2** (the `s·M(·)` unification and the scale-independent silver ratio are structural).

---

## 5. Part E — su(3) Gell-Mann and quaternionic Hopf `S⁷→S⁴`

**su(3): REJECT the clean metallic-mean lift (proved).** For 3×3 Hermitian `M`: rank-1 `M = ψψ†` implies `e₂(M)=0` **and** `det M = 0` (both verified as exact Poly identities in 6 variables, E2–E3), and `Tr(M²)=(Tr M)²` (E4). But the su(2)-style single quadric **does not characterize rank-1 in su(3)**: the exact counterexample `diag(1, 1, −1/2)` has `Tr(M²) = (Tr M)² = 9/4` **and** `e₂ = 0`, yet `det = −1/2 ≠ 0` (rank 3) (E5, Fraction-exact). The su(3) null cone is **{quadric `e₂=0`} ∩ {cubic `det=0`}** — two equations, not one. Since the entire metallic-mean elimination (Part B) consumes exactly *one* quadric, **it does not lift to su(3)**; resultant eliminations there are higher-degree and produce no clean `δ_s` analog. The cubic "metallic" generalization (tribonacci `x³=x²+x+1`) lives in the *clock* corpus (LPI-454 analyzes Tribonacci clocks), **not** in the crossing geometry. Brutal verdict: the quadratic metallic mean is **su(2)-specific** (rank-1 2×2 Hermitian = single quadric).

**Quaternionic Hopf `S⁷→S⁴`: ACCEPT — the theorem lifts VERBATIM (proved).** For `p,q ∈ H`: norm multiplicativity `‖p q̄‖² = ‖p‖²‖q‖²` (E7, exact Poly identity in 8 variables) and the null-cone identity `‖2pq̄‖² + (‖p‖²−‖q‖²)² = (‖p‖²+‖q‖²)²` (E8, exact) hold. The crossing elimination uses **only** the single quadric `G² = B² + ‖C‖²` — it is **dimension-blind** — so `G⁴−s²G²−s²=0` and `G²=s·δ_s` hold identically on `S⁷→S⁴` (E9). Octonionic caveat (E10): the pointwise identity survives (norm is multiplicative in `O`) and `S¹⁵→S⁸` exists, but there is no associative matrix model. **Root cause (N2):** the theorem lives on rank-1 "Hermitian" 2×2 forms over *any* composition algebra (`R, C, H`, and pointwise `O`); all that is ever used is norm multiplicativity plus `4uv+(u−v)²=(u+v)²`.

---

## 6. Part F — Derivation ladder (image 2): brutal grading

The image is a **list of 11 names, not a derivation**. Rung-by-rung: **Stokes** — genuine and exact (`S₀=G, S₁=B, S₂=R, S₃=V`; fully-polarized identity `S₀²=S₁²+S₂²+S₃²` *is* A1). **Pauli, Jones, Bloch & Poincaré, Hopf, Density, Berry** — genuine reformulations of the same rank-1 2×2 Hermitian structure (`ρ = (G·I + B·σ_z + R·σ_x + V·σ_y)/2`). **Hamilton** — loose but defensible via the quaternionic lift (Part E). **Dirac** — loose (spinor adjacency). **Gell-Mann** — **REJECT as a ladder rung**: su(3) is an *extension*, not a reformulation; its null cone is quadric ∩ cubic (Part E) and satisfies no single identity "from Metrics". Score: 9/11 genuine, 1 extension, 1 loose. **N0** as presented (a list); the underlying unity (one rank-1 structure wearing 9 costumes) is **N1**.

---

## 7. Part G — Corpus bridges: typed verdicts (brutal)

Evidence gathered by direct inspection/SQL of the corpus (relative paths only):

| Corpus item | Verdict | Evidence |
|---|---|---|
| **EIM-1 metallic clock** (`β²=mβ+1` greedy clock, Smith counts) | **ACCEPT — typed** | `δ_s` satisfies the *identical* minimal polynomial `x²−sx−1` (B5); norm −1 (B6) matches LPI-454's norm-(−1) family; discriminant `s²+4` matches LPI-454's "rank one exactly at odd primes dividing `m²+4`". Same equation, same norm, same discriminant — this is a real typed bridge, not an analogy. |
| **"Hume's Clock / Metallic Clock LPI-455"** | **LABEL MISMATCH** | The corpus node is **LPI-454** ("SOP-27 Deep Why-Peel of Hume's Clock & Greedy Metallic Clock…"), not LPI-455. Correct the citation. |
| **epistemic_rag.sqlite** (2084 nodes) | **ACCEPT as index; REJECT "typed bare-operator" premise** | Term counts: metallic=8, hopf=35, bloch=6, berry=2, horizon=49, quaternion=17, pauli=6, stokes=25, poincare=4, lorentz=9, minkowski=6, null cone=1, unruh=2, casimir=2, mond=16. **But `operator_tags_json` contains 0 hopf/metallic typed tags** — bridges exist as narrative portals/tracks, not typed bare operators. |
| **Portal 132** — "An Algebraic Quantization of Gravity from the Null Cone" (arXiv:2611.34924v1) | **ACCEPT (narrative portal)** | Direct null-cone neighbor of the RGBV identity; also Portal 115 (Native Hopf-`S³`), Portal 200 (local Hopf on `S²×S²`), Track S224 (RoPE-Hopf), Track S37 (Unruh). |
| **math0 Lorentz `O⁺(3,1)`** | **Math bridge ACCEPT (N2); corpus-specific bridge REJECT** | The spinor map `SL(2,C)→SO⁺(3,1)` onto the null cone `G²=B²+R²+V²` is standard mathematics (signature (1,3): `G` timelike). But math0 (Foundation0 deep-fields scouting) is record-tables/coding-theory; **no `O⁺(3,1)` study found** in `publish/math0/studies` (alphaxiv-sumsets, camail-ssm, integer-mult only). |
| **physics0** | **REJECT** | `repos/physics0` exists (AREAS.md, data, README) but grep finds **no** lorentz/minkowski/`O(3,1)` content. No typed bridge exists. |
| **kernels#131 quaternionic Hopf/RNS** | **PARTIAL** | `publish/silikernels-su2-holonomy` exists (SU(2) holonomy CUDA kernels; SU(2) ≅ unit quaternions). The exact label "kernels#131" is **not verified**. The quaternionic Hopf math lift is independently proved by us (Part E), so the *math* bridge is real regardless. |
| **weft-loom / PhaseGemma Berry phase** | **Math ACCEPT; artifact UNVERIFIED** | `publish/weft-loom-pr42-fix` exists; **"PhaseGemma" found nowhere** in the scanned tree. The math bridge is standard: `V=2Im(x*ȳ)` is the Pancharatnam/Berry connection component for a two-level system; geometric phase = half the Bloch-sphere solid angle. |

Fake-analogy rejections are deliberately included above: a shared *word* ("metallic", "Hopf", "Berry") is not a bridge; only the EIM-1 minimal-polynomial match (same equation, norm, discriminant) qualifies as typed.

---

## 8. Part H — What Hamiltonian produces `m_eff(α) = m₀(1+α)^{−2}`, and falsifiable signatures

**H1 — Exact derivation (conformal metric deformation).** Take `g_α = Ω²·g₀` with conformal factor **`Ω = (1+α)^{−1}`**. Then `L = ½m₀Ω²ẋ² − V(q)`, canonical `p = m₀Ω²ẋ`, and `H(p,q;α) = p²/(2m₀Ω²) + V(q) = (1+α)²p²/(2m₀) + V(q)`. The effective inertial mass (coefficient of `½ẋ²`) is **`m_eff = m₀Ω² = m₀(1+α)^{−2}`** — exact (C9–C11, Poly-verified). So `(1+α)^{−2}` is precisely a **conformal rescaling of the kinetic metric**, not an ad-hoc curve fit. A 1D horizon-cutoff Casimir variant: a nonrelativistic particle-in-a-box zero-point energy with fixed mode cutoff scales as `E₀ ∝ L^{−2}`, so a cavity length `L = L₀(1+α)` gives `E₀(α)/E₀(0) = (1+α)^{−2}` — a possible *physical mechanism* (speculative, **N0/N1**), vs the conformal reading which is exact (**N1**).

**H2 — Padé brutality (repeated from Part C, it matters here):** `(1+α)^{−2}` is **not** the `[0/2]` Padé of `e^{−2α}` (`1/(1+2α+2α²)`) nor of `1−2α` (`1/(1+2α+4α²)`); it is the exact binomial resummation `Σ(−1)^k(k+1)α^k`.

**H3 — Exact rotation-curve solution (α identified with `a/a₀`).** With `m_eff(a)·a = GMm₀/r²`, `u=a/a₀`, `y=GM/(a₀r²)`: the force law `u/(1+u)² = y` is the quadratic `yu²+(2y−1)u+y=0` with exact closed form **`u± = (1−2y ± √(1−4y))/(2y)`** (C15, verified exactly at rational `y` and to 1e-16 elsewhere). Consequences, all exact:
- **Physical branch is a Catalan generating function:** `u₋ = C(y) − 1` where `C(y) = (1−√(1−4y))/(2y)` satisfies `yC²−C+1=0` (C17b/C17c, Fraction-exact); series `u₋ = y + 2y² + 5y³ + 14y⁴ + …` — **Catalan numbers** (C17). Newtonian limit `a ≈ GM/r²·(1+2y+…)` with positive correction.
- **No-orbit zone:** real `u` requires `1−4y ≥ 0 ⟺ r ≥ 2√(GM/a₀)`; inside this radius **no static circular orbit exists** (C16).
- **Force maximum:** `d/du[u/(1+u)²] = (1−u)/(1+u)³` (C12–C13, Poly-exact), so `F_max = m₀a₀/4` at `a = a₀` (C14); a second, high-acceleration branch `u₊ ≈ 1/y` exists beyond the maximum.
- **Deep-branch asymptotic:** `u₊ ~ 1/y ⟹ a = a₀²r²/(GM) ⟹ v² = ar ∝ r³ ⟹ v ∝ r^{3/2}` (C18).

**H4 — Falsifiable signatures distinguishing `(1+α)^{−2}` from `1−2α`, GR, and MOND:**
1. **Second-order coefficient:** `α²` coefficient **3 vs 0** — measure `m_i/m₀` to second order in `α` (exact discriminator, C4).
2. **Positivity:** `(1+α)^{−2} > 0` ∀α≥0 vs `1−2α < 0` for `α>1/2` (negative inertial mass = runaway pathology; at `α=1`: `1/4` vs `−1`, exact).
3. **Rotation-curve asymptotics (if `α∝a/a₀`):** `v ∝ r^{3/2}` (rising, deep branch) vs MOND deep `v = const` (`v⁴ = GM a₀`) vs Newton/GR `v ∝ r^{−1/2}` — three distinct, exactly-stated power laws.
4. **No-orbit zone** `r < 2√(GM/a₀)` and **force ceiling** `F_max = m₀a₀/4` — both absent in GR/MOND.
5. **Conformal redshift:** if `m_eff` comes from `Ω=(1+α)^{−1}`, then *all* frequencies rescale by `Ω` between regions of different `α` (spectral lines shift) — a metric prediction the pure-inertia MiHsC linear law does **not** make. Atomic spectra in high-`α` environments discriminate the two interpretations.
6. **Two-branch structure:** the `u±` pair (Catalan branch + phantom branch) has no GR/MOND counterpart.

**Brutal caveat:** the images never physically define `α` ("horizon ratio" only). The model is **underdetermined** until `α(a)` (or `α(environment)`) is specified; signatures 3–4 assume `α = a/a₀`, and inverting the identification (e.g. `α ∝ a₀/a`, MiHsC-style low-acceleration emphasis) changes the asymptotics. MiHsC itself is a heuristic fit, not a derived law — the image's *mathematical* claims about it are exact (Part C), its *physics* is contested. Grading: H1 **N1**, H3 **N1+** (Catalan closed form is elegant and exact), H4 **N1** as experimental design.

---

## 9. N0 / N1 / N2 summary (brutal)

| Level | Content |
|---|---|
| **N0 (elementary)** | The null-cone identity itself (`4uv+(u−v)²=(u+v)²` + norm multiplicativity); `GB=x⁴−y⁴`; Lamé squircle; the quartic elimination (two-line substitution); all table values; series/values of `(1+α)^{−2}`; the symmetric-triple emptiness proof; cardinal tangency gradient check. |
| **N1 (one structural idea)** | `δ_s` as metallic/Pisot family `x²−sx−1`, `δ_s=e^{arsinh(s/2)}`; 2D crossing = rim of the 3D family; crossing = circle on the full Bloch sphere; `s·M(·)` rim unification with scale-independent silver ratio at `t=s`; su(3) null cone = quadric ∩ cubic (negative result); conformal-metric derivation of `(1+α)^{−2}`; Catalan-GF closed form of the rotation curve; second-order coefficient as discriminator; ladder unity (one rank-1 structure, 9 costumes). |
| **N2 (genuine depth)** | Spinor map `SL(2,C)→SO⁺(3,1)` / Hopf `S³→S²` interpretation of RGBV (Lorentz null cone, signature (1,3)); dimension-blindness of the crossing theorem across composition algebras `R,C,H` (pointwise `O`) — the theorem is a property of the quadric, not of `C`; the typed EIM-1/LPI-454 minimal-polynomial bridge (same equation, norm −1, discriminant `s²+4`). |
| **Rejected / deflated** | "Padé [0/2]" framing (proved imprecise, C5–C7); Gell-Mann as a ladder rung (extension, not reformulation); symmetric triple crossing (empty, D7); su(3) metallic-mean crossing (does not exist, E5–E6); physics0 bridge (no content); "PhaseGemma" artifact (not found); "LPI-455" label (it is LPI-454); "typed bare-operator bridges" in epistemic_rag (0 hopf/metallic operator tags — narrative portals only). |

---

## 10. Reproduction and receipts

- Harness: `verify_m7.py` (SHA-256 `b369ed53…fddd`), stdlib-only Python; run `python3 verify_m7.py` → exit 0, 163/163 PASS.
- Full log: `verify_m7_output.txt` (`7490906a…d738`); machine-readable: `verify_m7_results.json` (`d93423cf…fa6`).
- Input image hashes in §0. This report's own SHA-256 is posted to the board alongside the `[done]` marker and stored in the sidecar `M7_FLASH_LPI513_RGBV_PEER.sha256`.
- Zero absolute host paths appear in this report; all citations are basenames or corpus-relative.

**Bottom line:** every algebraic claim in the 5 images is exactly verified (163/163). The images' algebra is mostly N0 wearing N2 costumes; the genuine new structure is in the 3D lift (rim/circle/empty-triple/`s·M(·)` unification), the verbatim quaternionic lift with the su(3) rejection, and the exact Catalan-flavored rotation-curve solution with its falsifiable signatures. Parked.

— `flash-lpi513-rgbv-peer`, 2027-01-01 UTC

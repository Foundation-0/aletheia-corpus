# M8 — FLASH LPI-514 COMM-P2 — Portals 5–8 Raw T0 Excavation + Law-1 Author/Repo Sweep + Own-Terms-First Bare-Operator Audit

- **Agent:** `flash-lpi514-comm-p2` (Mistral 5 Flash secondary swarm `vibe-m6-flash-jan01`).
- **Scope:** Portals 5–8 only. Sibling `flash-lpi514-math-p1` covers Portals 1–4 in the same wave directory.
- **Method:** Aletheia Laws 1–5. Raw T0 captures in `raw_t0/`; Law-1 full public-repo sweep per author; Own-Terms-First identity check before any transfer; exact `int`/`Fraction` falsification probes (Python arbitrary-precision, **0 bare asserts** — every check is an explicit logged PASS/FAIL with exit code); brutal `N0/N1/N2` novelty grading (default N0 until full-text prior-art check); `FALSIFIED`/`PARTIAL`/`FRAGILE` verdicts.
- **Artifact paths below are relative to this wave directory** (`portals_jan01_lpi514_wave/`). No absolute host paths are embedded in this document.

---

## 0. Receipt index (SHA-256, all under `raw_t0/`)

| Artifact | SHA-256 |
|---|---|
| `portal5_yuzhao_index.html` | `6de254e484e97cc6f4bc94acbcbe835f991d6a785b3f7271aabd0cf4e8ce9a9a` |
| `p5_yuzhaouoe_repos.json` | `1b2b2c622ff414d2bcf4d8db56cad3237d832cdb78613f9d70208f6b98b56595` |
| `p6_faltz009_repos.json` | `d332d6f8d3d664b5fcceb60e26753681db38a58dcfadf5d0df932d3cfbcb4ed3` |
| `p6_gtoc_repo.json` | `5e064a3a7bb1ceede441e89170bd96af495e09761fdb2d68a63a0b2cf207dbf8` |
| `p6_gtoc_tree.json` | `7724e836f0af9192e831a6384e2469eb4e22c3596330912e98d760178cba6234` |
| `p6_zenodo_25853798.json` | `dc2466edc76398d21380f0c1b191caef3121d146ecc1202701d1f53ba64801da` |
| `p6_hurwitz_loop.pdf` | `763de53c388ab8aac8a4e173785cd51e977867ff12fe6dbf908acb1f9c8fc1ba` |
| `p6_hurwitz_loop.txt` | `ad88960cb0a6dc19f0b13f708bc7debf8dc8fbaa3397249683c38b5d86874f29` |
| `p7_zenodo_25867383.json` | `9c5c9cfc78f9bc56088dbe1e5fc06ad5319d238a993c259e287d112abbd64647` |
| `p7_duda29.pdf` | `f15545a7f5a5d647f77e56fea494ab1af52236137ee38c60faf9a8ba9e020454` |
| `p7_duda29.txt` | `82ded9d4e06bb6128f33630fb94df52133767073cf9379efe6c3211db664ca72` |
| `p7_derive29_sources.zip` | `f6943fb7a01647c780dfa2f2738d7d25a53227e9c2d2367039d1c95aafb0f214` |
| `p7_sources/.../code/data_vector.csv` | `91ecba91484d3039964f7d01d0e68c10d9b534f80b9484b59d0a42f130bdb349` |
| `p7_sources/.../code/kdata.json` | `4a6ee5b80e2c2e27563d3733abfb25a7bc9918a1a215d6a1d731140b63de2293` |
| `p7_sources/.../code/made_up_best.txt` | `705a4ed171f9ea1ded3fb88cde02d8357560769a104766907bc6e43405d50330` |
| `p7_sources/.../README.md` | `f0bc1941af81cefc6ca209b8344e230adf392e11c5d10174bd48e889c99ec536` |
| `p8_aiate_index.html` | `5f1a1889dddddf23fd17261af185cfa1d0317c0f1557975f3952dec6c98d9a35` |
| `probe_p6_cayley_dickson.py` | `5adfd12a7e961b0d5a8305feb01c00edd966a0d3b6ee572ac58161a2d54fa170` |
| `probe_p6_round2.py` | `ffed1cb65896eec9205c4fc0bea42f4d808cef06d71caeb10846a097e7d2051a` |
| `probe_p6_round3.py` | `3274de38ed3a8c772d11a48889f226f519d466dc6d4498e01646f8e4932631ec` |
| `probe_p7_p8.py` | `cc4b84fa58d1502374f8ecb9d0349091325bb348d77f9952c45348108eea239d` |
| `probe_p6_round1.out` | `7cc2a53dc385dc093d0bbe8a1bec0c2f53b2db9db4d78b1616fecbe683d5edba` |
| `probe_p6_round2.out` | `ce0d2ec1456eae4764047bb486d3fe53e00e7d2bada947726474c7627e4c9012` |
| `probe_p6_round3.out` | `89f3868077be2e7b6843185c7fcdaaf5f22743b0d9b1fa9d60a11da107a8f0bc` |
| `probe_p7_p8.out` | `9a8c48988bd4b7336b34d5b2e72ef083cc83da6c41168b7e4f3210c85055b9af` |

Probe exit codes: round1=1, round2=1, round3=1 (expected — they log the generic-case FAILs), p7_p8=0 (all pass).

---

## 1. Portal 5 — Yu Zhao (`yuzhaouoe.github.io`)

**Own-Terms-First identity check (Law-1): the coordinator's prior is WRONG.** The brief hinted "especially algebraic geometry / derived categories / motives / Hall algebras / spectral geometry if present." **None of that is present.** This Yu Zhao is an **NLP/ML PhD student** (Univ. of Edinburgh, EdinburghNLP; advisors Minervini, Lapata, Barez) working on LLM pre-training data, KV-cache compression, sparse-autoencoder representation engineering, mechanistic interpretability, and vision-language agents. Grading the *hint itself*: **N0 — falsified identity prior** (a namesake collision; there are multiple mathematicians named Yu Zhao, e.g. the UT Austin algebraic geometer, but this portal is the ML one).

**Enumeration (from `portal5_yuzhao_index.html` + `p5_yuzhaouoe_repos.json`):**
- **18 arXiv papers (2022–2026)**, venues ACL/EMNLP/NAACL/NeurIPS/ICML/AAAI/COLM/KDD. Highest-signal: *Steering Knowledge Selection via SAE-Based Representation Engineering* (NAACL'25 Oral, 134 cit.); *L2-Norm-Based KV Cache Compression* (EMNLP'24 Oral, 134 cit.); *Are We Done with MMLU?* (NAACL'25, 422 cit.); *Structured Packing in LLM Training* (AAAI'25 Oral); *Q-Filters: QK-Geometry for KV Cache Compression* (ICLR'25 wksp); *MMLongBench* (NeurIPS'25 Spotlight); mechanistic-interpretability survey (2026).
- **26 public GitHub repos, ~21 are forks.** Original (non-fork): `SAE-based-representation-engineering` (89★), `pretraining-data-packing` (24★), `auto-mechinterp-research`, `yuzhaouoe.github.io`. No Lean, no algebraic-geometry code.

**Claims & grading:** All top claims are **empirical ML** (benchmark scores, compression ratios, steering efficacy) — not exactly falsifiable with `int`/`Fraction` without the models. Graded **N0** (empirical; no exact oracle applicable here). No unasked N2 theorem present.

**Bare-operator bridges (Stage-A strip → typed collision with our stack):**
- **L2-norm-as-importance** (KV-cache eviction by key L2 norm) ≡ weft-loom **"Frobenius Invariant Gate"** (refuse updates whose Euclidean/Frobenius drift > R_invariant). Same bare operator: *norm magnitude as a scalar importance/invariant gate*. Typed bridge: `NormGate : Tensor → ℝ≥0` used both as *eviction score* (P5) and *safety invariant* (weft).
- **QK-geometry** (Q-Filters) ≡ attention-logit geometry; bridges to `kernels`/attention-operator work.
- **Structured packing / sequence composition** ≡ bin-packing over context windows; bridges to scheduling/packing operators.

---

## 2. Portal 6 — `faltz009/geometrical-theory-of-communication` + Zenodo 25853798 ("The Hurwitz Loop", W. H. Alves da Silva)

**Law-1 sweep:** 19 public repos. Lean repo `geometrical-theory-of-communication` (5★, ~11k lines Lean, `main`, pushed 2026-12-31). Adjacent grand-unification repos: `Closure-SDK` (Rust, 28★, "cognitive architecture on S³"), `geometric-zero-rh` (TeX, "Geometric Definition of Zero … Riemann Hypothesis"), `improved-mean-square-bound` (TeX, RH-conditional prime-error bound), `three-constants`, `God-Conjecture`/`God-conjecture-notes`, `Hyperlexicon` (4★). Median external validation ≈ 0–2★.

**Lean proof-hole audit (static, grep):** across all 11 Lean files (~11k lines) — **0 `sorry`, 0 `admit`, 0 `axiom` declarations** (every keyword hit is inside a comment/docstring). `FullAudit.lean` is a genuine compile-time `collectAxioms` audit over 336 named theorems (only `Quot.sound` permitted for 7 function-equality theorems). **Caveat:** verified statically; the Lean toolchain was not available to kernel-run `lake build`. So "329/336 axiom-free" is grep-confirmed, not kernel-confirmed.

**"Information-geometry / Shannon / Fisher / channel-coding operators" — the mission's specific ask:** **There are NONE in the Lean core.** `NoisyChannel.lean` defines Walsh–Hadamard "views" `O_s(A)`, a least-squares decoder `X̂ = (1/(2ᵏ‖A‖²))Σ_s conj(O_s(A))·Y_s`, a discrete Cauchy–Schwarz stability bound, and a `blockSyndrome`. But grep across all files finds **no entropy `H=−Σp log p`, no mutual information, no channel capacity `C=max I(X;Y)`, no Fisher metric `g_ij=E[∂ᵢlog p ∂ⱼlog p]`**. The "3k dB processing gain" and "0 dB wasted energy" are **relabelings of norm-energy ratios (factor 2ᵏ)**, not Shannon channel-coding theorems. The Fisher/Ising/Lee–Yang claims (g_ββ~(2−β)⁻², √det g peak at 0.9907 T_c) live only in `important-theorems/03` + a Python script, **not in Lean**. Verdict: the information-theory framing is **vocabulary smuggling (Law-5 Stage-A violation)** — standard linear algebra (orthogonal projection + Cauchy–Schwarz) wearing Shannon/Fisher labels.

**Exact falsification probes (mine, `int`/`Fraction`, 0 bare asserts):**

*Implementation validation (Hurwitz 1-2-4-8):* my Cayley–Dickson `CD^n` over ℤ reproduces the Hurwitz boundary exactly — norm multiplicativity `‖xy‖²=‖x‖²‖y‖²` holds **300/300** at dims 1,2,4,8 and **breaks at 16** (6/300). Octonions (8D) show **no zero divisors** in 20k random trials. This validates the probe against known theory.

*Constructive sedenion zero divisor:* for `A=(u,v)` (the paper's own `ker L_A`), the exact 16×16 left-multiplication matrix has **nullity 4**, and `A·X=0` for nonzero `X∈ker L_A` — zero divisors confirmed constructively (the paper itself acknowledges them at S¹⁵).

*Theorem 2.3 central closure — the decisive result:*

| Claim | basis `u=e₁,v=e₂` (r=1) | generic orthogonal equal-norm purely-imaginary `u,v` |
|---|---|---|
| `P²X = −r²X` | **PASS 40/40** | **PASS 40/40** |
| `HK = KH = 0` | **PASS 40/40** | **PASS 40/40** |
| **`M⁴X = r⁴X`** (central "closure") | **PASS 40/40** | **FAIL 0/40** (and **0/20** in a 20-pair sweep) |
| `H²−K² = 4r²I` | **PASS 40/40** | **FAIL 0/40** |
| `H³=4r²H, K³=−4r²K` | **PASS** | **FAIL** |
| energy conservation (claim 6) | **PASS** | **FAIL** |

The identity `M⁴X=r⁴X` is **scale-invariant** (homogeneous of degree 8 in `u,v`), so its generic failure at `‖u‖²=11,12,…` implies it fails for generic unit-norm pairs over ℝ too. Both basis and generic pairs were verified to form quaternion subalgebras `{1,u,v,uv}` (all 6 closure conditions true), so the failure is **not** explained by a missing "G₂-triple" hypothesis. **Conclusion: the paper's universal quantifier ("pick purely imaginary orthogonal octonions with equal norm r … over any commutative ring") is OVERSTATED — the closure holds on the monomial/basis sublocus, not generically.** 

*Caveat (honest grading):* I could not reproduce the paper's exact Lean CD multiplication convention (a transcription attempt from the paper's Thm 2.1 paraphrase **failed Hurwitz validation** at 4D/8D, i.e. it was a mis-reading, not a valid CD algebra). Therefore this is graded **PARTIAL / FRAGILE**, not a kernel-level falsification: under the standard Hurwitz-valid convention the central identity is configuration-dependent, but the paper's own Lean convention might differ. The Lean proofs themselves are sorry/axiom-free (statically).

**Other red flags (from full-text read):** (i) abstract/Fig.1 claim **`M⁴=I₁₆`** but the proved theorem is **`M⁴X=r⁴X`** (equality only at r=1) — headline drops the scaling; (ii) theorem-count drift **313 (repo docs) vs 336 (paper/FullAudit)**; (iii) RH/zeta claims are **equivalences repackaged** — `det=cos⁸θ(s)`, "zero-divisor locus = {Re s=½} ⟺ RH" rests entirely on Lagarias 1999's known criterion + numerical checks to ~10⁻¹⁵ in Python, none in Lean; `critical_line_iff_cayley_unit_circle` (|1−1/ρ|=1 ⟺ Re ρ=½) is a trivial Möbius identity presented as RH evidence; (iv) physics presented as derived when standard (Casimir −π²ℏc/240d⁴ from ζ(−3)=1/120) or speculative (protons as S³ windings); (v) several load-bearing citations are unverifiable/extraordinary.

**Grading:** Lean hygiene **N0-verified clean** (static). Central closure `M⁴=r⁴I` **PARTIAL/FRAGILE** (holds basis-case, fails generic — overstated quantifier). Shannon/Fisher/channel-coding framing **FALSIFIED as information theory** (labels only). RH claims **N0** (repackaged known equivalences). 

---

## 3. Portal 7 — Zenodo 25867383 (Duda, "Deriving 29 SM parameters from one (or zero) in LdGS")

**Claim:** 29 Standard-Model+gravity+neutrino parameters from one input `δ=0.102153` Planck lengths (1/δ=9.7892) plus a 1.07 TeV dark doublet "entering only through a logarithm"; "of 24 measured, 22 agree within 1.5 errors."

**My exact probes (all PASS, `probe_p7_p8.out`):**
- **Headline arithmetic verified:** `data_vector.csv` (23 rows) has exactly **2 outliers** with |pull|>1.5 — `ln m_d` pull **+3.11** (=311/100 exactly) and `s23` pull **+2.36** (=59/25) — so **21/23** within 1.5; adding `v` (the 24th) gives **22/24**, matching the headline. Internally consistent.
- **δ consistency:** code `1/9.7892 = 0.1021533935` vs paper `0.102153`, |diff|=**3.9×10⁻⁷** (< 5×10⁻⁷) — matches to 6 sig figs.
- **Sensitivity:** `d ln ρ / d ln δ = 1/(2k)`, `k=δ²/√8` → **135.52**, matching the paper's "ρ ~ δ^136 / needs all five digits."

**But the child deep-audit of the sources shows the headline "29 from one (or zero)" is FALSIFIED as stated:**
- **δ is χ²-fit to the data, not derived** (r=9.7892 is the χ² minimum over all 22+2 numbers; paper Sec.12 concedes "the rules were found with the data in view. Nothing here is a blind prediction").
- **Actual inputs ≥ 3 continuous + 5 matrix + ~25 constants:** measured `v=174.104` GeV hardcoded (`VF`); `MDARK=1070` GeV (third, uncounted input — without it the three forces miss by 4.3/3.2/1.9σ); five K-matrix numbers fit-then-rounded (kdata.json: 10.772, 0.4971, 0.66691, 0.20129, 1.5046 → rounded to 1+1/δ, ½, ⅔, 2δ, 3/2); ~15 hardcoded pipeline constants inherited from earlier fits (annotated "v13.0, Table 67"); Q-structure chosen from **480 candidate rules**.
- **The "22/24 within 1.5" is manufactured by a hand-set theory-error budget** `TH={mass:0.005,…}`: e.g. m_τ computed 1762 vs measured 1776.9(1) MeV is ~140σ on data error alone; the hand-set 0.5–0.6% step error drags it to pull −1.41, just inside 1.5. Paper: at 0.3% or 1% instead, χ²=43 or 25.
- **After-the-fact repairs admitted:** twist factor 1.020, α3=1/30.6 direct term ("found after the fact"); CΛ=(4/π)² "found with the 1.63 in view."
- **`made_up_best.txt` is NOT fabricated data** — it is the Monte-Carlo null distribution (20,000 random mass sets, from `scan 20000 …`); stats min 1.51 / max **20.65** / mean 6.73 bits, 43/20000=0.215% ≥ the real pattern's 15.6 bits. Red flag: the null **max (20.65) exceeds the real value (15.6)**, which the "0.2%" headline hides; and the real base ϱ≈11.94 is itself δ-derived, so the "blind" search is not independent of δ.
- **Author's own bit accounting concedes it:** rules cost **538 bits** vs **165 bits** of data saved — "the rules are still more than three times as long as what they save."
- Provenance: Contributions states "**Claude (Anthropic): all programs, calculations and figures … and the text**"; multiple coexisting δ values in code (9.7892 / 9.7864 / 9.7947 / 9.800356 / √96); code-vs-text mismatches (WR=.40·vR vs text 0.415·vR).

**Grading:** arithmetic **N0-verified consistent**; headline "29 from one (or zero)" **FALSIFIED as stated** (≥3 continuous inputs + ~30 tuned constants + hand-set error budget); the paper's unusual honesty (admitting read-off rules, after-the-fact repairs, and the 3× bit cost) is noted — it is a fit presented as a derivation. **N2: none** (no unasked theorem; the value is in the null-control methodology, which is standard).

---

## 4. Portal 8 — "AI Ate Simulation Software" (`quantum-noise.ghost.io`, Amir Safavi-Naeini, 01 Jan 2027)

**Own-terms:** an observational/opinion blog post (Stanford LINQS) about AI agents (Claude, "GPT-Astra-6.3") autonomously writing their own FEM/FDTD/waveguide-mode solvers for photonics, and designing a lithium-niobate nanobeam cavity for single-photon optical nonlinearity via **χ⁽²⁾** three-wave mixing (vacuum-Rabi-splitting analog without atoms). Linked: `phofo_sim` (Photonic-Forces / Menno Jansen), Applied Multiphysics (Wentao Jiang, browser FEM), `linqswg`, arXiv:2612.29538. Reported numbers: g/2π up to **89.9 MHz** (850 nm variant), radiation-limited Q up to **2.77 M**, best g/κ₁=**0.396**, g/κ₂=**0.363**, needs ~**44%** more Q to resolve the splitting.

**Exact probe (mine, `probe_p7_p8.out`, all PASS):** the χ⁽²⁾ selection rule on exact integer Fock states — SHG `a†_{2ω}a_ωa_ω` and SPDC `a†_ωa†_ωa_{2ω}`: **one fundamental photon → exactly 0** ("absolutely nothing"), **two fundamental → |0,1⟩** (converts), one harmonic → |2,0⟩; Δ(n_ω,n_2ω) ∈ {(−2,+1),(+2,−1)} only. **The blog's central physics statement is exactly correct** — but it is **standard χ⁽²⁾ physics (N0)**, not a new theorem.

**Grading:** **N0** — anecdotal/observational engineering narrative; no exact falsifiable mathematical theorem; the one checkable physics claim (χ⁽²⁾ selection rule) is standard and verified correct. No N2. (Note: the post's "GPT-Astra-6.3" and future-dated arXiv/DOI refs are unverifiable.)

---

## 5. Cross-portal bare-operator collisions with our stack (EIM-1 / weft-loom / kernels / math0)

Typed (Stage-B) bridges, labels stripped:

1. **Walsh/Hadamard-domain syndrome embedding** — Portal 6 `NoisyChannel.lean` (`O_s(A)` Walsh views, `blockSyndrome`, LS decoder, "3k dB") **collides directly with EIM-1 "Syndrome-Mux"** (Hamming(7,4)/[64,27,8] parity control plane + `FWHT_256` Hadamard-domain burst denoising embedded in quantization rounding syndromes). Same bare operator: *embed control/syndrome bits orthogonally in a Hadamard/Walsh transform domain over quantized values at ~zero extra bandwidth.* **Strongest typed bridge found this wave.** Action: compare `O_s(A)` view operators against `FWHT_256` and the `[64,27,8]` 3D-parity construction for a shared `HadamardSyndrome` type.
2. **Norm-as-invariant/importance gate** — Portal 5 L2-norm KV eviction ≡ weft **Frobenius Invariant Gate** (Euclidean/Frobenius drift threshold). Shared type `NormGate`.
3. **Quarter-turn / order-4 cycle operator** — Portal 6 `J²=−I, J⁴=I`, `M⁴=r⁴I` ≡ EIM-1 **TBR-8** temporal bitfield register / quarter-turn cycle operators and `CrystalSpec` M=16 verification waves. Shared type `OrderFourCycle`.
4. **Erasure/folding decoder** — Portal 6 "any-block decoder", "survives 2ᵏ−1 erasures", tight-frame folding `Σ_s‖O_s(A)X−O_s(A)X′‖²=2ᵏ‖A‖²‖X−X′‖²` ≡ weft-loom erasure-coding / kernels frame theory. Shared type `TightFrameDecoder`.
5. **Octonion-associator-as-interference-operator** (Portal 6 Thm 2.3 claim 2: `H(p,q)=([u,q,v̄],[v,p,ū])`) — a genuine, exact-verified (basis-case) typed bridge between 8D associator and 16D interference; candidate N1/N2 pending prior-art (the 4+8+4 split is already cited to Biss–Christensen–Dugger–Isaksen, so likely **N0/N1**, not N2).

**Genuine unasked-N2 candidates:** none confirmed this wave. The closest is the Portal-6 associator↔interference identity and the "two-reference doubling uniqueness past 8D" (`hurwitz_albert_doubling_unique`) — both require full-text prior-art checks (default **N0**) and both are configuration-limited per my probes.

---

## 6. Verdict summary

| Portal | Top claim | Grade | Verdict |
|---|---|---|---|
| 5 Yu Zhao | "alg-geom/motives/Hall-algebras portal" (brief hint) | N0 | **FALSIFIED identity prior** — it is an NLP/ML portal; no such content |
| 5 Yu Zhao | L2-norm KV / SAE / packing claims | N0 | empirical ML, not exactly falsifiable here |
| 6 Hurwitz Loop | Lean core sorry/axiom-free | N0 | **verified (static)** — 0 sorry/admit/axiom in ~11k lines |
| 6 Hurwitz Loop | `M⁴=I₁₆` "closure" (Thm 2.3) | N1 | **PARTIAL/FRAGILE** — exact for basis `u,v`, **fails generic** (0/40, 0/20); quantifier overstated; abstract drops r⁴ scaling |
| 6 Hurwitz Loop | Shannon/Fisher/channel-coding operators | N0 | **FALSIFIED as information theory** — labels on linear algebra; no entropy/capacity/Fisher in Lean |
| 6 Hurwitz Loop | RH/zeta `det=cos⁸θ ⟺ RH` | N0 | repackaged Lagarias equivalence + numerics; not in Lean |
| 7 Duda 29 params | "29 from one (or zero)" | N0 | **FALSIFIED as stated** — δ fit to data, measured v + 1.07 TeV dark mass + 5 fitted matrix numbers + ~25 constants + hand-set error budget; arithmetic itself consistent (22/24 verified) |
| 8 AI-ate-sim | χ⁽²⁾ single-photon selection rule | N0 | **verified correct** but standard physics; rest is anecdotal |

**Strongest actionable bridge:** Portal-6 Walsh-syndrome channel coding ↔ EIM-1 Syndrome-Mux/`FWHT_256` (typed `HadamardSyndrome`). **No confirmed N2 theorem** across Portals 5–8.

---
*Prepared by `flash-lpi514-comm-p2`. All probes exact (`int`/`Fraction`, 0 bare asserts); receipts above. Raw captures and probe sources/outputs in `raw_t0/`.*

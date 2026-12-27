# Prior-Art Scout Report — Topic A: `loxo-rel` vs RoPE · Topic B: Avian Formation Physics & ML Transfers

**Law 4 mode:** default N0 until full-text prior-art verification. All URLs below were fetched live via arXiv API, GitHub API, and web search during this session. Nothing is from memory.

---

## Topic A: `loxo-rel` / Loxodromic Relative Positional Encoding vs RoPE

### A.1 Exact-term searches — results

| Query | Source | Result |
|---|---|---|
| `all:"loxo-rel"` | arXiv API | **0 results** |
| `all:loxodromic AND all:"positional encoding"` | arXiv API | **0 results** (loxodromic hits are pure math: arXiv:1802.03089, 1406.7041, 1102.3970, etc.) |
| GitHub repos `q=loxo-rel in:name,description,readme` | GitHub API | **1 relevant repo** (below); other hits are unrelated ("Loxone Bridge", etc.) |
| GitHub repos `q=loxodromic positional encoding` | GitHub API | **0 results** |
| Web: `"loxo-rel" OR "LoxoRel" OR "loxo_rel" loxodromic positional encoding RoPE transformer` | web search | **1 relevant repo** (below) |

### A.2 The single public artifact mentioning "Loxo-Rel"

- **Repo:** `aleksejlazarevic-source/spinor-llg-bench`
- **URL:** https://github.com/aleksejlazarevic-source/spinor-llg-bench
- **Created:** 2026-12-25T11:39:18Z (GitHub API)
- **Description:** "Fused Triton SU(2) Cayley LLG + Glial vs Looped Gated-DeltaNet ablations and Loxo-Rel positional encoding benchmarks"
- **Relevant path:** `loxo_rel/loxo_rel_benchmark.py` — https://github.com/aleksejlazarevic-source/spinor-llg-bench/blob/main/loxo_rel/loxo_rel_benchmark.py

**Verbatim framing from the repo README and code docstring:**

> "`loxo_rel/` — A first-principles reconstruction of **Loxo-Rel** (projective SL(2,ℂ) loxodromic relative positional encoding + U(1)-covariant polar phase-coherent complex attention) vs. standard RoPE across 3 synthetic extrapolation/recall tasks."

> "Reconstruction of the **unpublished** 'Loxo-Rel' concept from public hints by @cirnosad, compared directly against a standard RoPE baseline... Every design choice here is an explicit reconstruction assumption (not @cirnosad's unpublished equations)"

**Mechanism/equations as implemented (verbatim from `loxo_rel_benchmark.py` docstring):**

1. Complex 2-spinor per head: `K = head_dim // 4` Weyl/Dirac spinors `ψ = (ψ⁺, ψ⁻)ᵀ ∈ ℂ²`.
2. Projective loxodromic SL(2,ℂ) propagator `U_loxo(Δ; ω_j, γ_h)` normalized onto the compact spinor 3-sphere S³ (Hopf bundle over Bloch sphere S²):
   - `a₊(Δ) = sqrt(2 · sigmoid(−2·γ_h·Δ))` [local / damped]
   - `a₋(Δ) = sqrt(2 · sigmoid(+2·γ_h·Δ))` [global / persistent]
   - phase factors `exp(±i·ω_j·Δ/2)` [4π spinor loop]
3. Phase-coherent U(1)-covariant complex attention:
   - `p_mn = softmax_{n≤m}(|Z_mn|)`
   - `u_mn = Z_mn / sqrt(|Z_mn|² + τ²)`
   - `w_mn = p_mn · u_mn ∈ ℂ` — values aggregated coherently in ℂ² so phase interference survives attention.

**Claimed benchmarks (repo README, 3-seed, 3L/d=64/4H, ~150K params, 900 steps, RTX 3080):**

| Task (Train → 2× OOD) | rope | loxo_collapsed | loxo_gamma0 (γ=0) | loxo_rel (full) |
|---|---:|---:|---:|---:|
| Relative-Offset (64→128) OOD Acc / Loss | 89.7% / 0.674 | 81.7% / 1.520 | 89.4% / 0.536 | **98.6% / 0.065** |
| Associative Recall (24→48) ID / OOD | 33.7% / 31.2% | 53.8% / 52.2% | 77.9% / 74.2% | **81.4% / 75.7%** |
| Cyclic ℤ₄ (32→64) ID / OOD | 35.4% / 29.9% | 34.4% / 29.8% | 41.0% / 33.1% | **45.6% / 35.4%** |

**Critical honesty note:** this repo is itself a *reconstruction* of an explicitly **unpublished** concept. It is not an independent prior-art publication of "Loxo-Rel"; no arXiv paper, Hugging Face model card, or blog post defining "loxo-rel" as a named method was found. The repo (created 2026-12-25) is the earliest and only public trace of the term.

### A.3 Nearest named methods (verified anchors)

- **RoPE / RoFormer** — Su et al., arXiv:2104.09864 — https://arxiv.org/abs/2104.09864
- **ALiBi, RetNet retention (complex decay), xPos, FoPE, LieRE, HoPE, YaRN, GeoPE/hyperbolic RoPE** — known named relatives; none use SL(2,ℂ) loxodromic (scale+rotation) Möbius propagators with spinor phase coherence. No arXiv paper on `PSL(2,C)` attention / loxodromic Möbius relative encoding was found in this session's queries.

---

## Topic B: Avian Formation Minimal-Latency Physics & Compute/Inference Transfers

### B.1 Inertial Spin Model (ISM) & wave/second-sound propagation

| Paper | Authors (verified via arXiv API) | Date | URL |
|---|---|---|---|
| Superfluid transport of information in turning flocks of starlings | Attanasi, Cavagna, Del Castello, Giardina, Grigera, Jelić, Melillo, **L. Parisi**, Pohl, Shen, Viale | 2013-03-28 | https://arxiv.org/abs/1303.7097 |
| Some aspects of the inertial spin model for flocks and related kinetic equations | Benedetto, Buttà, Caglioti, Cavagna, Giardina, et al. | 2019-11-06 | https://arxiv.org/abs/1911.02447 |
| Invariance of velocity angles and flocking in the Inertial Spin model | Markou et al. | 2021-10-27 | https://arxiv.org/abs/2110.14388 |
| Discrete Laplacian thermostat for flocks and swarms: the fully conserved Inertial Spin Model | Cavagna, Cristín, Giardina, Grigera, Veca | 2024-03-12 | https://arxiv.org/abs/2403.07644 |
| Silent Flocks | Cavagna et al. | 2014-10-10 | https://arxiv.org/abs/1410.2868 |

Takeaway: the ISM and its wave-like ("superfluid"/second-sound, linear-dispersion ω = ±c_s·k) information propagation in starling flocks are established published prior art (2013–2024). The exact `ω = ±c_s k` / `L_c` / O(L)-ballistic-vs-O(L²)-diffusive formalism appears in this literature; the specific equation strings were not re-derived here (full-text check pending — Law 4).

### B.2 Topological fixed-k interaction (Ballerini et al. 2008)

- **Ballerini, Cabibbo, Candelier, Cavagna, Cisbani, Giardina, Lecomte, Orlandi, Parisi, Procaccini, Viale, Zdravkovic (2008).** "Interaction ruling animal collective behavior depends on topological rather than metric distance: Evidence from a field study." *PNAS* 105(4), 1232–1237.
- **DOI/URL:** https://www.pnas.org/doi/10.1073/pnas.0711437105 · PMC: https://pmc.ncbi.nlm.nih.gov/articles/PMC2234121/
- **Verified claim:** each bird interacts with a fixed topological number of neighbors, **k ≈ 6–7**, rather than a fixed metric radius.

### B.3 Projection/retina model (Pearce et al. 2014)

- **Pearce, D.J.G.; Miller, A.M.; Rowlands, G.; Turner, M.S. (2014).** "The Role of Projection in the Control of Bird Flocks." *PNAS* 111(10), 4222.
- **URLs:** https://arxiv.org/abs/1407.2414 (arXiv, 2014-07-09, authors verified via API) · https://pmc.ncbi.nlm.nih.gov/articles/PMC4115545/
- **Verified claim:** birds respond to the projection of the flock on the retina — dynamic dark/light (bird/sky) pattern over the visual field, i.e. solid-angle/projective global+local information, enabling rapid coordination.

### B.4 Upwash exploitation & wingtip phase-locking (Portugal et al. 2014)

- **Portugal, S.J. et al. (2014).** "Upwash exploitation and downwash avoidance by flap phasing in ibis formation flight." *Nature*.
- **URL:** https://www.nature.com/articles/nature12939 · **DOI:** 10.1038/nature12939 · PDF: https://sjportugal.com/wp-content/uploads/2013/06/portugal-et-al-2014-nature.pdf
- **Verified claim:** northern bald ibises in V-formation flap in **spatial phase** at wingtip positions to exploit upwash, and in **anti-phase** in streamwise positions to avoid downwash — wingtip phase-locking aligned with vortex phase (the Δφ = 2πΔx/λ relation is the standard description of this result; exact equation not re-verified in full text this session).

### B.5 ML / compute / inference transfers of ISM, topological k-NN, or projective-retina operators

arXiv API queries run:
- `all:flocking AND all:"graph neural network" AND all:topological` → only unrelated hit (arXiv:2006.06376, distributed online learning)
- `all:"second sound" AND all:"neural network"` → only unrelated hits (Timoshenko thermoelasticity PINN; soundscape prediction)
- `all:"inertial spin model"` → physics papers only (list in B.1)

**Result: no public paper found transferring ISM second-sound waves, topological k-NN flocking, or projective-retina operators into neural networks, GNNs, transformers, or distributed scheduling.** This transfer direction appears unclaimed in public literature as of this search.

---

## Law-4 Prior-Art Verdict

| Topic | Status | Rationale |
|---|---|---|
| **A: `loxo-rel` vs RoPE** | **N1** | No arXiv paper, HF model, or publication defines "loxo-rel"/"LoxoRel" as a named method. The only public trace is `aleksejlazarevic-source/spinor-llg-bench` (2026-12-25), which is an explicit *reconstruction of an unpublished concept* by @cirnosad — i.e., the concept's origin is private/unpublished, and the public artifact is a third-party re-implementation with its own assumed equations. Nearest named prior art (RoPE 2104.09864, xPos, RetNet decay, LieRE, FoPE, ALiBi) does not include SL(2,ℂ) loxodromic spinor attention. Honest caveat: because the concept is unpublished, "novelty" is vs. public prior art only; the originator's private notes are not prior art. Full-text verification of any future publication under this name remains pending (default N0 applies to any claim of the form "already published"). |
| **B: Avian formation physics & ML transfers** | **N0 for the physics; N1 for the ML transfer** | The underlying physics is fully published prior art: ISM/second-sound propagation (arXiv:1303.7097, 1911.02447, 2110.14388, 2403.07644), topological k≈6–7 interaction (Ballerini 2008, PNAS 10.1073/pnas.0711437105), projection/retina model (Pearce 2014, arXiv:1407.2414), upwash phase-locking (Portugal 2014, Nature 10.1038/nature12939). Any use of these equations as novel physics claims = **N0**. However, no public work was found transferring ISM second-sound, topological k-NN, or projective-retina operators into ML inference/scheduling — that transfer direction is **N1** (novel as public prior art, pending full-text sweep). |

*Search budget: all queries completed via arXiv API (export.arxiv.org), GitHub REST API, and web search within this session; no URL, DOI, or arXiv ID above was fabricated.*

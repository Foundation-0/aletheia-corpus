# T0 HARVEST RECEIPT — Buckmaster Navier-Stokes Full Raw T0
**Date:** 2026-12-31 | **Workspace:** `scratch/sprint_dec24/buckmaster_ns_full_t0/` | **Disk:** 137 GB free (1.36 TB dataset NOT downloaded — exceeds 10 GB limit)
## Portals Harvested
**GitHub (SOP-10):** 5 repos cloned — `navier-stokes` (2,468 files), `navier-stokes-certificate-audit` (1,012), `navier-stokes-certificate-julia` (34), `fluid_lean` (3,806), `tristanbuckmaster.github.io`. All `main` only. PRs: 16 on `navier-stokes` (15 closed, 1 open). Issues: 11 open `navier-stokes`, 4 open `fluid_lean`. No releases.
**HuggingFace (SOP-18):** 1 dataset `tristanbuckmaster/navier-stokes-certificate` — 1,362,896,250,880 bytes (~1.36 TB) in 7 tar parts, 80,670 data files inside. No sibling models/spaces. Downloaded: README.md, SHA256SUMS.parts, .gitattributes only.
**Mastodon (SOP-18):** Thread 117883185303731119 — 5 statuses + 1 reply. Key: Anthropic approved DSS profile 16 Dec, data 27 Dec; NYU run on 8× H200 PASS; CUDA math audited (~2.3×10¹³ values); Julia re-verification WIP.
## Exact PDE / Theorem (verbatim from T0)
Unforced 3D Navier-Stokes on ℝ³ and 𝕋³. **Theorem 1.1:** For every ν>0, ∃ smooth compactly-supported divergence-free u₀ on ℝ³ with NO global smooth solution of bounded energy. Blowup rate **(T−t)^(−1/4)**, converging to **discretely self-similar profile**: `W(s+P,y) = R·W(s,R⁻¹y)`. Residual: `∂_sW + ½W + ½(y·∇)W − ΔW + (W·∇)W + ∇q = 0`. Decay: `|∇ʲW| ≤ C(1+|y|)^(−1−j)` (j=0,1,2), `|∇q| ≤ C(1+|y|)^(−3)`.
**Certificate:** 48-parameter trial field `W^q = W₀ + ΣqᵢWᵢ`, second model W^s, 48 adjoint fields. **866 conditions** across 14 stages. Interval arithmetic: double-pairs on 8× H200 + **Arb/FLINT 200-bit** final step. Coercivity via multiplier inequality with Fourier-azimuthal mode weights; Schur complement elimination; `n₋ = b` test.
## Gaps in previous `continuum#114`
1. Exact DSS profile equation and decay exponents approximated, not verbatim
2. Certificate architecture (48 params, 866 conditions, 14 stages) unknown
3. Scale (1.36 TB, 80,670 files, 8× H200, 153 source files) not captured
4. Audit infrastructure (1,012-file function-by-function Lean audit) not known
5. Julia re-verification only 38% complete (328/866) — no finished independent check
6. CUDA numerics problem (untrusted exp/cuBLAS) and its solution undocumented
7. Open issues revealing known gaps (#26-29)
8. Fractional NS variant (α=501/500) and `fluid_lean` Euler/Boussinesq formalizations missed
## Top 5 Breakthroughs Unlocked
1. **Exact DSS profile equation + decay rates** — reproduction starts from precise residual
2. **866-condition roadmap** (Julia STATUS.md) — exact schema for independent verification
3. **CUDA untrusted-compute methodology** — proven approach for GPU math library error bounds
4. **Coercive estimate blueprint** — multiplier inequality + mode_azimuthal_gain + tree Schur elimination (n₋=b)
5. **Certificate data catalogued** — exact file list, sizes, SHA-256 hashes; unpack procedure documented
## Host Capability
julia: NO | flint: NO | python-flint: NO | arblib: NO | gh: YES | hf: YES | CUDA: present (no H200)
**SOP-19:** 4/7 pillars hit. Output: `SOP19_INTERPOSITION.json`. **LPI-346:** gate script exists; not run (no julia/flint).

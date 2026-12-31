# VIBE_NANO_MOBIUS_RECEIPT — lianglongwu01/fused-mobius-transformer (T0, LPI-346)

- Repo: github.com/lianglongwu01/fused-mobius-transformer @ `352bff0ee5e6f6613c00fd1a0af861699cca95fd`, MIT, 10 commits, 1 star. Cloned + fully read (README, both Triton kernels, all bench/exp files, 15 results JSONs).
- Core operator (verbatim from kernel + source paper Eq. 3.5/Sec 3.3): Möbius gyroaddition `y = [(1−‖p‖²)x + 2(1+⟨p,x⟩)p]/(1+2⟨p,x⟩+‖p‖²)` with `p = V·tanh(γ‖F‖/2V)·F/‖F‖`, V=0.40, state on sphere ‖x‖=√D — i.e. the SO⁺(D,1) Lorentz-boost conformal action on the celestial sphere S^{D−1}; Jacobian = conformal factor × Householder reflection, pointwise cond. number 1, κ_conf=((1+V)/(1−V))²=5.44×.
- Headline claims (results JSONs cross-checked, match README): enwik8 9.9M, 3 seeds, 50s iso-time — M3 (Möbius+Damped/NoPE+Muon) 2048-BPC 1.9906 vs M2 (RMSNorm+RoPE+Muon) 2.8341; LR sweep proves collapse is not an LR artifact.
- Honest negatives (author's own): ~90% of the 8× collapse fix comes from the damped decay bias, NOT Möbius (Möbius-only still collapses +0.535); "Möbius kills outliers" busted; 50+50 warm-unroll fails vs baseline; origin 101-page paper is self-described LLM-generated draft with no validity claims.
- SOP-9: branches = main only; PRs = 0; issues = 0; releases = 0.
- SOP-10: 6 public repos by lianglongwu01; 2 relevant siblings — selective-nope-lastkv (fused ragged Triton KV kernel, 17.4× KV cut) and zero-fixpoint-banach (spectral contraction + Lean Banach proof draft, not compiler-checked).
- SOP-18: NESTED_LINKS_DAG.json written — links to evaccorp/spinor_loop_transformer (PDF extracted), Zefan-Cai/LastKV (476★), 4 HF models + collection + blog; no arXiv links exist.
- SOP-19: interpose_hits.json — 5/7 pillars hit (architecture_silicon 7, pure_math_formal 3, optimization_quantization 2, +2 weak lexical); Bayt al-Hikma correctly missed.
- Pillar (a) verdict: STRONG conceptual convergence (paper derives PSL(2,ℂ)≅SO⁺(3,1)→LLG on S², Cayley retraction) but exact-operator OBSTRUCTION: archive has zero mobius/gyrovector/lorentz nodes; nearest is associative Cayley SU(2)≅S³ holonomy vs non-associative gyroaddition.
- Kill gates for gpt-6.3-astra: H1 ≥50M-param iso-FLOP Möbius-vs-RMSNorm ΔBPC≤−0.05; H2 dissection attribution; H3 V-sweep must show κ_conf-monotone stability incl. V=0.9 collapse; H4 independent 17.4× KV replication; H5 kernel = Lorentz boost to <1e-12; H6 unrolling must not beat R=1.
- Artifacts in portal dir: MOBIUS_PORTAL_DOSSIER.md, NESTED_LINKS_DAG.json, interpose_hits.json, this receipt. /dev/shm clones removed; PYCACHE=0.

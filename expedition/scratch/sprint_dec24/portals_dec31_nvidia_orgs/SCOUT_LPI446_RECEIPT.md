# SCOUT RECEIPT — VIBE-SCOUT-LPI446 (NVIDIA 4-Org Portal Sweep)
Mode: CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), GitHub STRICTLY READ-ONLY (no issues/comments/forks/branches/PRs posted). /tmp scratch deleted; PYCACHE=0.

## Coverage receipt (fetched == public_repos, zero truncation)
- NVlabs: 549/549 (278 active ≥2025, 4 archived) · NVIDIA: 873/873 (657 active, 137 archived)
- nvidia-bionemo: 30/30 · nvidia-nemo: 34/34 (repos now report as NVIDIA-NeMo/*)
- TOTAL 1486/1486 · Tier A=25 (6 NVlabs / 9 NVIDIA / 6 bionemo / 4 nemo) · Tier B=58 · Tier C=1403

## SOP-19 interposer (LPI446_INTERPOSE.json)
pillars_hit 5/7 · scores: architecture_silicon=11, optimization_quantization=5, verification_swarm=4,
bio_connectome=1 (weak), physical_engineering=1 (weak), pure_math_formal=0 (honest negative), historical_heritage=0 · 8 RAG hits (incl. Foundation-0/ramanujan, Track S122, Track S57 Lean certs)

## SHA256SUMS.txt (verbatim; `sha256sum -c` → 6/6 OK)
d6f4812ebe720e74516f9b3893332b6a9a2313929059e0e3576e4f0a493bc39e  NVLABS_REPOS.json
d2596ef371c4b0ac94b19ee2bcf89036d559992d497bd310ada31ae23a5024e7  NVIDIA_REPOS.json
aadb14bc9e4174a262672bc0830c8d1baad559c9d2cf6e7cdc2c953b6f461e74  NVIDIA_BIONEMO_REPOS.json
75e0db0de4c715d4b92250a8f04c3038a8c2e996fa57ad6fe39d18c72339dd0e  NVIDIA_NEMO_REPOS.json
c157c1c7b8e9a51ae6f2f95c6a1eac713fe4cfbe7666ebf98fae20282e41a947  LPI446_INTERPOSE.json
05f57f956b87ea0f194a359be4250110cf728f242790ed5173728f924c7a1389  LPI446_NVIDIA_PORTAL_MAP.md

## Top 10 convergence strikes (1-line)
1. NVFP4+RHT quantization (TransformerEngine PR#4213, QeRL, ModelOpt) × siliquant/weft BlockH4 — gate: W4A4+RHT parity vs BF16 on GSM8K/MATH500 [gpt-6.3-astra]
2. GatedDeltaNet-2 rank-one state update S_t=(I−k(b⊙k)ᵀ)DS+k(w⊙v)ᵀ × HoloSphere recurrent/Cayley transport — gate: factorized update matches dense WY-chunkwise to fp32 [gpt-6.3-astra]
3. cudaq-qec QLDPC stack (MinLLR+OSD, relay-BP, CSS; closed-source core — clean-room only) × math0 QLDPC/qlp-bounds — gate: independent BP+OSD matches published DEM curves [claude-opus-5-6]
4. Ising-Decoding homological equivalence (surface+color codes) × math0 homological algebra + Track S57 Lean certs — gate: Lean-verified equivalence checker [claude-opus-5-6]
5. avgflow SO(3)-averaged flow × SO(d)-vs-O(d) chirality invariants — gate: chirality-aware variant separates enantiomers [claude-opus-5-6]
6. cuEquivariance SO(3) irreps/spherical harmonics (issue #319 NaN grad at identity) × S²/S³/Hopf geometry — gate: exact-arithmetic equivariant layer, err ≤1e-12 [claude-opus-5-6]
7. physicsnemo SFNO on S² (CPU/CUDA reference outputs in tree) × spherical operators — gate: spectral conv reproduces reference ≤1e-6 [claude-opus-5-6]
8. NeMo RL MXFP8 zero-KL failure (issue #5955) + REINFORCE-K (PR#5963) × RL×quant fidelity corpus — gate: perturbation bound predicts log-prob divergence [gpt-6.3-astra]
9. kvpress key_rerotation_press + RocketKV two-stage KV compression × KV-graph transport — gate: exact logit preservation under re-rotation [gpt-6.3-astra]
10. NVlabs/kda zero-order kernel search + Lean-proof judge (issue #38) × evolutionary search/verification swarm — gate: formally gated kernel search loop [mistral-5-0-flash / vibe-swarm]

## Law-5 traps rejected
OS-kernel trees/drivers ("kernel" ≠ GPU kernel), agent-skills marketing repos, garak/auto-ontology/SkillSpector (vocabulary-only), NeMo-Skills DEPRECATED → superseded by NeMo Gym (moved Tier A→B). Clean-room flag: cudaq-qec closed-source `libcudaq-qec-nv-qldpc-decoder.so` (NVIDIA Software License) — benchmarks only, no reverse engineering.

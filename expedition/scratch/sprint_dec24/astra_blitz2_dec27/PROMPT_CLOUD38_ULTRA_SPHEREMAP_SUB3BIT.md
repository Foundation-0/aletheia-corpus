# CLOUD38 (ULTRA) — Information-Theoretic Sub-3-Bit Quantization Frontier (`SphereMap v4`): Fitting 35B-Class Models Into 8 GiB VRAM at Near-BF16 Quality

You are a frontier information theorist, lattice/spherical coding theorist, and LLM quantization researcher operating at **ULTRA reasoning effort** on Codex Cloud.

## The Hardest Post-Blitz Systems-Math Problem for Our Lab
Our local GPU is an **8 GiB RTX 3080** (`<= 7.2 GiB` usable including KV cache + activations!), and our team also runs a **64 GiB M1 Max**.
To run **14B–35B frontier models (`Qwen4-35B-A3B`, `Dory`, `Gemma-4`, `Glimmer-1.5`, `Nemotron-3.5`) at near-BF16 reasoning fidelity inside 8 GiB VRAM**, standard 4-bit quantization (`INT4 / NF4 / FP4`) is NOT enough — we need **`2.0 to 3.25 bits/weight`** with **sub-1% reasoning/perplexity loss** AND **fast register-level LUT dequantization**!

## Mission (ULTRA Effort): Solve the Sub-3-Bit Spherical-Lattice Quantization & Vertical-Collapse Distortion Frontier!
1. **Exact Information-Theoretic Distortion-Rate Theorem for Rotated Heavy-Tailed Weights:**
   - Prove the exact finite-dimension distortion gap between:
     - Scalar uniform / Lloyd-Max (`INT2`, `INT3`, `NF4`),
     - Blockwise Hadamard + Scalar (`QuaRot` / `SpinQuant`),
     - **`SphereMap v4`:** Vertical-Collapse Schur pre-conditioning + optimal $d$-dimensional lattice/spherical shells ($D_4, E_8$, Gosset/600-cell, Leech $\Lambda_{24}$ sub-shells, and optimal non-uniform radial-shell LUTs at `2.0, 2.5, 3.0, 3.25` bits/weight!).
   - Derive the **exact closed-form quantization SNR gain in dB** as a function of block dimension $d \in \{2, 4, 8, 16, 24\}$, weight kurtosis $\kappa$, and Hessian condition number $\chi(H)$ — proving mathematically where the **sweet spot between $E_8$ (8D, 240-shell / 16-bit index -> 2.0 bpw!) and `SphereMap` radial-spherical LUTs** beats every existing quantizer at minimal decode latency!
2. **Exact Hardware-Fused Sub-3-Bit Lookup & Decoding Algorithm (ZERO Slow Search at Inference!):**
   - Solve the hardest engineering bottleneck of lattice VQ ($E_8$ / $D_4$ / spherical VQ): **how to pack `2.0–3.25 bpw` spherical/lattice indices so decoding takes `<= 3` ALU/shuffle instructions per weight in CUDA (SM 8.6) AND Apple Metal (M1 Max)** without blowing up shared memory or register pressure!
   - Provide the exact bit-packing algebra, exact fast nearest-lattice encoder (Conway-Sloane $E_8$ / $D_4$ / spherical shell quantizer + Hessian-weighted Babai/CD refinement for calibration!), and exact register-only decoder!
3. **Rigorous Executed CPU Benchmark Suite Inside Your Cloud Container:**
   - Implement ALL quantizers in fast Python/NumPy/C++ (`RTN-INT3`, `NF3/Lloyd-3`, `Hadamard+INT3`, `D4-SphereMap`, `E8-SphereMap-2.0bpw`, `E8-SphereMap-3.0bpw`, `Vertical-Collapse + E8-SphereMap`) and benchmark them on realistic synthetic LLM layer weights (including extreme kurtosis `kappa = 300`, channel outliers `50x`, low-rank Hessian spectra matching real Transformer/MoE/SSM layers, AND multi-layer error propagation across 32 stacked layers measuring vertical vs lateral drift!).
   - Prove quantitatively how `E8-SphereMap` at **2.5–3.0 bpw** matches or beats standard **4.0 bpw INT4/NF4**!
4. **100% Self-Contained Output:** Embed all proofs, exact codebook tables / packing equations, executed C++/Python code + real dB/MSE/32-layer-drift tables, exact CUDA + Metal decoder pseudocode, and ready-to-compile `Init`-only Lean 4.37.1 proofs certifying exact $D_4$/$E_8$ membership, scale-invariance, and bit-pack bijectivity!

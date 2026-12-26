# W19-DIFFUSION-PORTAL · LPI-230 · 2026-12-20
[Report](REPORT_W19_DIFFUSION_LAB_BLUEPRINT.md) · [Peel](SOP27_WHY_PEEL_W19_DIFFUSION_BEDROCK.md) · [Verify](scripts/verify_diffusion_operators.py) · [Census](w19_hf_census.json)
Zero weight downloads · zero paid spend · zero bare asserts (AST-audited at runtime).
Census: 44 HF models audited by metadata. dLLM tiers 0.17B → 103B MoE; local 7–8B tier Dream/LLaDA/SDAR/DiffuCoder/Dimple (15.2–16.6 GB bf16; 4-bit on the 3080).
Dream-vs-Qwen2.5 geometry: 7/7 config fields identical (metadata twin; weight ancestry not certified under zero-download).
Continuous: DiT-XL 675M, SiT mirror 836M, Sana 600M, PixArt 611M, SD3.5-M 2.47B, FLUX 11.9–32.2B. Scientific: chai-1, BoltzGen, OpenFold3, Poseidon (Swin PDE), aion.
Operator bridge: 159 exact Fraction checks across 8 families, 0 floats, 0 asserts.
  Tweedie gain = α⁻¹(Σ+λI)⁻¹Σ, λ=σ²/α² · posterior Woodbury · filter monotone/nested · 3-step Schur marginal = direct kernel · FP/probability-flow Lyapunov · Hellinger = ¼ Fisher vs linear readout Hessian 0 · adaLN-Zero J=I at g=0.
  3× parity: -I -B / -I -O -B / -I -B -W error → 1441 bytes, SHA-256 dad12eab…eae65, byte-identical.
Training (exact FLOPs, stated TFLOP/s): D1 lean sweep 3.848e18 → 2.672 h / $12.13 on H200; 53.4 h on the 3080; 356 h on M1 Max.
D2 sweep 4.147e18 → 2.880 h / $13.07 on H200; 57.6 h on the 3080; 384 h on M1 Max.
Portal interpose: 5/7 pillars hit, RAG available, 8 hits (pure_math 3; architecture/bio/quant/physical 1 each; verification/heritage 0 → N/A).
Peel bedrock: diffusion = well-posed inverse problem (exact resolvent/Schur/¼ Fisher); AR = well-posed factorization (exact chain rule, irreversible commit, KV cache). "Closer to reality" is aesthetic; the falsifiable version is Exp 2.
Top-3 Stage-1: (1) local 0.68 GB dLLM probe + Dream/Qwen ancestry test; (2) 25–50M AR vs MDLM vs BD3LM innovation sandbox ($12.13); (3) 15–25M flow DiT on NS-64²/S² ($12.03).
Kill gates pre-registered in report §6 (K1–K5 per experiment).
Reproduce: `python3 -I -B scripts/verify_diffusion_operators.py` from the campaign directory.

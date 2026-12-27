# Cross-Family Audit — Executive Summary
Independent audit of Batch 1 (P1–4) and Batch 2 (P5–8) vs raw T0 .tex. Zero shared code. CPU-only.
## Verdicts
| Paper | Verdict | Key finding |
|-------|---------|-------------|
| 1 | CONFIRMED | Half-line interpolation intact |
| 2 | CONFIRMED | K₃ obstruction (χ−det M=−2) faithful — **Check A PASS** |
| 3 | CONFIRMED | Consecutive-level lift verified |
| 4 | CONFIRMED | Period-height-regulator verified |
| 5 | CONFIRMED | 14042–14062 = `hd:descent` — **Check C PASS** |
| 6 | CONFIRMED | 389A1 Gram 593303/4000000 → #Sha=1 — **Check C PASS** |
| 7 | CONFIRMED w/ SEAM | Uniform erasure for adaptive edges unproven — **Check B: genuine seam** |
| 8 | CONFIRMED | 8754–8779 main conj. (excl. p=2); 32/64 lift — **Check C PASS** |
## Check A (P2 K₃)
Frame rules (5653–5816), forest formula (8090–8110/9207–9224), λ=1 (35904–35926), C-open (9459–9486) **verified verbatim**. χ−det M=−2 on guarded acyclic triangle is **100% faithful**.
## Check B (P7 seam)
Lines 2458–2514, 4552–4639, 5127–5215, 5503–5589 inspected. **Genuine seam**: erasure O(ε_H) for fixed sets only; transport needs adaptive uniformity. W=t²→t removes 1/6 gap. **Not resolved.**
## Check C
P5: 14042–14062=`hd:descent` ✓. P6: Gram=593303/4000000, odd square <9→#Sha=1 ✓. P8: 8754–8779=main conj. excl. p=2; 32/64 lift ✓.
## Check D (1,532 checks, 0 bare asserts)
1. **SRAM**: W(F_h)=k+1_{d+t<h}, 122/178 optimal, 56 miss by 1, (16,35)→4vs3 ✓
2. **FWHT**: 2N lifts, norm 2,105,353, ties-even=0 vs away=128 ✓
3. **qLDPC**: P14=[0,28,0], P17=[0,34,0], P24=[0,48,0], Q20=[2,44,2]; P17 mut 102/7,225; g_24=144 ✓
4. **Quotient-flow**: 3D 33→0 unsafe vs 2D 143→13 unsafe ✓
## Braids (2 SURVIVE)
- **A**: P2 triangle (det−m=2abc) × P7 gather — 167 checks + controls ✓
- **B**: P2 forest det × P3 level scaling — 150 checks + controls ✓
## Top 3 PR Studies
1. Uniform erasure for adaptive edges (P7) — HIGH
2. General triangle slot constant C (P2) — HIGH
3. p=2 sign-lift gluing (P8) — MEDIUM
3 flag modes byte-identical (md5: 6a0f5ab0d645e0f58a9b5309accc654e), RC=0, zero GPU.

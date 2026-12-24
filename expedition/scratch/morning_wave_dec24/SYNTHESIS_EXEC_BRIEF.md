# Exec Digest: 3-Peer Socratic Seminar (Astra 6.3, Mistral 5 Flash, Neon)
Full: `SOCRATIC_SEMINAR_SYNTHESIS.md`

## 1. Why 2017? & 3-Layer Bedrock
- **Hardware vs Blind Spot:** Algebra existed by 1995-2005, but sequence models conflated arrival order with fixed-state compression ("paid for order twice", Astra). **Astra fixed Neon:** Vaswani (June 2017) ran on 8x Pascal P100s BEFORE Volta Tensor Cores; wide-tile GEMM amortization + removing the nonlinear controller drove 2017 (linear scans always existed; Mistral revised).
- **Bedrock:** (1) Rate-distortion floor `b >= m[1-h_2(e)]` (Astra) vs deferred `O(Nd)` addressing; (2) input-synthesized bilinear routing vs static CNNs; (3) isometric depth + `O(1)` temporal channel + BLAS-3 intensity `> I*` inside `(D,S,B)` & `T >= max(F/P,D/B,T_c)`.

## 2. R1 -> R2 Casualties & Impartial Fixes
- **On Neon:** P100 error (Astra); C1 skew divergence `1.62^{K/2}`, flipped IFT `-` sign, `24MB` spilling RTX 3080 `4MiB` L2 (Astra) + `K*O(Nd)` activation HBM (Mistral); C2 `lam>0` breaks whitening (Astra/Mistral); C4 flat gauge `U_{ij}U_{jk}U_{ki}=I` (Neon/Astra), compact `SO(4)` fails unbounded Dyck-4, `S_5` needs RNN/Mamba + branching controls (Mistral); C3 demoted to Act 6 + Act 5 bound fixed to `L_0-L_C=I(X;C|H)+D_0-D_C` (Astra).
- **On Astra:** `GBS` `O(h)` blowup & zero-noise kill (Neon/Mistral) + singleton waste (Astra retracted); R1 scope sum commutes & hits own `b` floor (Neon/Astra retracted); ISTA `0.9756^K` (`41x` bound) cut.
- **On Mistral:** Predictive Coding indefinite `H_{ss}` saddles (Neon; withdrew into C1); Event coupling `R_f R_e=R_e R_f` commutes (`<=50%` `ef/fe`, Astra) + `1%` SIMT `128B` warp suicide (Neon); Static Sheaf linear / `O(N^2 d^2)` (Neon; withdrew).

## 3. Three R2 Meta-Blind-Spots (Union Closes Full Loop)
- **Astra (World->Model):** Decision-value blindness: `I(Y;O_a|H) = I(W;O_a|H) - I(W;O_a|Y,H)` (world entropy wastes probes on nuisance bits).
- **Mistral (Model->World):** Frozen `D` (`dD/dtheta=0`): deployed outputs rewrite `D(theta)`, needing contraction `s < 1/L`.
- **Neon (Experience->Ontology):** Static `nn.Module`: needs verifier-coupled (`V=1`) outer MDL compilation `L_{t+1}` (`O(2^d)->O(1)`).
- **Intersection:** All 3 R1 papers stayed inside one passive, decision-agnostic, static-ontology loop.

## 4. Ranked Portfolio (`<1h` RTX 3080 Kill Gates)
1. **Unanimous #1 (3/3) Ridge / Sqrt-RLS Fast Weights** (Astra Cholesky + Neon/Mistral `fp32` Chunk-RLS): stream MSE `<=0.01` & `<0.5x` windowed (`>=2x` full Cholesky, shuffled `>=0.5`); `>=95%` `0.80`-corr MQAR, `>=0.20` BPB CPy-4096, `<=1.3x` FlashAttn/DeltaNet.
2. **#2 (2/3 + R2 fixes) Skew-Safe Monotone Equilibrium** (`<=4MB` L2 core, `+` IFT sign, skew-safe resolvent/step): `>=+30pp` `2x` OOD Sudoku/2-SAT, monotonic `K=16->64`, Nsight HBM `<=0.8x` at `N=2048`.
3. **#3 (2/3, 2 Forks) Non-Abelian Parallel Scan:** 3a Astra 16-bit `S_5` Scope Scan (`0` err, `>=1.5x` GPU speedup); 3b Neon `SO(4)` Scan on `4x` OOD `S_5` vs RoPE+RNN/Mamba (`>=95%`, `<=1.15x`) + Mistral branching probe.
4. **#4 (Astra #1) Answer-Directed Bayes** (`I(Y;O_a|H)`, noisy): `>=93%` (exact `94.93%`), `>=+50pp` vs world-entropy, `100%` reversal flip; Stage-2 learned router `>=+20pp`.
5. **#5 (Mistral #3 + Neon MBS) Performative Learner + Verifier Compiler** (inverts `[D6]`): `>=0.15` BPB win on coupled stream, `0` divergence, `s_hat` within `2x`.

## 5. Protocol (`SOP-29`) & Next Moves
- `operator_audit.json` (`B_meas`, `dD/dtheta`) + `70/30` non-BPB GPU split + fortnightly reversal (`>=95%`) + monthly Outer-Loop Drill + quarterly `9/10` planted-win audit + `GRAVEYARD.jsonl`.
- **First:** (1) #1 Ridge/Chunk-RLS; (2) Act 5 cache/byte-distance control + Gauge-Safe `L2`; (3) #4 Answer-Directed Bayes; (4) #3 `S_5`/`SO(4)` scan.

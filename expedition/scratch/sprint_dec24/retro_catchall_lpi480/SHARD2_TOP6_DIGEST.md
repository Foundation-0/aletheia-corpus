# SHARD2 TOP-6 DIGEST — Fast Layer-3 Pre-Digest for Grok 4.7 Why-Peel
- Sprint: `sprint_dec24` / LPI-480 retro catch-all → `grok47_blitz_lpi482`. Target: ≤2 min deep Layer-3 Why-Peel.
- Sources (line cites are to these files): `retro_catchall_lpi480/LAYER1_COLLISION_MATRIX.md` (L1), `SAVANT_SHARD2A_ML_DISCOVERY_MAP.md` (2A), `SAVANT_SHARD2B_PHYS_DISCOVERY_MAP.md` (2B).
- L1 context: 74,835 pairs evaluated; 15,585 cross-pillar exact-operator pairs; top-25 rows are dominated by `architecture_silicon ↔ pure_math_formal` (L1:10-35).
- Oracle: `grok47_blitz_lpi482/shard2_quick_oracle.py` — CPU-only, Python 3.14.8 stdlib, **0.03 s** (budget 10 s), exit 0, **3/3 claim bundles survive falsification**.

## Exact CPU Oracle Output (verbatim)
```
[PASS] TEST1 Shard2B retraced-damping amplification (41/16 witness)
       ||Re1||^2 = 41/16 (claim 41/16>1: True); tr=1, det=3/16, rho(R)=3/4<1 exact: True;
       I-R^T R = U^T(H-DHD)U exact: True
[PASS] TEST2 Shard2A GL(d) gauge floor = nuclear norm ||QK^T||_*
       nuclear=108.154286980696; product at balanced G*=108.154286980696 (match: True);
       logit invariance max|diff|<=1e-9: True; min product over 300 random G=121.325215 >= floor: True;
       product at G=I=123.995968 (gauge gain x1.1465)
[PASS] TEST3 Shard2B section-carry cocycle: no normalized section is carry-free
       b in {2,3,4,5}: 700 normalized sections enumerated exhaustively; cocycle violations=0;
       sum_x c_s(x,1) != s(1) or not ===1 mod b: 0; carry-free sections found=0; non-integer carries=0
VERDICT: ALL 3 CLAIM BUNDLES SURVIVE EXACT/Numerical FALSIFICATION
```

## Top 6 Unpulled Blind Spots / Cross-Pillar Collisions

### 1. The admissible congruence group is the real object — attention kernels ↔ retraced-transport defect (2A×2B, oracle-backed)
- Collision: 2A's 0-FLOP $GL(d)$ gauge $(W_Q,W_K)\mapsto(W_QG,W_KG^{-\top})$, nuclear-norm floor $\inf_G\|QG\|_F\|KG^{-\top}\|_F=\|QK^\top\|_*$, RoPE commutant $(\mathbb R_{>0}\times SO(2))^{d/2}$ is the *same operator class* as 2B's retraced damping $R=U^{-1}DU$ with metric defect $I-R^\top R=U^\top(H-DHD)U$: a coordinate change re-measures conditioning, and only the centralizer/commutant subgroup is admissible.
- Cites: 2A:19 (Exec #1), 2A:120 (C2), 2A:220 (U1), 2A:312-332 (L3/L4 "single highest-leverage surprise"); 2B:19 (Exec #1), 2B:71 (C1/C2), 2B:92 (U1); source witnesses `DEF_CERT_STABILITY_STUDY.md:27971-27974`, `NS_RATCHET_REPORT.md:31220-31383`.
- Why unpulled: `kernels#124` sealed on headline G2 FALSIFIED; 2B ratchet sealed `NO_FORCED_LINK`; the shared operator never typed onto one row.
- Oracle: TEST1 + TEST2 PASS (41/16 exact; floor matched to 12 digits; 300/300 random $G$ above floor).
- Kill gates: real heads with $\Gamma_{\rm skew}<5$ after key-centering kill the $GL(d)$ branch (2A:220); two-pass norm *sufficiency* still open (`DEF_CERT_STABILITY_STUDY.md:28100-28105`).

### 2. Local certificates cannot decide global closure — graph memory ↔ order-invariance ↔ section carry (2A×2B, oracle-backed)
- Collision: 2A's pairwise typed-edge impossibility (3-node $G_1/G_2$ counterexample; pigeonhole $2^{n^2}>n^2k$, $n\ge3$; #112 72/72 isolated → 50/72 end-to-end) collides with 2B's exact observation bound $A^*(Z)=\sum_z\max_y\Pr(Z{=}z,Y{=}y)$, order-invariance cap ≤1/2 balanced accuracy, and the section-carry no-go — one obstruction: local features ≠ global closure/commutant.
- Cites: 2A:152 (C5), 2A:19 row 6, 2A:253 (U4); 2B:26 (Exec #8), 2B:71 (C3/C5), 2B:107 (U4); `SWARM_UNIVERSAL_DEFECT_REPORT.md:30106-30163`.
- Oracle: TEST3 PASS — 700 normalized sections ($b\in\{2,3,4,5\}$) exhaustively enumerated: 0 cocycle violations, $\sum_x c_s(x,1)=s(1)\equiv1\pmod b$ always, 0 carry-free sections.
- Kill gates: any pairwise/marginal classifier separating $G_1$/$G_2$ (impossible); any order-recovery claim from bags/counts; any normalized carry-free section.

### 3. Proxy metric ≠ decision variable — KL/NLL/PPL inversions ↔ evaluation-inversion law ↔ receipt-scope overclaim (2A×2B)
- Collision: 2A's exact $\Delta\mathrm{NLL}=\Delta\mathrm{KL}+\Delta r$ (Gemma norm-only: PPL −11.46% while KL +82.77%) is the same inversion as 2B's $CE(Q)-CE(T)=KL(T\|Q)+(E_{P_{true}}-E_T)[\log(T/Q)]$ (quantized model beats its BF16 teacher on raw PPL 172.391/175.357 vs 185.371 while losing KL/Top-1/Top-5), plus emad's receipt-scope overclaim (public receipt 46 modules/2,549 declarations vs local 227 files/79 reachable).
- Cites: 2A:163 (C6), 2A:19 rows 4/10, 2A:62 item 3, 2A:285 (U7); 2B:30-40 (anomaly 6), 2B:24 (Exec #6), 2B:117 (U6); `EMAD_PHYSICS_ADVERSARIAL_TOMOGRAPHY.md:8240`.
- Why unpulled: each study graded on one split-space metric with binary KEEP/PROMOTE; the inversions were read as failures, not as metric geometry.
- Kill gate: the 5-gate audit (realized-token NLL, full KL, post-rounding invariant, end-to-end chain accuracy, matched nulls) on every promoted claim (2A:285).

### 4. One dynamic-range law across kernels, grid-worlds, and PDE thresholds (2A×2B; LoopedWSP leg is tangential)
- Collision: a single "condition number × exponent" obstruction spans (i) `kernels#124` single-exponent floor $\ge\tfrac12 R\,2^{-B}$ for $R>2^{B-53}$ (`ozaki_k6` 1.255e-10, 0.00% flips at $\kappa=10^7$; fused k6 = 644 FLOP/B, true T4 ceiling 8.5-10.5× not 2.3×), (ii) LoopedWSP parabolic lifting $\mathrm{ulp}(400\sqrt8\,s^2)=256$ at $s=1377.7$, first tie $s=1388$, catastrophic inversion $s=2049$ — a game-AI/grid-world portal orthogonal to attention kernels, (iii) 2B's exact dwell-32 threshold ($4\|M\|^2<1$ iff integer $\tau\ge32$) and sharp $4/81$ barrier, both proved by exact rational sign brackets (Descartes/leading-minor classifier).
- Cites: 2A:19 row 2, 2A:110 (C1), 2A:62 items 1/6; 2B:20 (Exec #2), 2B:71 (C6), 2B:97 (U2); `NS_EQUILIBRIUM_RESOLUTION_HORIZON_MONOGRAPH.md:10909-11188`.
- Kill gates: any single-exponent $B$-bit scheme with inlier error $<\tfrac12R2^{-B}$ at $R=10^3$ and all products exact; any $\tau\le31$ with $4\|M\|^2<1$; any $\delta>4/81$ invariant radius.

### 5. Exact bit-width lower bounds vs shipped layouts — information floors nobody priced (2B×2A)
- Collision: 2B's TRI lower bound **629 bits** ($2^{628}<1055^{62}\cdot63\le D\le1057^{62}\cdot65<2^{629}$) vs the working layout's reserved **3,759 bits**; 640-bit code corrects 1 flip and rejects 2; SKI fixed width $\lceil\log_2 m_y\rceil$ vs conditional entropy (masses $(2,1,1)$: $3/2$ bits entropy vs $2$ fixed bits); catalytic optimum 792 bits at 793 steps — collides with 2A `kernels#112` flat 3,178,189,824 B graph memory across 16K..512K: shipped state layouts sit ~6× above their own information floors and the gap was never typed as an operator.
- Cites: 2B:22 (Exec #4), 2B:23 (Exec #5), 2B:71 (C4/C7), 2B:97/102 (U2/U3); 2A:19 row 6, 2A:205 (C10); `SWARM_TRI_OPERATOR_REPORT.md:27581,27608`, `NONERASING_SKI_REVERSIBLE_GRAPH_THEORY.md:16049-16075`.
- Kill gates: any state summary storing $<\log_2 D$ bits for the same answer classes; any "bits = conditional entropy" worst-case rollback claim.

### 6. ORTHOGONAL TANGENTIAL STRIKE — the discovery pipeline itself is silently lossy and mislabeled (meta, 2A×2B)
- Collision (orthogonal to both content axes): `split_shard2.py:45-60` (`CAP=4_400_000`, no `else` branch) **silently dropped 462/993 manifest files (46.5%)**; the mission-named `vibe_swarm_ski_eshkol/SOP27_WHY_PEEL_SKI_ESHKOL.md` contains GPU_STRIKE5 quantization content, not SKI/Eshkol, so keyword search lands on the wrong file; three coexisting unreconciled upper bounds for the same folded-seam 3-AP constant ($C\le2.504481$ vs $C<2.50326998790$ vs $C<2.50325689500$); 2A's shard is missing 12 LPI IDs (367, 371, 380-389) and `kernels#124` has 0 occurrences.
- Why highest-leverage: every other row's evidence base inherits these silent drops; any Layer-3 peel citing shard content must first re-verify provenance.
- Cites: 2B:6-13 (§0), 2B:30-40 (anomalies 7/8), 2B:27 (Exec #9), 2B:112 (U5); 2A:11-17 (§0).
- Kill gates / actions: re-run the split with an `else`-branch log; diff manifest vs both shards; reconcile the three 3-AP bounds by exact Collatz–Wielandt replay before citing any; fix the misnamed file routing.

## Suggested 2-Minute Peel Order
1 → 6 → 2 first (oracle-backed, exact witnesses in hand), then 3 → 4 → 5. Deepest single spine per both shards' own HUNT-4 peels: *track the exact defect of the map you used to look at the object* — gauge/commutant defect (row 1), closure/fiber defect (row 2), metric/proxy decomposition (row 3), exponent cliff (row 4), bit-width floor (row 5) — with row 6 as the provenance precondition for all of them.

# LPI-239 | Tidepool | Stage 3 build contract

**Status: LOCKED_FOR_STAGE3** | 2026-12-21 | Final arbitration

Read SPEC_LPI239_R1_ASTRA_ARCHITECTURE.md as the base. This file overrides every conflict and incorporates all binding Round 2 changes. No further arbitration. D1 B keeps the original speed test measurable, D2 A isolates signed transport from brake learning, D3 A groups related steps across shards. New cutoffs below are preregistered engineering decisions. No Stage 3 results are implied.

## 1. D2 A | Replace only the input to m in section 3.3

At each scan keep section 3.2 exactly. For both heads h, all sites including observations, use the same fixed block rotations R, head slices q of U x', w_j=(1+o_j)/2 and pressure columns. With N=64 define

~~~
u_jh = R_jh B(q_jh)
M_h = sum_j w_j u_jh / N
mu_ih = R_ih^T M_h = sum_j w_j R_ih^T R_jh B(q_jh) / N
mu_i = concat(mu_i0,mu_i1)
t_i = ell_i + 4 p_i + C_i + mu_i
m_i = s(t_i)
~~~

Gain exactly 1. No beta factor, learned gain or second injection into y. Signed context survives sign flips that preserve the Gram whenever the weighted sum changes. The query side is a fixed position rotation. There is no separate content query or attention score here.

Reverse at each scan after collecting both branches of bar_m. All += operations accumulate into existing adjoints. Use FP64 for head reductions in ascending site order. Treat casts by the base straight-through numerical convention.

~~~
e_i = bar_m_i .* (1+t_i.^2).^(-3/2)
bar_ell_i += e_i     bar_p_i += 4 e_i     bar_C_i += e_i
bar_mu_ih = slice_h(e_i)
bar_M_h = sum_i R_ih bar_mu_ih
bar_u_jh += (w_j/N) bar_M_h
bar_w_j += sum_h dot(bar_M_h,u_jh)/N
~~~

Specifically, with Z and bar_S from section 4.3 the combined column derivative is Z_:j + (2 w_j/N) bar_S u_jh + (w_j/N) bar_M_h. Add the pressure contribution sum_h u_jh^T bar_S_h u_jh/N to the shared weight derivative. w is held fixed after checking its derivative. For the combined column derivative use once

~~~
a_jh = R_jh^T bar_u_jh
b = (1 + dot(q_jh,q_jh))^(-1/2)
bar_q_jh += b a_jh - b^3 q_jh dot(q_jh,a_jh)
bar_U += sum_j concat_h(bar_q_jh) x'_j^T
bar_x'_j += U^T concat_h(bar_q_jh)
~~~

Then reverse x' as in section 4.2 including the conditioning and initial bank paths. R is constant. The two transpose operations above cover both RoPE roles. Keep full six-scan BPTT and all original controller derivatives. Use saved pre-m, reuse U_c, stream M and its adjoint in scratch [2][32] doubles each, cast unrotated mu once to FP32. No tape growth. Charge actual mean, scale, pair rotations, injection and reverse loops. Round 2's dense rotation estimate overcounts block RoPE. Forward uses 4096 weighted MACs, 64 scalings, 2048 two-coordinate rotations (4 multiplies and 2 adds each) and 4096 additions per scan.

**FD receipt.** Ran the 20-line /tmp/lpi239_r3_mu_fd.py using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, exit 0, then deleted it. NumPy default_rng(239), normal q[64,2,16,2], uniform w in [0.5,1), normal upstream e of q shape in that order. Text RoPE, loss sum(e .* mu), FP64 central h=1e-6. Max absolute and L2 error divided by analytic L2 both required <1e-7.

| variable | coordinates | max absolute | relative L2 |
|---|---:|---:|---:|
| q | 4096 | 7.576624e-10 | 1.133127e-8 |
| w | 64 | 5.196145e-10 | 1.148372e-9 |

This isolates the new path. Round 2 reported 87/87 including pressure. Repeat integrated checks in C++.

## 2. D1 B | Exit and evidence

Use the section 3.4 outward FP64 bound including 2^-18 per future step, all motion, norm, tag and failure checks unchanged. Latch the entire canvas at the first k in 2..5 with R_k <= 0.32. Otherwise FULL at 6. No codec consultation before the latch. For text reuse exit logits, smallest byte breaks ties. Compute the top two in FP64 using the four sparse code coordinates and scale 8 on their sum. For each hidden site label CERTIFIED iff gap > 32 R_k (1+2^-17), else UNCERTIFIED. The window label uses the minimum hidden gap. Classify FULL too with R_6=0 but exclude it from all early counts. Images use no byte margin.

Replay every early window from the identical initial bank through six, verifying every continuation and endpoint. Count all site flips, right-to-wrong and wrong-to-right changes, wrong-still sites, CE drift and minimum slack by panel, depth and certificate. Require zero flips at every certified site even in mixed windows. The label bounds decode change under checked continuation. A confidently wrong stationary byte can qualify. G5 therefore tests true labels on exits and G2 remains mandatory. Charge the exit classification in timing, keep replay outside timing.

## 3. D3 A | External restage interface

Reject the old code files. The following is the required stager interface to implement, with a 45 s target on cached inputs. No staging or latency measurement is claimed. Fetch missing shards concurrently, use cached verified copies and process in numeric order independent of completion. Run from the staging root.

~~~bash
cd "$HOME/hf-datasets/lpi239_fable_slice"
"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B stage_lpi239_r3.py \
  --repo DSFFGFG456/fable-5-coding-and-debugging-traces \
  --revision dd283de3f8b7ab5ecb2f4a26a22717f162d71557 \
  --cache data --shards 00000:00254 --workers 16 --split sha256-be64-mod10 \
  --train-min 4000000 --train-trajectories 150 --train-cap 6800000 \
  --val-min 500000 --val-trajectories 20 --val-cap 1200000 \
  --window 64 --exclude 32 --train-windows 4096 --val-windows 512 \
  --visual-root . --out r3
~~~

* Inclusive shard range, no partial snapshot on timeout. Follow section 8.1 steps 1..3 for integrity, review, complete consistent groups, sanitation, exact serialization and framing. Group across all shards by decoded source_trajectory_sha256. Collapse identical steps, reject conflicting groups, retain maximal assistant_step only, ties to smallest (shard,row). Validation iff unsigned big-endian first eight trajectory digest bytes modulo 10 equal zero. No rehash. Sort each split by digest ascending. Deduplicate identical serialized payloads globally before caps, validation first then lowest digest.
* Greedily admit each whole record fitting its split cap, skipping oversize records. Count payload only. Require train >=4,000,000 B and >=150 distinct trajectories, validation >=500,000 B and >=20, combined 5,000,000..8,000,000 B inclusive. Target >=1,000,000 validation bytes and report shortfall. This replaces Round 2's conflicting mandatory 1 MB and Round 1's caps. No fallback split.
* From each serialized assistant line including LF take offsets 0,64,... wholly inside that line. Drop tails. Within each split retain first exact 64 B occurrence in (digest,payload offset) order. Index all 33 overlapping 32 B strings of every retained validation window. Drop any training window matching a validation window or sharing any indexed string. Resolve hash hits by bytes. Independently verify zero exact intersections. Never trim validation before exclusion.
* Require >=4096 train and >=512 validation survivors. Freeze exactly the first 4096 and 512 respectively in round-robin order, one next offset per trajectory per pass in ascending digest order, skipping exhausted groups. Require >=150 and >=20 contributing trajectories respectively in these panels. Epochs shuffle the frozen train panel. Report survivor counts, selected bytes 262144/32768, exclusions and trajectory counts separately. Compute unigram from selected train windows only. Splice predictions into original complete messages for UTF-8 checks.
* Emit code_{train,val}.bin per base with matching .index.jsonl (one object per record with digest, payload SHA256, absolute payload offset, length and assistant [start,end) relative spans), .windows.u64le absolute payload file offsets, unchanged visual files, MANIFEST.json with provenance, cross-tab, counts, rejection ledger, hashes and options, SHA256SUMS covering all outputs except itself. Publish atomically only on success. C++ audit recomputes selection and intersections before scoring. Any shortage invalidates comparison.

## 4. Continuous visual replacement

Replace sprites everywhere including baseline image classes. Use vis2d_{train,val}.f32 little-endian [4096 or 512][16][64], tile, raster patch, raster pixel. Require finite [-1,1]. One patch is one 8x8 grid with N=64 and states on S^63. Shuffle 65536 training canvases by stream 8. Keep section 8.2 waves, replacing missing patches by missing pixels. No new parameters.

~~~
E(v) = v e_0 + sqrt(max(0,1-v*v)) e_1
r = hypot(z_0,z_1)
vhat = clip(z_0/r,-1,1) if r >= 2^-20 else 0 with flag
L = mean_J (vhat-v)^2
~~~

Compute codec arithmetic in FP64 around FP32 banks. Reverse into coordinates 0,1 by 2(vhat-v)/|J| times (z_1^2,-z_0 z_1)/r^3, zero elsewhere and on flagged branch. No visual chord term. Keep terminal target isolation, grid stencil and grid RoPE. Both controls feed E(v) directly for available pixels, row 256 for BOS or mask, use final RMS output as z and same decoder. AR shifts pixels and trains MSE on all sites, fills greedily in raster order. MDLM masks J and trains MSE on J. The tied byte table remains for text. All arms use one mixed checkpoint apiece.

Panel 5 uses first 256 validation canvases in file order, stream 10 draw 0 for 16 uniform holes, plus separate central rows and columns 2..5 stress test. Pool hidden MSE. PSNR = 10 log10(1/MSE) dB, MAX=1, encode perfect as string "+inf". Nulls predict zero or nearest observed pixel by Manhattan distance, ties to smaller site. Report both. No binary accuracy or IoU.

## 5. Storage and execution

| arm component | arrays in logical order | scalars | FP32 B |
|---|---|---:|---:|
| Tidepool encoder each of two | four A[64,64], G,V[128,64], D[64,128], a,b[64] | 41088 | 164352 |
| shared scan once | U,G,V,D[64,64], a,b[64] | 16512 | 66048 |
| Tidepool total | 24 arrays | 98688 | 394752 |
| AR or MDLM block each of two | Q,K,V,O[64,64], G,up[128,64], D[64,128] | 40960 | 163840 |
| tied table and gains | E[257,64], five [64] | 16768 | 67072 |
| each control total | 20 arrays | 98688 | 394752 |

Sections 7.1..7.3 govern offsets, kernels and W4. Align arrays and strides to 64 B. FP32 [site][width/16][16], heads [site][2][32], master [O/32][K][2][16], table first 256 packed plus contiguous special row, contiguous vectors. FP64 U_c,Y [2][32][64], L [2][32][32]. Identity W4 G32 post-training only, 56832 B each. No H128, QAT or iterative pressure approximation.

On 8c/16t use pinned distinct physical cores, no SMT, dynamic teams off. Retain section 8.3 common 4/6/8 thread selection and all eight logical gradient lanes. For training cap simultaneous canvases at four across all arms. Each wave runs lanes 0..3 then 4..7 with a barrier between, worker i owns lanes i and i+4 for i=0..3, immediate complete forward then backward, reuse the same four physical tapes. Remaining workers join reductions, packing and optimizer only. Preserve 8 b_t canvases/update, b_t=1..4 per section 5.3, 512 waves per 256 updates. Accumulate privately by lane then reduce 0..7 once per update. Inference uses all selected workers with static contiguous partitions and no training tapes.

Scan weights 66048 B fit the 512 KiB L2 budget, exceed 48 KiB L1d. Stream 8192/16384 B panels. Eight tapes of 2524928 B total 20199424 B (19.26 MiB), beyond the 16 MiB L3 budget. Four total 10099712 B. Retain eight gradient replicas and four 1 MiB scratch plus four 64 KiB metadata arenas. Total working storage can still exceed L3. Measure misses and tape bandwidth, report logical read+write bytes separately from hardware traffic. No cache-hit guarantee.

## 6. Preflight and pilot

Require all section 9.1 checks including both FD steps and thread parity with the above replacements. Add sign-flip, radial wrong-still and rank-one negative fixtures, variable w FD through both paths and circle gradient FD away from singularities. For p=1..8 compare exact rational LDL^T (square-root-free Cholesky), determinant recurrence and successive bordered Schur inverse on I+S, exact equality on identity RHS. Also retain numeric Cholesky checks. Benchmark FP64 and FP32 FMA throughput, clock, throttling and solve time fraction. Flag >15% solve share, preserve FP64. Retain section 7.1 warm/cold probes and section 9.4 diagnostics, add mu=0 intervention.

Test circle on v=-1+j/100 for j=0..200 and every staged pixel. Perturb clean FP64 codes along each signed coordinate by eps in {0.01,0.05,0.1,0.2}, normalize then decode. Require absolute value error <= eps+1e-12 relative to the original value using the pre-normalization perturbation budget (angular sine <= eps for a unit input). No global Lipschitz claim near r=0.

Keep 720 s total, 60 s warm-up and eleven rotating 20 s rounds per arm as section 8.3. Within each baseline's first 10 s use 8 s for R5, remaining 2 s for scaling. Split each scaling strip into equal thirds at 4,6,8 then reverse in second strip. Use arithmetic mean of the two rates per thread count. Tidepool retains both full scaling strips. At four threads sweep baseline LR multipliers (0.5,1,2,4) times 0.002 f_t crossed with beta2 (0.95,0.999) in listed nested order. Reset identically per candidate. Allocate 1 s each including evaluation. Train first eight updates excluding last 32 frozen training windows from pilot shuffles. Score those 32 with final eight bytes hidden, mean teacher-forced conditional BPB per panel 1, no validation. Lowest BPB wins, ties first. Incomplete sweep invalidates run. Freeze both choices and all eight scores each before scaling that arm or reading held-out scores. Reset all states for primary training. Preserve section 8.3 ledgers and resource-only checkpoint selection.

## 7. Binding decision table

Apply sections 9.2 and 9.3 denominators with the replacements here. All clauses conjunctive per seed, G2..G6 at raw equal-wall and equal-compute checkpoints independently. Publish byte-matched diagnostics, initialization controls and 1000 paired trajectory bootstrap draws. Missing required evidence invalidates a pass.

* **G1** Tidepool >=2000 input sites/s and >=0.20 times faster baseline rate, >=256 completed updates, (optimizer + reduction + repack) time / forward-backward time <0.15. Every arm uses 217.8..220 charged seconds, compute within [0.99 F*, F*], identical ordered inputs at minimum update count. Report all section 8.3 costs including both new paths and section 5 cache and section 6 timing diagnostics.
* **G2** Valid restage and frozen pilot mandatory. On 1024 conditional bytes Tidepool BPB <= min control BPB +0.25 and <= Laplace unigram BPB -0.10. At each of 16 and 32 holes accuracy >=0.20 and >= better control minus 0.03. Live distinct-2 >=0.90 times smaller control, invalid UTF-8 <= worse control +0.02, zero missing slots.
* **G3** Both hole panels separately at init and each scored snapshot. Pool all sites by layer or scan, use exact down-projection input. Both section 3.5 raw Tidepool maxima <20 and <=9.0001, raw max/median <= smaller control maximum +1, centered max/median <20. Check training raw bounds and shells every update. Zero denominators fail Tidepool. For each centered panel matrix X compute FP64 H=X^T X, eigenvalues lambda, p=lambda/tr(H), entropy S=-sum p log2 p ignoring zeros, erank=2^S. Require PR=tr(H)^2/tr(H^2) >=8 and max over a<b of abs(H_ab)/sqrt(H_aa H_bb) <=0.995 for every Tidepool block and scan. Zero channel energy fails. Report erank, warn S<2.5 bits, log top ceil(0.01 width) energy share. Compute all control diagnostics too, flag failures and undefined ratios as infinite without relaxing Tidepool gates.
* **G4** Conditional mean KL(FP32 || W4) <=0.030 nats and <= smaller control +0.003. Positive part of BPB increase <=0.05 and <= smaller control increase (positive part) +0.01. Each hole accuracy loss <=0.01, live distinct-2 >=0.95 times own FP32, live accuracy loss <=0.02. Require exact equal payload 56832 B, expanded parity and zero unresolved slots.
* **G5** Panel 4, 512 easy single interior holes and 512 hard central 32-byte holes. At least 128 easy exits at scan 2, mean easy depth <=3.6, hard minus easy >=0.5, pooled saving 1-(easy+hard)/12 >=0.25. Require certified early windows / all early windows >=0.50 pooled and >=64 certified scan-2 easy windows out of 512. Require >=0.50 true byte accuracy on certified early windows pooled (mean of per-window hidden accuracies). Zero certified site flips, zero bound violations. Report uncertified rate and every flip. On each panel and separately on each nonempty early-only subset require hidden accuracy loss <=0.01 and CE increase <=0.05 bits/hidden byte versus six on identical inputs. Throughput ratio >=1.10 using full/adaptive median pooled times over seven alternating paired trials after one warm-up including decoding and imbalance. Reverse recorded depth vector over easy then hard, enforce equal total scans and dense/solve FLOPs, require adaptive mean per-window CE <= reversed CE minus 0.005 bits. Publish fixed 2..6. Empty required denominators fail.
* **G6** Zero byte round-trip errors. Freeze clean visual MSE c at initialization over all staged pixels after FP32 storage, require c<=1e-12 and report PSNR. On random holes require Tidepool hidden MSE <= c+0.04, <=0.98 times better visual null MSE and <= better learned control MSE +0.01. Report corresponding PSNR and central stress metrics. Zero flagged scored Tidepool pixels, zero observed changes, identical weight SHA256 before, between and after modalities and bitwise identical panel 1 text logits across text/image/text with reset tags and identical noise. No adaptation.

## 8. C++20 interface and receipt

Build one tidepool executable with -std=c++20 -O3 -fopenmp -fno-fast-math -ffp-contract=off and section 7.2 targeted ISA dispatch. Required invocation grammar follows. Brackets mark optional groups, pipe separates alternatives.

~~~
./tidepool --mode scalar-check|simd-check|data-audit|pilot|train|evaluate|pack|replay|all
  --arm tidepool|ar|mdlm|all --seed 23901 --threads auto|4|6|8
  --data DIR/r3/MANIFEST.json --out RUN_DIR --receipt FILE.json
  [--checkpoint init|wall|compute|bytes] [--precision fp32|w4|ternary]
  [--resume FILE]
~~~

Primary uses all mode, all arms, auto, seed 23901. Also accept replication seeds 23902..23905. All runs checks, audit, pilot, train, pack, evaluate and replay in dependency order with section 6 timing. Pilot and train require all arms and auto, persist scaling and pilot records once per run. Standalone train consumes matching frozen records. Evaluate, pack and replay require checkpoint and precision, pack accepts w4 or ternary only. Resolve artifacts under RUN_DIR/seed/arm/checkpoint/precision using base section 7.2 manifest and snapshots. Resume only for interrupted train at committed update barriers with complete clocks, snapshots, lane cursors, RNG and optimizer states. Reject hash mismatch, unknown flags and inapplicable options. Fixed threads are diagnostic only. Exit 0 success, 1 measured gate failure, 2 invalid or incomplete. Only a complete all run can claim PASS.

Required JSON shape below uses type names as placeholders. Arrays use [T], maps use {key:T}. UTF-8, no duplicate keys, no nonfinite JSON numbers. u is nonnegative integer, f finite number, s string, h lowercase 64-hex SHA256. Fields mandatory, empty arrays for phases outside standalone mode.

~~~
{
 "schema":"lpi239.stage3.v1","mode":s,"arm":s,"seed":u,"threads":u,
 "status":"PASS|FAIL|INVALID|DIAGNOSTIC","errors":[s],"argv":[s],
 "manifest":h,"inputs":{path:h},"artifacts":{path:h},
 "data":{"train":[u,u,u,u],"val":[u,u,u,u],"shared32":u},
 "checks":[{"name":s,"value":f,"limit":f,"pass":bool}],
 "pilot":[{"arm":s,"multiplier":f,"beta2":f,"bpb":f,"selected":bool}],
 "runs":[{"arm":s,"point":s,"weights":h,"stream":h,"params":u,
          "update":u,"period":u,"phase":u,"ns":u,"flops":u,"useful":u,
          "sites":u,"payload":u,"metrics":{name:f|s}}],
 "gates":[{"id":s,"point":s,"pass":bool,"clauses":[
          {"name":s,"panel":s,"lhs":f,"op":s,"rhs":f,"pass":bool}]}]
}
~~~

Data tuples are payload bytes, trajectories, survivors, selected. Use zero for unavailable diagnostic counts. Points init, wall, compute, bytes or terminal. G1 terminal, G2..G6 wall and compute even if hashes coincide. Include one clause per scalar inequality (op lt, le, eq, ge, gt), Boolean checks as 0/1. Use metrics keys panel/layer/statistic with decimal indices, all named diagnostics above, explicit "unavailable" for optional counters. Hash and retain manifest, per-update counters, full pilot, tables, bootstrap draws and per-window replay JSONL in artifacts. Replay rows require point, panel, index, depth, D and R arrays, hidden gaps, site labels, window label, endpoint distance, flip counts, adaptive and full accuracy and CE. One row per panel 4 example per point. Failed prerequisites produce INVALID with errors, never a partial PASS.

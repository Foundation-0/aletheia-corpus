# Autonomous Frontier Systems-Math Strike (`M2ML-10`): Exact Max-Plus / Tropical Blocking Flow-Shop & Weighted Paged-KV Theory for Prefill-Decode Disaggregation

You are an autonomous non-Claude mathematical systems theorist (`codex`, `gpt-6.3-astra xhigh`, `H4`-strict: ZERO Claude tools/APIs) applying exact max-plus (tropical) algebra and weighted capped-simplex paged-KV theory to **Prefill-Decode (PD) Disaggregated LLM Serving** (grounded in the `mit-han-lab/EvolvingInfra` portal's claim of solving PD disaggregation).

## Primary Local Context (Read First, DO NOT Edit Shared Ledgers!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml03_simplex_snf_receipt.txt` (`Foundation-0/f0#97`: exact paged-KV cost $w_i = s_i \lceil(p_i + H d_i)/P\rceil$ and weighted capped simplex bounds)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml06_08_receipt.txt` (`Foundation-0/f0#98`: tropical upper-hull geometry and Černý reset horizon)
3. Run targeted `rg -n "EvolvingInfra"` on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (read-only!) and optionally inspect `mit-han-lab/EvolvingInfra` metadata/README via `gh api` (public read-only only; `THIRD_PARTY_PRS=0`).

## Exact Bare-Operator Model & Falsifiable Theorems to Prove / Refute
Model a serving batch of requests $i = 1, \dots, n$, each with prefill time $p_i > 0$, KV transfer payload $w_i = s_i \lceil(L_i + H d_i)/P\rceil \in \mathbb{Z}_{>0}$ pages, KV transfer time $\tau_i = w_i / B_{\text{net}}$ across interconnect bandwidth $B_{\text{net}}$, and decode service time $q_i > 0$, served either:
- **Colocated** (shared compute pool of rate $R_{\text{tot}}$ with interference penalty $\gamma \ge 1$ when prefill and decode mix, zero network KV transfer), OR
- **PD-Disaggregated** (prefill pool of fraction $\theta \in (0,1)$, transfer fabric $B_{\text{net}}$, decode pool of fraction $1-\theta$, finite paged-KV transfer/decode buffer capacity $T$ pages).

Prove in **exact rational/integer arithmetic (`fractions.Fraction`, `int`, CPU-only `< 100 MiB` RAM, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`)** AND verify on **20 held-out synthetic CPU workload seeds** (mixed short/long prompt & decode distributions, realistic page sizes $P \in \{16, 64\}$) — aggressively trying to **FALSIFY** universal PD dominance and exposing every obstruction honestly!

1. **Theorem 1 — Exact Max-Plus / Tropical 3-Stage Pipeline Makespan & Exact PD-vs-Colocated Crossover Boundary:**
   - Express the disaggregated 3-stage pipeline (Prefill $\to$ KV Transfer $\to$ Decode) as an exact **max-plus (tropical) matrix product** over $(\mathbb{Q} \cup \{-\infty\}, \max, +)$:
     $$C_{\text{disagg}}(\pi) = \max_{1 \le a \le b \le n}\!\left(\sum_{j=1}^a \frac{p_{\pi(j)}}{\theta} + \sum_{j=a}^b \frac{w_{\pi(j)}}{B_{\text{net}}} + \sum_{j=b}^n \frac{q_{\pi(j)}}{1-\theta}\right).$$
   - Derive the exact closed-form **bandwidth & split-ratio feasibility region** $(B_{\text{net}}, \theta)$ where PD disaggregation strictly improves makespan AND TTFT/TBT over colocated serving, AND prove the exact **converse obstruction**: explicit exact-$\mathbb{Q}$ workload witnesses where finite interconnect bandwidth $B_{\text{net}}$ or pool-split imbalance $\theta$ makes PD disaggregation **strictly WORSE** than colocation (refuting unconditional PD optimality!).
   - Derive the exact optimal static split $\theta^* = \frac{\sqrt{P_{\text{tot}}}}{\sqrt{P_{\text{tot}}} + \sqrt{Q_{\text{tot}}}}$ (or exact makespan-minimizing split $\theta_{\text{ms}}^* = \frac{P_{\text{tot}}}{P_{\text{tot}} + Q_{\text{tot}}}$ — prove exact `iff` comparison between sum-of-averages vs minimax makespan!).
2. **Theorem 2 — Finite Paged-KV Buffer Blocking, Head-of-Line Deadlock & Exact Minimum Transfer-Buffer Reservation $T_{\text{buf}}^*$:**
   - Under finite decode/transfer paged-KV capacity $T$ pages (`w_i = s_i \lceil(L_i + H d_i)/P\rceil`), when the KV transfer queue is full, prefill stalls (**blocking flow-shop** in max-plus algebra!).
   - Prove the exact **blocking recurrence** in max-plus algebra, prove the exact **deadlock / head-of-line starvation threshold** when a single giant-context request ($w_{\max} > T - T_{\text{active}}$) blocks smaller requests, and prove the exact minimum buffer reservation / admission guard $T_{\text{buf}}^*$ guaranteeing zero deadlock and zero paged-KV overflow (`0` OOM/evictions vs unguarded nearest/fluid admission!).
3. **Theorem 3 — Johnson-Rule Scheduling vs Shortest-KV-First & Multi-Seed CPU Benchmark (`20` Seeds):**
   - Test honestly whether classical 2-stage Johnson ordering extends to the 3-stage KV-transfer pipeline (prove exact `iff` dominance when transfer is non-bottleneck $\max_i \tau_i \le \min(\min_i p_i/\theta, \min_i q_i/(1-\theta))$ AND construct explicit exact counterexamples where naive 2-stage Johnson fails when KV transfer dominates!).
   - Run a clean `20`-seed synthetic CPU simulation comparing: (a) Colocated FIFO, (b) Naive PD Disagg (fixed 50/50 split, FIFO, unguarded KV admission), (c) Bandwidth-Aware Optimal-Split PD + Exact Guarded Paged-KV Admission + Tropical Bottleneck Ordering — reporting exact rational/integer makespan, p99 TTFT/TBT proxy, KV overflow count (`0` for guarded!), and starvation/blocking cycles!

## Strict Verification, SOP-27 Peel & Org PR Rules
1. **ZERO GPU / LOW RAM:** CPU-only, peak verifier RSS `< 100 MiB`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`.
2. **DO NOT edit shared expedition ledgers** (`cartography/*.md`, `verification/AUDIT_LOG.md`, `cartography/PI_INBOX.jsonl`, `crystals/*.md`). Keep all scratch files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml10_pd_disagg_tropical_kv/`.
3. **Full Law 2/3/4/5 + SOP-27 Why-Peel + Neighbor Excavation:**
   - Zero bare `assert`s in verifier scripts! Include >=12 adversarial negative controls & source mutation kills!
   - Run **3x `-I` byte-identical parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS`, and `$HOME/.local/bin/aletheia audit-check --safety-scan` (`0` findings, `PASS`).
   - Write `SOP27_WHY_PEEL_M2ML10_PD_DISAGG_TROPICAL_KV.md` (`L0 -> L5` to bedrock + `U-1..U-5` neighbor unlocks + explicit `BEDROCK_MARKER: YES`).
4. **Ship Clean PR to `Foundation-0/f0`:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`.
   - Clone `https://github.com/Foundation-0/f0.git` into `$HOME/.cache/aletheia-work/f0_m2ml10_pd_disagg`, check open PRs (`#96–#99`) so zero conflicts, create branch `feat/pd-disagg-tropical-kv`, place files in `experiments/pd_disagg_tropical_kv/`, commit as `Ahraz Arifuddin <shahid@askaconsult.com>` (`0` internal IDs like `M2ML-*`/`LPI-*`/`SOP-*`/`EXP-*`, `0` host paths, `0` secrets, `0` AI vendor/model names, `0` `Co-Authored-By`).
   - Push, open PR via `--body-file - <<'EOF'`, verify hosted GitHub Actions CI PASS, post a concise `apros` comment on `Foundation-0/f0#82`, and `rm -rf $HOME/.cache/aletheia-work/f0_m2ml10_pd_disagg` (`CLEANUP_OK=YES`).
5. **Write Final Receipt (`<=20` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml10_pd_disagg_receipt.txt`:**
   Include: `VERDICT`, exact `N1` formulas & falsified claims/obstructions, 20-seed CPU metrics (colocated vs naive PD vs optimal-split guarded PD, overflows, blocking cycles), `PR_URL`, `COMMIT_SHA`, `TRACKER_URL`, `VERIFY_3X_I`, `CERT_SHA256`, `HOSTED_CI`, `AUDIT_CHECK`, `SAFETY_SCAN`, `BEDROCK_MARKER: YES`, `H4_ZERO_CLAUDE=OK`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`.

## Part 1 — NEW, UNEXECUTED `Law 2b` Retroactive Rescues (`A6..A9`)

**A6. `HWI-330.1` (zero-backprop LoRA-ES over quantized bases)**
1. **Still-Parked Failure Anchor:** `expedition/cartography/PI_IDEAS_LEDGER.md:L71` (`HWI-330.1`, `PARTIAL`) — “Reconcile `S179`/`S217` positive gains with `S227`'s shuffled-label baseline in one honest report”.
2. **Later Cross-Track Curing Operator Anchor:** `expedition/cartography/UNLOCK_FRONTIER.md:L323` (`Track S227` → `Track S231`) — “Label-free `WT2` `ZO-BOLT` (`LF_WT2_NLL`) cures `68%` of `K=2 -> K=1` `WT2` perplexity gap (`25.680 -> 25.337`)”, followed by “`2.38%` ARC-Easy transfer (`75.04% +/- 0.07%` vs `K2 75.00%`, `p=0.453`)”. The complementary `S217` readout result is at `UNLOCK_FRONTIER.md:L261` (“`LQ+L_ans` (`Arm 4`) = `66.15%`”).
3. **Bare-Form Cure Proof:** strip “LoRA/ES/LLM”. Let `g_W(z)` be a label-free scalar observable and `g_T(z)` the task functional. The label-free optimum satisfies `∇g_W(z*)=0`, so
   `Δg_T ≈ ⟨∇g_T, ∇g_W⟩ / ‖∇g_W‖² · Δg_W`.
   Measured: `Δg_W = 25.680 − 25.337 = 0.343` nats, `Δg_T = 0.38 pp`, hence slope `≈ 0.011 pp/nat`. The residual is exactly the component of `∇g_T` in `ker(∇g_W)`: adding the task-aligned readout `R_QA` (`SUP_L_ANS`) gives `+1.75 pp` at `p=0.0081`. Thus the “shuffled-label baseline” and the positive `S217/S179` gains are not contradictory; they measure two different functionals.
4. **Exact-$\mathbb{Z}/\mathbb{Q}$ Stage-1 Kill Gate:** witness `Δg_W = 343/1000`, `Δg_T = 19/5000` (`0.38 pp`). Kill the label-free proxy if `Δg_T ≤ 0`, or if the paired sign-flip/McNemar null gives `p ≥ 1/20`; observed `p=0.453` at `n=200` rollout pairs, so the proxy is retained only as a diagnostic, never as a task certificate.

**A7. `HWI-608.3`/`609.1` (third-derivative jerk principle)**
1. **Still-Parked Failure Anchor:** `PI_IDEAS_LEDGER.md:L92` (`HWI-608.3`, `ALIVE`) — “`t617` numbers flagged unverified in `02_PI:149`”.
2. **Later Cross-Track Curing Operator Anchor:** `expedition/verification/AUDIT_LOG.md:L8874` (`Universal-Jerk-Probe #6300`) — “`M1a PreNorm Depth-Jerk` **`PASS 5/5`** `-8.9%` Base, beats `Vel`/`Acc` `5/5`, `28.9×` act-`C²`” and “`M2` dissipative **`AdamW_JerkBrake` `PASS 5/5`** `2A +51.8%` finalR”. The exact-$\mathbb{Q}$ companion is `AUDIT_LOG.md:L8882` (`D3-PRINCIPLE-CAVE-RESULTS`) — “`D3_κ₃` `#1` both splits `55.8/56.3` vs `D2 53.9/55.7` & `D4 44.5/48.2`”.
3. **Bare-Form Cure Proof:** for a polynomial `p(t)=at²+bt+c`,
   `Δ³p(t) = p(t+3) − 3p(t+2) + 3p(t+1) − p(t) = 0`,
   while `Δ³(t³) = 6`. Its Nyquist power gain is
   `|widehat{Δ³}(ω)|² = (2 sin(ω/2))⁶ = 64 sin⁶(ω/2)`,
   so `ω=π` is suppressed `64×` and `ω→0` scales as `ω⁶`. Residual gap: the filter is blind to every locally quadratic valley and to noise at `SNR = 0.28` (`σ=0.01`), where raw `Δ³θ` scored blind `AUROC 0.135–0.245`.
4. **Exact-$\mathbb{Z}/\mathbb{Q}$ Stage-1 Kill Gate:** on `p(t)=t²+2t+3` the exact witness must be `Δ³p = 0`; any nonzero residual is an implementation defect. Kill the raw detector if `AUROC ≤ 1/2` under the matched `σ=1/100` null (observed `0.135–0.245`), retaining `AdamW-JerkBrake` only where its final-regret ratio is `> 1` on `5/5` seeds.

**A8. `SILIQUANT-DEC08-AUDIT` Gate 2 (`PR #143` ball-arm witnesses)**
1. **Still-Parked Failure Anchor:** `expedition/scratch/SILIQUANT_DEC08_AUDIT.md:L13` (`PR #143`, `[HIGH-INV]`) — “**`[HIGH-INV]` Missing `other_tensors_that_differ` & `file_sha256` on all `12/24` ball-arm rows (`run.py:1396-1430`)**”.
2. **Later Cross-Track Curing Operator Anchor:** `expedition/scratch/FINDINGS_SILIQUANT_EXEC_DEC08.md:L12` (`PR #144`) — “ball-arm `other_tensors_that_differ` + `file_sha256` (`write_copy` & `--stream-arms`)”, with `FINDINGS_SILIQUANT_EXEC_DEC08.md:L11` recording “`7/7` CI GREEN”.
3. **Bare-Form Cure Proof:** a certificate is a pair `(claim, witness)`. The verifier’s accept predicate is `A(r) = schema_ok(r) ∧ hash_ok(r) ∧ tensors_ok(r)`. When `file_sha256 ∉ r`, the quantified check `hash_ok(r) = ∀ x ∈ ∅, φ(x)` is `True` vacuously, so `A(r)` collapses to `schema_ok` and `12/24` rows pass with no weight binding. The cure makes `hash_ok` total:
   `hash_ok(r) ≡ (len(r["file_sha256"])=64 ∧ r["file_sha256"] ∈ [0-9a-f]⁶⁴ ∧ r["other_tensors_that_differ"] = [])`.
   Residual gap: the live 27B weights are still not re-run in CPU CI; `#144` binds the schema and the runtime, not the Metal OOM wall.
4. **Exact-$\mathbb{Z}/\mathbb{Q}$ Stage-1 Kill Gate:** witness `n=24`, before `#{r : file_sha256 ∉ r} = 12`, after `0`. Kill the PR if any row has `file_sha256` absent, non-hex, length `≠64`, or `other_tensors_that_differ ≠ []`; additionally reject a forged `"0"*64` digest by requiring the recomputed `sha256(weights) ≠ 0`.

**A9. `HWI-628.1` (cross-linguistic token grouping)**
1. **Still-Parked Failure Anchor:** `PI_IDEAS_LEDGER.md:L95` (`HWI-628.1`, `ALIVE`) — “`t632` claimed `"qwen4-tokgroup"` results not yet audited”.
2. **Later Cross-Track Curing Operator Anchor:** `AUDIT_LOG.md:L8902` (`EXP-SILIQWEN4-LINGUISTIC-PLE-RESULT`) — “`L2_plus` beats `L0` 4/4 (`2.31×–3.36×` `64 KiB` Arabic, `1.84×–2.79×` vs `L1`)” and “`N-Gram-Major TokenPage` cuts `4 KiB` pages `10.03×–14.28×` on cal hits”, over “`248,320` real Qwen4 tokens (`80.79%` in `35,068` multi-token clusters”.
3. **Bare-Form Cure Proof:** let `π: V → C` be the concept quotient with morphology residual `m`. Then `H(V) = H(C) + H(M|C)`, so the ideal bits per token are unchanged by grouping; only the code length `ℓ(c)+ℓ(m|c)` changes. The measured gain is a page/working-set effect: with `e` entries per `4 KiB` page, touched pages `P = ⌈|support| / (4096/e)⌉`, and grouping cuts `P` by the cluster occupancy factor, not by `2^{H}`. Residual gap: `80.79%` multi-token clustering is a vocabulary statistic, not a held-out compression theorem.
4. **Exact-$\mathbb{Z}/\mathbb{Q}$ Stage-1 Kill Gate:** witness `P_grouped/P_raw = 100/1003 < 1/10` (observed `10.03×`) and Arabic `64 KiB` ratio `≥ 231/100` (observed `2.31×`). Kill if on any held-out language `P_grouped/P_raw ≥ 1` or if `#clusters = #tokens` (trivial quotient).

---

## Part 2 — Category C Completion (`C2` tail + `C3..C4`)

**C2 (`HWI-204.1`, latent non-language reasoning core).**
- **Origin:** `PI_IDEAS_LEDGER.md:L64` (`[ZERO-PUBLIC-TRACE]`, `ALIVE RESCUE`) — “**Saved only (`0` public trace)!** Direct architectural north star for **`Caelis-v2` + `Continuum-SiliSphere`**”.
- **What changed:** `AUDIT_LOG.md:L9152` — “`Caelis-v1` 3-seed mean **`E1=0.9583`** (`+0.3479` over Stage-1 `0.6104`)”; `expedition/studies/caelis-v1/README.md:L55` records the public A10 run and `1,082.9x` lower energy/query. The latent state now has a live spherical codec, not a paper sketch.
- **Pure-Q `EV/cost` (Pass-1B estimate):** `p = 3/4`, `G = 6`, `C = 2` ⇒ `EV = pG = 9/2`, `EV/cost = (9/2)/2 = 9/4 = 2.25`.
- **`U-1..U-5` Stage-1 gate:** `U-1` composition: `z_{t+1}=F_θ(z_t)` with `D_ψ(E_φ(z))=z`, gate `‖D(E(z))−z‖ ≤ 2^{-20}`; `U-2` invariant: `F(Qz)=QF(z)` for `Q∈O(d,\mathbb{Q})`, gate exact residual `0`; `U-3` crossover: equal-FLOP horizon `N*` where latent cost `n_lat d²` crosses token-CoT `n_tok d²`, gate `N* ≤ 8`; `U-4` dual lock/key: Caelis 3-body lock `det G_3>0` plus HoloSphere key `‖q‖²=1`; `U-5` depth-2: `F=F_outer∘F_inner` with `ρ(J_F) < 1/2`.
- **Kill condition:** kill if any gate fails, or if at matched FLOPs latent accuracy `≤` token-CoT accuracy on `≥2/3` tasks; kill immediately if `ρ(J_F) ≥ 1` (divergent latent iteration).

**C3 (`HWI-208.1`, fluid outer weights + dedicated weight-rewriter).**
- **Origin:** `PI_IDEAS_LEDGER.md:L65` (`PARTIAL ALIVE`) — “`S111` Stage 2 (`G_psi`) adapted `9×` faster than LoRA but missed TTT-Linear (`11.68%` vs `11.80%`)”.
- **What changed:** `UNLOCK_FRONTIER.md:L2431` (`Track S111`) — “Zero catastrophic forgetting (**`0.00 pp` vs `40.04 pp` monolithic**; `cayley2x2 = 72.48%`”, and `AUDIT_LOG.md:L2646` records the merged `Moissanite-Labs/weft#233` with `16 B` rollback and `13/13` CI GREEN.
- **Pure-Q `EV/cost` (estimate):** `p = 4/5`, `G = 9/2`, `C = 2` ⇒ `EV = 18/5`, `EV/cost = 9/5 = 1.80`.
- **`U-1..U-5` gate:** `U-1` composition: frozen core `W_core` + fast outer `W_fluid(t)=G_ψ(h_t)`; `U-2` invariant: `16 B` rollback satisfies `drift = 0` exactly; `U-3` crossover: adapter step cost `c_ad < c_ft` at `T*`; `U-4` dual lock/key: Cayley `SO(d)` lock plus Merkle root key; `U-5` depth-2: slow `\dot g = ε(h(\bar x)-g)` modulating fast `x`.
- **Kill condition:** kill if held-out forgetting `> 1 pp`, rollback drift `≠ 0`, or no Pareto win over LoRA at matched forward-eval budget.

**C4 (`HWI-380.6`, higher-order tensors/diffusion operators).**
- **Origin:** `PI_IDEAS_LEDGER.md:L78` (`PARTIAL`) — “`S156b/S157/S159` GPU training curves stranded on disk (`unshipped_tracks`) — recover & publish!”.
- **What changed:** `frontier_portals.md:L2970` (`Track S156b`) now records “`16,896 B` total = **`16×` smaller than `262 KiB` dense**, **`0 B` HBM vocab table**”, closing “**`92.63%`** of the gap to `262 KiB` dense”; `frontier_portals.md:L2989` records the `Track S157` zero-HBM `HoloSphere-V4` closing `89.8%–89.9%` of the same gap.
- **Pure-Q `EV/cost` (estimate):** `p = 2/3`, `G = 4`, `C = 3/2` ⇒ `EV = 8/3`, `EV/cost = 16/9 ≈ 1.7778`.
- **`U-1..U-5` gate:** `U-1` composition: `TT(r=2)`/Monarch factors compose to one dense operator; `U-2` parameter-free invariant: Eckart–Young optimal rank `‖A−A_k‖_F ≤ ‖A−B_k‖_F`; `U-3` crossover: `V*` where `16.9 KiB` beats dense `262 KiB` at equal BPB; `U-4` dual lock/key: orthogonal `FWHT_256×bent4` lock plus `512 B` unigram-bias key; `U-5` depth-2: recursive `A = A_1 ⊕ A_2` with rank budget.
- **Kill condition:** kill if held-out BPB regresses `> 0.05`, the stored head exceeds `24 KiB`, or the structured head fails to beat low-rank at matched bytes on `3/3` seeds.

---

## Part 3 — Category D: Hidden Contradictions, Silent Bugs, Unchecked Assumptions (`D1..D6`, `SOP-25`)

**D1. Peak-RSS normalization mismatch (`pc-wsc-v1`).**
- **Anchor 1 vs 2:** `expedition/studies/pc-wsc-v1/STAGE1_REPORT.md:L10` — “**Tier-2a Peak CPU RSS:** `2403.0 MiB` (`< 2560 MiB = 2.5 GiB`: `True`)”; `AUDIT_LOG.md:L9087` — “`peak_rss_mib=2396.1 < 2560.0`”.
- **Conflict:** the same Tier-2a run cannot have two peaks; `Δ = 2403.0 − 2396.1 = 69/10 = 6.9 MiB` is unexplained. Both pass the `2560` cap, so the contradiction is silently non-blocking.
- **Distinguishing witness:** at a `2400 MiB` cap, `2396.1 ≤ 2400 < 2403.0`; the two files give opposite verdicts. Exact integers: `2396.1 = 23,961/10`, `2403.0 = 24,030/10`.

**D2. Conditional bound reported as unconditional (`A(24,8,6)`).**
- **Anchor 1 vs 2:** `expedition/studies/astra-ws-wave2/STAGE1_REPORT.md:L26` — “prove only the **conditional** upper bound `A(24,8,6) <= 88` (`23 + ext <= 88`)” (premise `ext <= 65`); `frontier_portals.md:L4821` — “`a-24-8-6-upper` proves $A(24,8,6) \le 88$ (`71` Lean modules, `6,552` `decide`, `65` cliques …)”.
- **Conflict:** the Lean modules may prove only the conditional implication `ext ≤ 65 ⇒ A ≤ 88`, not the hypothesis `ext ≤ 65` itself.
- **Distinguishing witness:** if a `66`-clique cover exists, Johnson gives `A ≤ 23 + 66 = 89 > 88`; the unconditional claim fails while `A ≤ 92` remains true. Exact integers `88`, `89`, `92`.

**D3. Caelis `E4a` null-control value across files.**
- **Anchor 1 vs 2:** `expedition/studies/caelis-v1/README.md:L15` — “| **E4a Shuffled-Label Null Control** | **`0.1083`** | Confirms zero label leakage (`<= 0.35` ceiling) |”; `AUDIT_LOG.md:L9152` (live A10) — “single-seed `E4a` per-task (`0.3750`/`0.3844`/`0.2562`, mean `0.3385<=0.35`, max `0.3844>0.35`”.
- **Conflict:** `0.1083` is below the ceiling, while the live worst-of-3 is above it; the reported statistic silently changes from one seed to the maximum.
- **Distinguishing witness:** ceiling `7/20 = 0.35`; `mean = 677/2000 = 0.3385 ≤ 7/20`, `max = 3844/10000 = 961/2500 > 7/20`. A max-based gate fails, a mean-based gate passes.

**D4. Analytic wall-clock budget vs host-measured dispatch cost.**
- **Anchor 1 vs 2:** `expedition/studies/pc-wsc-v2-cloud/STAGE1_REPORT.md:L17` — “`KG-CLOUD-1` | `staging_and_live` | `PASS` | … `wall=601.19s<=900s`, `active_apps=0`”; `AUDIT_LOG.md:L9137` (R2) — “host-benchmarked `47.26 us/col` pure dispatch = `~1,313s > 900s`”.
- **Conflict:** `601.19 < 900 < 1313`; the pre-spend budget passes only under a model that omits the unbatched `scale_mults × k` Python loop.
- **Distinguishing witness:** `27.78M` columns × `47.26 µs = 1,312.9 s`; `900 − 601.19 = 298.81 > 0` and `1313 − 900 = 413 > 0`. Exact rationals `60119/100`, `900`, `13129/10`.

**D5. `d_s` preference reversal between in-sample SPARC and held-out KiDS.**
- **Anchor 1 vs 2:** `org/Foundation-0/gravity/README.md:L12` — “`s/sqrt(N)` bin errors prefer `d_s = 0.94 +/- 0.02` when `a_0` is profiled” and “`Delta BIC(free - beta=4) = -0.44` on the 12-bin combined fit”; `frontier_portals.md:L240` — “SPARC's `d_s = 0.94` fails on disjoint KiDS-1000 1 Mpc (`chi2 = 75.5` vs `31.5` for `d_s = 1.00`)”.
- **Conflict:** a combined BIC of `−0.44` favors the free parameter, while the disjoint anchor set favors `d_s=1.00` by a large margin; the README does not disclose the held-out reversal.
- **Distinguishing witness:** `Δχ² = 75.5 − 31.5 = 44`; with one extra parameter and `n=4` bins, `ΔBIC = 44 − ln 4 = 42.61 > 0` in favor of `d_s=1.00`, opposite to `−0.44`.

**D6. FWHT-128 add-count constant mismatch.**
- **Anchor 1 vs 2:** `expedition/scratch/PORTAL_SCOUT_DEC08_REPORT.md:L141` — “`FWHT-128`'s `7` adds/element (`14.3x` higher op count”; `expedition/studies/expedition-generalised-si-weighing-rotations/DEC08_GSI_LEAN_AUDIT.md:L57` — “`8` FWHT butterfly adds/coord vs `100` sparse taps/row”.
- **Conflict:** a radix-2 Walsh–Hadamard transform on `128 = 2⁷` coordinates has exactly `7` stages, one add per coordinate per stage; `8` overcounts by one.
- **Distinguishing witness:** `log₂ 128 = 7`; `100/7 = 14.2857…`, `100/8 = 12.5`, difference `100/56 = 25/14 ≈ 1.7857` ops/element. Exact integers `7`, `8`, `100`.

---

### 7-Chunk Coverage Table

| Chunk | Supplied Anchors |
|---|---|
| `01_cartography_crystals_p01.md` | `A6` old (`PI_IDEAS_LEDGER:L71`), `A7` old (`L92`), `A9` old (`L95`), `C2/C3/C4` origins (`L64,L65,L78`) |
| `02_dec08_reports_p01.md` | `A8` old (`SILIQUANT_DEC08_AUDIT:L13`) and cure (`FINDINGS_SILIQUANT_EXEC_DEC08:L12`), `D6` (`PORTAL_SCOUT_DEC08_REPORT:L141`, `DEC08_GSI_LEAN_AUDIT:L57`) |
| `03_frontier_portals_p01.md` | `A6` cure (`UNLOCK_FRONTIER:L323`), `D2` (`frontier_portals:L4821`), `D5` (`L240`), `C3/C4` what-changed (`L2431`, `L2970`) |
| `04_audit_log_curated_p01.md` | `A7` cure (`AUDIT_LOG:L8874`), `A9` cure (`L8902`), `C2` what-changed (`L9152`), `D1` (`L9087`), `D3` (`L9152`), `D4` (`L9137`) |
| `05_studies_p01.md` | `D1` (`pc-wsc-v1/STAGE1_REPORT:L10`), `D3` (`caelis-v1/README:L15`), `D4` (`pc-wsc-v2-cloud/STAGE1_REPORT:L17`) |
| `06_tracks_p01.md` | `D2` (`astra-ws-wave2/STAGE1_REPORT:L26`) |
| `07_org_repos_p01.md` | `D5` (`gravity/README:L12`) |
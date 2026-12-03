# COLLAB-CLAUDE-S107-S108-CS08-PREFLIGHT — `PREREG-S107` & `PREREG-S108` `CS-08`, `BPB` Gauge, & Experimental-Control Red-Team Audit

- **Targets:**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/notes/sphere_pi_forces_2026_11_25/PREREG_S107_NATIVE_HYPERSPHERE_TRANSFORMER.md` (`89` lines)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/notes/sphere_pi_forces_2026_11_25/PREREG_S108_TOKENIZER_CROSS_POLLINATION_INKLING_LOOP.md` (`100` lines)
- **Date (UTC):** `2026-11-25`
- **External Provenance:** Claude Code CLI `2.1.332` (`claude -p`, `--effort medium`, `--tools "Read,Grep,Glob"`, two clean single-file read-only passes, zero model/harness identity in prompts)
- **Verdicts:**
  - **`PREREG-S107`:** **`AMEND_BEFORE_GPU`** — with **`H7b` (`SU(2)`/Hopf RoPE) = `BLOCK_INVALID_DESIGN` as written!**
  - **`PREREG-S108`:** **`AMEND_BEFORE_GPU`** — with **`H8c` Part 3 (`nullmodem` cell bus) = `BLOCK_INVALID_DESIGN` as written!**

---

## PART I — `PREREG-S107` (`H7a–H7c`) Red-Team Findings

### Blocking Defects (`B1–B6`)
1. **`B5` (`H7b` = `BLOCK_INVALID_DESIGN`, `S107:39-41, 46-48, 51`):**
   - `Quat-SU2-Rel` (fixed-axis left quaternion rotation $\exp(t\theta \hat{n})$) is **secretly Abelian** (isoclinic rotation = standard RoPE with half as many distinct frequencies after a fixed basis change absorbed into `W_Q`/`W_K`); exact relative position *forces* a single Abelian generator.
   - Right-multiplied depth phase $\tau_\ell$ **provably cancels in QK logits** ($\langle U_t q R, U_s k R\rangle = \langle U_t q, U_s k\rangle$), and in $\mathbb{H}$ left & right multiplication ALWAYS commute so **`[\Omega_k, \Xi_k] = 0`** (contradicting `:41`'s BCH curvature claim!).
   - `Block4-RandOrtho` is **function-class-equivalent to standard RoPE** (fixed $M \in SO(4)$ absorbed into `W_Q`/`W_K` or cancels in dot product).
   - Position-only rotations cannot inject content-dependent state into $S_3$/$A_5$ word probes.
   - **Drop-in Redesign (`A5`):** Replace arms on `nGPT` with `(A) RoPE-nGPT`, `(B) RoPE-Dup-nGPT` (exact functional equivalent of fixed-axis quat), `(C) Abelian-ContentPhase` (param-matched content 2D phase), `(D) SU2-ContentAxis` (left $SU(2)$ with content-dependent axis $\hat{n}_k(h)$); drop `Block4-RandOrtho` and $\tau_\ell$.
2. **`B1` (Training Setup Unspecified, `S107:5, 20, 43, 70`):** Training corpus, token budget, tokenizer/vocab $V$, and tied vs untied embeddings are omitted; matching `±0.5%` on total params with a large vocab hides multi-percent transformer-core mismatches. **Fix (`A1`):** Lock corpus SHA-256, single-epoch token budget, tied vocab $V$, exact+13-gram dedup, and match `<= 0.5%` on **non-embedding** parameters.
3. **`B2` (`H7c` Param/FLOP Contradiction & Missing Iso-Param Control, `S107:5, 70-71, 79`):** `:70` claims matched FLOPs AND matched physical params while `:71` gives `Unlooped-16L` `2×` total (`3×` core, not `2×`!) physical params; missing **`Control D` (`Unlooped-8L`, 2+4+2 iso-param)**; `R_test = 8` (`2.25×` FLOPs) lacks a FLOP axis (`A2`).
4. **`B3` (`H7c` Clock & Per-Pass Params Undefined at `R_test > 3`, `S107:67-68, 72, 79`):** $\phi_r = 2\pi r / R$ aliases every 3 passes if $R=R_{\text{train}}=3$ or injects unseen phases if $R=R_{\text{test}}$; `r` indexing & whether $\alpha_r$ / FlatLoop gate are shared vs per-pass are undeclared (`A3`).
5. **`B4` ("Optional" Components Enable Post-Hoc Selection, `S107:47, 74`):** Lock `H7b` content-tilt `W_n` IN (offset via `d_ff`) and lock `H7c` adaptive halting OUT into a separate exploratory study (`A4`).
6. **`B6` ("≥ 2 SE Across 3 Seeds" High FP Rate, `S107:5, 29, 52, 81`):** With $n=3$ ($df=2$), `2 SE` has two-sided FPR $\approx 0.18$ per test across ~20 paths! **Fix (`A6`):** Per-seed paired differences across **5 seeds** + Holm–Bonferroni ($\alpha = 0.05$).

### High & Medium Amendments (`H1–H7`, `M1–M8`)
- **`H1` (`A7`):** Equal 5-point log-LR grid tuning on 10% val proxy per arm (WD `0.1` Euclidean vs `0` nGPT; fixed Loshchilov §2.6 scalings; retraction rule explicit).
- **`H2` (`A8`):** Match tokens + FLOPs/token (`<= 1%`), report wall-clock (cannot match both).
- **`H3` (`A9`):** Exact `BPB` formula (`UTF-8` bytes, EOS scored / BOS excluded, byte-weighted mean, sliding window stride 512 scoring last 512 tokens at identical byte spans across `T`, fixed RoPE base `10000`).
- **`H4` (`A10`):** Exact PTQ spec (RTN symmetric per-output-channel group 128, linear layers excl. embed/`lm_head`, no post-quant renorm; explicit `Δ_3/Δ_1,ctrl` per arm).
- **`H5` (`A11`):** `S3-Permuted` on BOTH backbones with distinct seed permutations (`|Spearman ρ| <= 0.3`).
- **`H6` (`A12`):** Add **`Control E` (`SphereLoop-RandRotClock`)** with fixed Haar random orthogonal $Q_r$ per pass to separate Hopf structure from arbitrary per-pass rotation!
- **`H7` (`A13`):** Explicit fine-tune probe protocol for $S_3$/$A_5$ & algorithmic tasks (word lengths 8–64 train / 65–256 test; chance levels reported).
- **`M1–M8`:** Verify actual RTX 3080 VRAM (`10/12` vs `8` GiB), reconcile `sin²ψ` vs `a + b sin²ψ`, fix `2× total / 3× core`, record S107 SHA-256, lock seed RNG semantics, log norm/SLERP FLOPs, declare total GPU-hour budget & run order (`H7a -> H7c -> redesigned H7b`).

---

## PART II — `PREREG-S108` (`H8a–H8c`) Red-Team Findings

### Blocking Defects (`B1–B7`)
1. **`B1` (`L5, L40, L42, L59, L75, L78, L89` — Impossible Param+FLOP Matching & Handicapped BPE):** Moving zero-FLOP embedding params into core adds `2×` matmul FLOPs; `R=2` looping doubles core FLOPs; untied 32k BPE at `d=256` consumes `16.8M` params (exceeding 15M budget!) with `16.8 MFLOP/pos` softmax! **Fix:** Primary match = identical training bytes `D` + forward FLOPs/byte (`±1%`, counting LM head, patch encoder/decoder, BLT entropy LM, routers, MTP heads; embedding lookup = `0`); sweep tied BPE `V ∈ {8k, 16k, 32k}` + add non-embedding-param-matched BPE control.
2. **`B2` (`L5, L39, L58` — Context Length Never Fixed in Bytes):** `T` BPE tokens cover `3.5–4.5·T` bytes vs `T` raw bytes, directly biasing Arabic (`1.99–4.42×` fertility) & parity-gap gates! **Fix:** Fix **`L_ctx = 4096` UTF-8 bytes** across ALL arms with byte-aligned stride `S = 512` scoring last `S` bytes.
3. **`B3` (`L5` — Unspecified `BPB` Counting Rules):** Mandate `decode(encode(x)) == x` on 100% eval, raw UTF-8 byte denominator (no BOS/EOS/sep), chain-rule-only generative NLL (exclude MTP/router/load-balance aux losses, fp32 log-softmax), disclose canonical-BPE upper-bound bias, and train BPE strictly on train split with MinHash dedup (`Jaccard >= 0.8`).
4. **`B4` (`H8a`, `L40-43` — Confounded Segmentation + Embedding + Core Reinvestment + Output Head):** Fix shared deterministic injective morph-aware segmentation `σ` across all `H8a` arms, specify shared untied flat output head (or exact valid-pair factored softmax), enforce `d_A d_B + d_A + d_B = d` (or count projection), and split `Hybrid-Kron-Sphere` (same core as `Flat-σ`) from `1R` (FLOP-matched reinvestment) + `Flat-σ-Sphere`, `Rank1-Kron`, `Additive-[A;B]`, and `RandPair`.
5. **`B5` (`H8b`, `L54-62` — Missing Decoder, Causality Leak, & Missing `H-Net` Comparator!):** No local byte decoder specified; **thresholding `θ_t/π` IS `H-Net` routing (`p_t = (1 - cos)/2`) with `q = k = I`, yet `H-Net` is omitted from the arms!** Fix shared causal encoder + causal local AR byte decoder, streaming vs teacher-forced NLL unit test (`< 1e-4` BPB), exact matched `C* = 4.5` bytes/patch (`Fixed-Byte-C*`), explicit gradient estimator, BLT entropy-LM FLOP accounting, and add **`HNet-DC`** & **`RandBoundary`** arms (novelty requires beating `HNet-DC` by `>= 2 SE`).
6. **`B6` (`H8c` Part 2, `L78-79, L89` — `MTP-8` Leakage & Patch Conflict):** `target_layer_ids=[5,23,41,48]` is copied from 26.4B and meaningless at 15M (use `{L/4, L/2, 3L/4, L}`); eval `BPB` MUST come strictly from final loop-exit chain-rule head (depth taps training-only); patch `k` predicts patch `k+1` only (padded to 8 with masked loss); primary comparator MUST be AR local byte decoder at matched FLOPs/byte (independent parallel MTP is a strawman); count Markov transition params.
7. **`B7` (`H8c` Part 1, `L75-76, L88` — Router Target Leakage & Unmatched FLOPs):** Ban current-target surprisal as router input (use prior patch surprisal + current input encoder state only); enforce exact per-sequence capacity-limited top-k `r̄ = 2.0`; fix SpherePatch input only; define `RandAssign` null; run plain looped transformer core (`H7c` core only if `H7c` passes).

### High & Medium Amendments (`H1–H7`, `M1–M6`)
- **`H6` (`H8c` Part 3 = `BLOCK_INVALID_DESIGN`, `L81-85, L90`):** Move `nullmodem` cell bus to its own preregistration! Fixes mixing `"bits × accuracy"` with Pareto dominance, `1,088`-byte cell wire overhead vs `11.49` bits payload, handicapped text baselines without receiver fine-tuning/arithmetic coding, missing 2-byte direct binary oracle floor, borrowed/apples-to-oranges `0.4272` gap, and non-causal audit check (replace with counterfactual latent-edit agreement).
- **`H1–H5, H7`:** 5-seed paired + block-bootstrap + Holm + TOST non-inferiority + `INCONCLUSIVE` band; single primary metric per gate (drop `"OR"` / undefined 15M reasoning clause); equal per-arm LR/warmup tuning; fix training bytes `D` & mixture; define Arabic–English parity gap on parallel text or `BPB_model / BPB_xz9`; convert `C_row(E) = 1` (`L46`, true by construction) from pass gate to unit test.
- **`M1–M6`:** Clarify BPE anchor, verify `<5%` encoder FLOPs per byte, reword 64 GiB M1 Max 26.4B test (`~52.8 GB` bf16) as inference-only feasibility probe, version amendments as v1.1 before locking, label `"tokenizer ⇔ VQ"` as motivation, mark external numbers `"cited, not re-derived"`.

**Final Verdicts:** `PREREG-S107`: **`AMEND_BEFORE_GPU`** (`H7b`: **`BLOCK_INVALID_DESIGN`**); `PREREG-S108`: **`AMEND_BEFORE_GPU`** (`H8c` Part 3: **`BLOCK_INVALID_DESIGN`**).

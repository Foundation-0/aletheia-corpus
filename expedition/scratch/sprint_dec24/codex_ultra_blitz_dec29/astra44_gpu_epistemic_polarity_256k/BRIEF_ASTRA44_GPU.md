# ASTRA-44-GPU — Clause-State Epistemic Polarity Gate (Negation, Hypothetical, & Retraction Immunity) on Frozen ComplexSpinor through 256K

## Context & Scientific Problem (Direct SOP-25 Follow-Up to ASTRA-42-GPU)

`ASTRA-42-GPU` (`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra42_gpu_span_confidence_256k/`) proved that pre-argmax continuous pointer-span confidence (`SPANCONF-32` / `TAU-SPANCONF-32`, zero retraining, `640 B`/seq) matches unlimited `NL5` replay across all `5,184` prompts from `16K` through `256K` (`95.40%` at 64K, `95.57%` at 128K, `93.92%` at 256K; `542x` prose write suppression; `349K–350K tok/s` / `58.6x` speedup / `79.4x tok/J` over FlashAttention `A-precast` at `B=128`; `0` archive regressions).

**HOWEVER, `ASTRA-42-GPU` also exposed the #1 remaining architectural barrier of neural-symbolic associative memory:**
> *"Neither method reliably rejects negated statements... The next bottlenecks are extraction of the required links and recognizing whether a plausible relation is actually asserted."*

**Why did BOTH `SPANCONF-32` and `CONTGATE-32` fail on negated / hypothetical / quoted statements (`G5` near-fact prose)?**
- `SPANCONF-32` only reads `{SRC, REL, DST}` pointer-margin & span-geometry scalars (`S5`). A negated sentence like `"Alice is not the mentor of Bob."` has high pointer confidence on `Alice`, `mentor`, `Bob` AND exact short-clause geometry!
- `CONTGATE-32` only fed `26` scalar span/length statistics — it NEVER read the **actual hidden representations of the non-entity clause tokens** (`not`, `never`, `no longer`, `false`, `rumored`, `if`, `allegedly`, `used to be`) that the **frozen `2,240,256`-parameter ComplexSpinor backbone** ALREADY computes at every byte!

**THE CORE SCIENTIFIC HYPOTHESIS OF `ASTRA-44-GPU`:**
1. **Linear/Nonlinear Probe First (Epistemic Readability of Frozen ComplexSpinor):** Do the **frozen `2.24M` ComplexSpinor BF16-precast hidden states** (`h_t` and/or frozen `nl5/{W_mem, local, refine}` features across the clause bytes!) ALREADY encode epistemic assertion vs negation / hypothetical / attribution / retraction — even though the backbone was NEVER trained on a separate epistemic classifier?!
2. **Backbone-Frozen Clause-State Epistemic Gate (`EPIGATE-32` & `EPIGATE-SPAN-32`, fused inside the SAME 256-thread CUDA block!):**
   - Keep **100% of the `2,240,256`-parameter ComplexSpinor backbone** AND **100% of `nl5/{W_mem, local, refine, pointer}`** bit-for-bit FROZEN (verify SHA-256 checksums before and after!).
   - Add a **compact, fused-CUDA Clause-State Epistemic Gate** (`<= 16K` FP32 params, single-pass streaming accumulators over the clause bytes — zero extra KV cache, `O(1)` registers/shared memory per sequence!) that pools the frozen hidden states across **the full clause (especially non-tagged/inter-span/pre-relation words + tagged words)** alongside the `S5` span-confidence features, outputting an **epistemic assertion score / decision** (and optionally testing a **4-way `{IGNORE, ASSERT_WRITE, RETRACT_DELETE, READ}`** action if cleanly supported on held-out retraction streams!).
   - **CRITICAL SCIENTIFIC DISCIPLINE (OOD Generalization — Zero Lexicon Memorization!):**
     - Split negation, hypothetical, attribution, and retraction **lexicons AND syntactic templates** STRICTLY DISJOINT between **Train**, **Validation**, and **Held-Out OOD Test**!
     - Example: Train ONLY on a subset of epistemic markers/templates (e.g., `not`, `never`, `if ... were`, `rumored that`, `no longer`), Validate on a disjoint subset (`cannot be`, `falsely claimed`, `suppose`, `stopped being`), and **TEST ONLY ON COMPLETELY UNSEEN OOD EPISTEMIC MARKERS & STRUCTURES** (e.g., `neither ... nor`, `denied being`, `hardly`, `without being`, `mistakenly called`, `whether ... is`, `used to be ... before stepping down`, `formerly`, plus double-negation / positive-contrast controls like `"Alice is undeniably Bob's mentor"` and `"Though busy, Alice remains Bob's friend"` which MUST still be written!).
     - **Explicitly compare against a pure surface-lexicon / bag-of-keywords baseline AND against `SPANCONF-32` / `TAU-SPANCONF-32` / `FIFO-128`** to prove whether the frozen ComplexSpinor representations generalize to UNSEEN epistemic phrasings (or honestly report if frozen ComplexSpinor representations are purely lexical / fail OOD!).

---

## Mandatory Preregistered Protocol & Kill Gates (Zero Goalpost Shifting)

Work directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra44_gpu_epistemic_polarity_256k/`
Pinned read-only parent inputs (verify SHA-256 against parent manifests):
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra38_gpu_precast_pareto_64k/inputs/` (3 paired seeds: `24017, 24043, 24089`)
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra42_gpu_span_confidence_256k/` (exact `SPANCONF-32`, `TAU-SPANCONF-32`, `FIFO-32`, `FIFO-128`, archive grids, and long-stream harness)

**PREREGISTER FIRST (`PREREGISTRATION.json` + `PREREGISTRATION.sha256`), LOCK MODEL & OPERATING THRESHOLD ON VALIDATION (`LOCK.json`), THEN OPEN TEST (`TEST_OPEN.json`)!**

### Required Experiments & Gates

1. **Gate G0 — Frozen Backbone Integrity & Zero Split Leakage:**
   - Bit-exact SHA-256 verification of all `2,240,256` ComplexSpinor + `19,270` frozen `nl5` prefix parameters before and after training.
   - Strict hash/string disjointness of names, templates, **epistemic cue lexicons**, and prose sentences across Train / Val / Held-Out Test (explicitly checking & excluding the 5 overlapping WikiText strings caught in `ASTRA-42-GPU`!).
2. **Gate G1 — Epistemic Readability & Held-Out OOD Discrimination (All 3 Seeds):**
   - Measure **both in-distribution (seen cue families, unseen names/sentences) AND strict OOD (COMPLETELY UNSEEN epistemic markers & templates!)** false-write rate (FPR) on negated, hypothetical, quoted/attributed, and counterfactual near-fact statements, **paired with true-positive rate (TPR)** on positive assertions AND tricky positive-contrast controls (`"undeniably"`, `"still"`, `"remains"`, `"despite rumors, X is indeed Y's friend"` — proving the gate didn't just learn "reject any longer/unusual clause"!).
   - Compare: `FIFO-32`, `SPANCONF-32`, `TAU-SPANCONF-32`, `EPIGATE-32` (backbone-frozen clause-state epistemic gate), `EPIGATE-SPAN-32` (epistemic gate + `S5` span-confidence priority), and a transparent lexical/heuristic baseline.
3. **Gate G2 — Poisoned Long-Context Streaming (`16K / 64K / 128K / 256K`):**
   - **Standard clean ladder continuity (`64K / 128K / 256K`):** Verify `EPIGATE-SPAN-32` preserves **`>= 92%` (targeting parity with `SPANCONF-32`'s `95.40% / 95.57% / 93.92%`)** on the exact `ASTRA-42-GPU` clean streams!
   - **NEW Adversarially Poisoned Epistemic Streams (`16K / 64K / 128K / 256K`):** Inject **held-out OOD negated/hypothetical/quoted near-fact decoys** targeting the exact entity keys of the true multi-hop chain (e.g., poisoning key `A` with `"A is not the friend of FakeTarget."` AFTER the true fact `"A is the friend of TrueTarget."` — which OVERWRITES the true slot in `FIFO-128` and `SPANCONF-32`!).
   - Measure exact multi-hop retrieval on the poisoned streams: watch `FIFO-128` and `SPANCONF-32` collapse under epistemic key-poisoning, and test whether **`EPIGATE-SPAN-32`** (`640 B`/seq!) resists poisoning and holds **`>= 85%` (target `>= 90%`)** through `128K` and `256K`!
   - **Retraction / Correction Sub-Test:** Test whether a 4-way epistemic gate (or explicit retract/overwrite policy) handles genuine updates (`"X is now Z's friend"`) vs retractions (`"X is no longer Y's friend"` -> abstain/retract) cleanly without breaking ordinary overwrites!
4. **Gate G3 — Zero Archive Regression (`2K–4K` and `4K–8K`, `11,520` unique prompts):**
   - CRITICAL lesson from `ASTRA-42-GPU` (where `CONTGATE-32` failed `G4` by losing 30 archive answers!): explicitly test whether `EPIGATE-SPAN-32` achieves **`0` (or explicitly budgeted `<= 2`, reporting exact count honestly!) lost answers** across ALL `11,520` archived `2K–8K` prompts, `10/10 G2`, `22/22 G5`, and `240/240` exact suffix causality cuts!
   - Hint on avoiding `CONTGATE-32`'s archive failure: if `EPIGATE` acts as a calibrated **epistemic polarity filter / priority multiplier** (or residual correction on top of frozen `nl5/event` + `S5` rather than replacing `nl5/event` from scratch, calibrated with a high-recall validation threshold!), verify whether it achieves **`0` archive losses** while crushing negated decoys!
5. **Gate G4 — Fused 256-Thread CUDA Kernel Parity, CUDA-Graph Serving (`B = 1, 8, 32, 64, 128`), & Real NVML Energy:**
   - Implement the winning `EPIGATE` cleanly inside the SAME single-block 256-thread fused CUDA kernel (`nl5_epigate.cu`) with **`0` discrete diffs** vs independent PyTorch bulk + pure-stdlib Python scalar reference!
   - Measure full `B = 1, 8, 32, 64, 128` CUDA-graph serving (`tok/s`, `us/step`, delta vs `FIFO-32` and `SPANCONF-32`, peak `MiB`, real NVML board `W` & `tok/J` with explicit disclaimer, CUPTI device ops) — verify **`15/15` seed-batch and `5/5` pooled strict simultaneous wins vs `A-precast`**!
6. **Gate G5 — Host Guard, Clean Teardown, Pure-Stdlib CPU Verifier, `3x R4`, & Mutations:**
   - Wrap EVERY GPU worker serially via `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `0.73` fraction, `torch.cuda.memory_allocated() == 0`, fresh post-exit `nvidia-smi <= 5 MiB`.
   - Write standalone pure-stdlib CPU verifier (`verify_astra44_gpu.py`) and mutation harness (`mutate_astra44_gpu.py`, `>= 100` distinct semantic/CSV/manifest attacks, `100%` kill rate, `0` survivors, zero bare `assert`s via `ast`).
   - Run `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES=""`) on BOTH scripts: exit `0`, `0` stderr, byte-identical stdout, sealed in `R4.json` and `SHA256SUMS` (`sha256sum -c` OK).
   - Render a publication-grade SVG summary figure (`EPISTEMIC_POLARITY_256K.svg`) and write the brutally honest complete report to **`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra44_gpu_epistemic_polarity_256k/ASTRA44_GPU_REPORT.md`**!
   - **HONESTY RULE:** If the frozen `2.24M` ComplexSpinor hidden states do NOT carry generalizable OOD negation/epistemic features (i.e. if OOD unseen-cue rejection fails even after optimizing the clause-state readout), **REPORT THAT FALSIFICATION HONESTLY** with exact per-cue breakdown, linear-probe diagnostic AUROCs, and exact minimal counterexamples — never massage OOD templates or claim victory on leaked cues!

# Deep Experimental Data & Unmerged-Branch Mining Sweep (`weft-loom`, `mcproof`, `tokenpage`, `scry`, `abios`, `mde#8`)

- **Date:** `2026-11-24`
- **Role / Scope:** Read-only CPU mining sweep (`0` GPU touch, `0` GitHub writes/pushes, `0` dataset copies into `expedition/`). Every commit SHA, branch ancestry relation, file count, row count, and code line below was verified directly against read-only clones of `Moissanite-Labs/weft-loom` and `Proven-Commons/mcproof` (all branches + all `refs/pull/*/head`) and live GitHub PR metadata for `Moissanite-Labs/tokenpage`, `Moissanite-Labs/scry`, `Moissanite-Labs/abios`, and `siliconcordat/mde`.
- **Honest Novelty Scope:**
  - **`N0` (Cataloged Upstream Work — Do Not Duplicate):** All experiments, datasets, proofs, checkers, and hardening commits already landed on `main` or open PRs across the 6 repositories below.
  - **`N1` (Verified Cross-Repo Synthesis & Concrete Gaps):** Exact branch-ancestry deduplication (showing `17/28` non-main `weft-loom` branches are already merged into `main`, and `6/8` non-main `mcproof` hardening/v0.2 branches are already ancestors of `PR #3`), prioritized quantitative dataset index with confounds/nulls for `Track S95–S97` and Wave-8 (`S98–S101`), concrete static compile-blocking Lean gate gaps in `mcproof PR #3` relative to `aletheia#34` R10 (`Lean 4.36.0`), and a verified **three-way cross-layer canonical JSON divergence** across `mde#8`, `mcproof PR #3`/`#17`, and `aletheia` Zone-B.

---

## 1. Executive Summary & Anti-Duplication Matrix

| Repository / Ref | Status (`2026-11-24`) | Already Built / Measured (`N0` — Do Not Redo) | Sharpest Open Gaps for `S95–S97`, Wave-8 (`S98–S101`), & `aletheia#34` R10 (`N1`) |
|---|---|---|---|
| `Moissanite-Labs/weft-loom` (`main @4b6b714500e3`, `9,741` files; `11` unmerged PRs, `17` merged branches) | `35` `experiments/` + `2` `archive/` dirs on `main`; `11` genuinely unmerged branches = `11` open PRs (`#25,#27,#29,#36,#37,#38,#42,#44,#46,#47,#48`) | `PR #46` Inkling-2-Mini LoRA `r=8` exact-checker pilot (`31 -> 50/100`, `0` format breaks, forced-opening fix); `PR #44` exact gated-MLP sign-lineage law + `14`-model rebuild + laundering evasion + `audit059` outside check; `PR #48` Gemini cells pilot + Block 2 Part A (withdrew building gap) + `3,168`-case exact-$\mathbb{Q}$ game-theory solver; `PR #38`/`#42` zero-training repair-signal (`6,701` jsonl rows); `main` `gate-metric-calibration`, `heddle-knob-range`, `CBC`, `e11/e11b`, `razi-cells` (`6,329`f) | **1.** `PR #46`/`#47` full training run blocked ONLY on serial sampling time (`2.57s/call`, `PR #47` windowed sampling unapproved). **2.** `E11c` (`e11c-dawe-closed-form-edit-2026-11`) & `PR #25` episodic `CBC C2` are preregistered/designed with **zero executed runs**. **3.** `PR #44` Falcon-H1 non-free sign alignment (`70,500/90,112` `gate·up > 0`, pre-RL) has no identified cause and directly links to `S77` Mellin-GLU & `S94` Neuron Basis. **4.** Behavior-blind `weft` Frobenius ball (`PR #36` / `gate-metric-calibration`) vs lexicase/CBC dispute gating. |
| `Proven-Commons/mcproof` (`main @575286f07bb8`; `PR #3 @7023ccafce65`; `PR #17 @51d241333194`; `PR #18 @9ea67b67b814`) | **ALL 6** v0.2/hardening branches (`loop-v0.2`, `family-c-repair-turn`, `fix/checker-holes`, `anchored-regex-fullmatch`, `audit-status-fail-closed`, `hardening-mcp-gaps`) are **already merged into `PR #3`**! Only `PR #17` & `PR #18` are outside `PR #3`. | `29`-theorem stock-`Init` Lean `v4.35.0` library; `6`-kernel `lake comparator --paranoid` inside bubblewrap sandboxes; `23/23` rule-deletion mutation coverage & type-confusion hardening on `audit_transition_certificate`; `20` offline boundary tests; **Phase 5 Honest Kill Boundary** on `Qwen3.5-4B` `BetaEdit` (`2/48` val, `0/96` sealed holdout, `T-C1` `0%` live triple-pack retention) | **1.** `src/mcproof/lean_harness.py` `BAR_FORBIDDEN_RULES` (`COMPILE_BLOCKING_LINT_RULES`) still runs on `Lean 4.35.0` and misses `aletheia#34` R10 compile-time escapes (`decide (native := !false)`, `decide (config := { native })` shorthand, standalone `initialize`/`builtin_initialize`, `@[init]`, `partial`, `debug.terminalTacticsAsSorry`, `dbg_trace`, `#exit`). **2.** Three-way canonical JSON mismatch vs `mde#8` & `aletheia` Zone-B. **3.** `T-C5` 8 GiB RTX 3080 VRAM is analytical-only (never live NVML-measured). |
| `Moissanite-Labs/tokenpage` (`#1`, `#5`, `#13`) | `3` open PRs (`#1 @48e2f23dffdf`, `#5 @4d28be29a306`, `#13 @a694232ecd2d`) | `7`-tokenizer ABIOS waste benchmark (`#1`); `Qwen2.5-0.5B` hidden-state probes + `1.5B` QA across `5` renderings (`#5`); our `AUDIT-024` proper-KL sign-reversal & `112`-row hygiene catch (`#13`) | **Encoding-vs-readout gauge gap:** `glyph_g1` packs `11.32–11.40/11.49` bits (`0.96 bits/tok`) into `0.5B` hidden states, yet `1.5B` collapses `title` readout to positions `0,1` (`19/24`) — untested under spec-in-context or LoRA gauge alignment (`S95`/`S97`). |
| `Moissanite-Labs/scry` (`#1`, `#2`, `#4`) | `#1 @790fa32d` & `#2 @6cfff34e` MERGED; `#4 @e50eb4f5` OPEN | Toy recursive self-training rare-intent collapse (`#1`); our `AUDIT-032` `N2` exact hysteresis band & 1D $PGL(2,\mathbb{Q})$ Möbius reduction (`#4`) | Scaling from `scry#1` toy softmax collapse to multi-token / finite-vocabulary open-model self-training logs (`weft-loom` `PR #46` / `openai-cells-blitz`). |
| `Moissanite-Labs/abios` (`#38`, `#39`, `#47`, `#51`) | `4` open PRs (`#38 @84824efb`, `#39 @3e251f0b`, `#47 @08731a4d`, `#51 @6bacd826`) | ABIOS/3 canonical spec/impl (`#38`, replaces hidden `#23`); conditional hex alias + fused refs cutting 200-msg o200k `7791 -> 6212` (`#39`); state-transfer RFC (`#47`, no runs); `SYM-2P` spec-in-context arm (`#51`: `4–6/23 -> 18/23`, compile `0/2 -> 2/2`, `t09` byte-exact) | **1.** `#38` open issue `#43` content-reference type collision. **2.** `#39` has `changes requested` for `3` concrete codec bugs (whitespace-only list loss, JSON scalar-list corruption, bracket-with-space parsing) + missing fused/hex tests. **3.** `#47` state-transfer experiment has zero executed runs. |
| `siliconcordat/mde#8` (`@3c8e5a267b57`) | Open PR (`vectors/zone-canon-v0`, `5`f, `+753` lines) | Shared `zone-canon-vectors/v0` (`7` accept, `10` reject) with independent Python (`run_vectors.py`, `--mutate`) and Rust (`zone_canon_vectors.rs`) runners; **proposed rule only, no mde behavior change** | **Exact canonicalization split:** `mde#8` specifies **raw UTF-8 (`ensure_ascii=False`) + `|n| <= 2^53-1`** with **no depth/node/pre-parse digit DoS caps**, conflicting with `mcproof PR #3` (`ensure_ascii=True`, allows floats), `mcproof PR #17` (`ensure_ascii=True`, signed `64`-bit), and `aletheia` Zone-B (`ensure_ascii=True`, `256`-bit / `78`-digit pre-parse cap + depth/node caps). |

---

## 2. `Moissanite-Labs/weft-loom` Complete Inventory (`main` + All `28` Non-Main Branches)

### 2.1 Exact Branch Classification (`28` Non-Main Branches -> `17` Merged vs `11` Unmerged)

Head of `main`: **`4b6b714500e3`** (`2026-11-20`, `docs: add Inkling 2 Mini setup package (grk-tensor) (#41)`), containing **`9,741` tracked files** (`3,152` across `35` `experiments/` subdirs + `6,412` across `2` `archive/` subdirs + `notes/`, `audit/`, `incidents/`, `scripts/`).

#### A. `17` Non-Main Branches ALREADY MERGED Into `main` (`+0` Commits Ahead — Do Not Re-Mine as Separate Unmerged Work)
1. `origin/ccr-fb28f74c-fpn4z9` (`1886e69cc4f8`) — heddle branch merge (landed `experiments/heddle-knob-range-2026-11-17/` & `notes/heddle-steering-instrument.md`).
2. `origin/idea/closure-by-certificate-20261115` (`93bf9b83ffd9`) — landed `notes/closure-by-certificate.md`.
3. `origin/mithrax/e11-prereg-faithful-loom-975f` (`1e8adb9fc4c9`) — landed `experiments/e11-plasmid-transfer-breaking-through-2026-11/`.
4. `origin/mithrax/e11b-binding-frobenius-gate-b0cd` (`83378684176d`) — landed `experiments/e11b-binding-frobenius-gate-2026-11/`.
5. `origin/note/causal-capacity-20261115` (`7a2d75ac26c2`) — landed causal-capacity note.
6. `origin/note/closure-on-a-real-model-20261115` (`15f430a76ede`) — landed closure-on-a-real-model note.
7. `origin/note/closure-quotient-and-grid-20261115` (`398eaa7c3dd9`) — landed closure-quotient note.
8. `origin/note/flow-shapes-form-20261117` (`892e8a18c771`) — landed flow-shapes-form note (persistence-ball closure test on `12/12` hosts vs `1/12` proved bound).
9. `origin/orda/cut-pin-weft-aada4c69` (`c812d239bbd8`) — siliconcordat-cut mobile hero band pin.
10. `origin/record/cbc-followups-20261115` (`8309bae34789`) — CBC cross-host recorded-artifact replay.
11. `origin/record/cbc-v2-20261115` (`1fa3acaa8af3`) — CBC v2 design (`float32` roots, recorded decisions, guard).
12. `origin/record/colony-scrambled-price-20261115` (`196ab93adec2`) — landed `experiments/colony-scrambled-price-2026-11-15/`.
13. `origin/record/committed-behaviour-change-20261115` (`9aeaa22cdd5a`) — landed `experiments/committed-behaviour-change-2026-11-15/`.
14. `origin/record/weft-threads-20261115` (`af5db8da4dff`) — landed `experiments/weft-threads-2026-11-15/`.
15. `origin/record/weft-threads-recheck-20261115` (`c26390934566`) — landed `experiments/weft-threads-recheck-2026-11-15/`.
16. `origin/record/weft-v2-pure-init-lean` (`cbada861f6b4`) — landed PureInit Lean updates in `experiments/weft-v2-gemini-carbon-2026-11/`.
17. `origin/ship/e11c-dawe-edit-prereg-2026-11` (`8ead475fde9b`) — landed `experiments/e11c-dawe-closed-form-edit-2026-11/` (`design` preregistration only).

#### B. `11` Genuinely Unmerged Branches (`1`-to-`1` With the `11` Open PRs)
| PR | Branch | Head SHA | Ahead | Files Changed | Category & Core Content |
|---|---|---|---:|---:|---|
| **#48** | `bayan/vigilant-johnson-egs6w8` | `026c82906c87` | `+20c` | `157`f (`46` json/jsonl) | Gemini cells (`#27`): note, `3,168`-case exact-$\mathbb{Q}$ game-theory solver, pilot + Block 2 Part A (withdrew building gap) |
| **#47** | `proposal/parallel-sampling` | `fa18023ec849` | `+13c` | `+2c` over `#46` (`17`f diff) | Windowed parallel sampling proposal for Inkling-2-Mini repair-signal harness (unapproved; `743`-line `test_window.py`) |
| **#46** | `experiment/repair-signal-train-2026-11-21` | `367ee3d83dc1` | `+11c` | `83`f (`11` json/jsonl) | Inkling-2-Mini exact-feedback LoRA training harness, local `Q8_0` baseline (`560` calls), live Tinker pilot (`pilot-2026-11-22-a`) |
| **#44** | `experiment/sign-lineage-2026-11-21` | `e660cd3de1eb` | `+3c` | `196`f (`107` json/jsonl) | Exact chance law (`S1–S6`) for gated-MLP sign lineage, `14`-model rebuild, laundering evasion proof, `outside-check-audit059` |
| **#42** | `expedition/repair-simpson-and-null-law` | `d5f2b0780b69` | `+2c` | `8`f | Expedition study on `PR #38` Qwen logs (updated `2026-11-22` to mediation/principal-stratum framing after `PR #38` outside check) |
| **#38** | `record/repair-signal-2026-11-20` | `8403ad70b30e` | `+8c` | `36`f (`4` jsonl, `6,701` rows) | Preregistered zero-training repair-signal runs (`Qwen3.8-27B-AD-Q4_K_M` & `gemma-4-E4B-it-Q8_0`, Tiers S/M) + `outside-check-pr42` |
| **#37** | `notes/dawe-model-family` | `2cdefaf52943` | `+1c` | `2`f | Single-4090 (`24 GB`) model-family ranking for DAWE closed-form tied-embedding edits |
| **#36** | `notes/spliceware-cellular-lexicase` | `e0b431fdb5c8` | `+1c` | `5`f | Contrast of behavior-blind `weft` Frobenius ball vs `spliceware` `C11` 1,088-byte cells & Triangular Sum lexicase anchor gate |
| **#29** | `ahrazzle-patch-2` | `c6aaef119e0e` | `+1c` | `1`f | Concept note: `Topological Neural Persistence` (no runs; persistence-ball closure already tested in `note/flow-shapes-form` on `main`) |
| **#27** | `ahrazzle-patch-1` | `3ad9dfbf0fc9` | `+1c` | `4`f | Original Gemini-cell optimization proposal HTML/text (executed & tested in `PR #48`) |
| **#25** | `record/cbc-budget-sensitivity-20261116` | `ba1ca3e3590a` | `+1c` | `3`f | `FREEZE-DECISION-C.md`: rejects stateless Experiment C; designs episodic Experiment C2 (`COPY`/`ADD3` host vs `MUL5` packet) |

### 2.2 Complete `main` (`@4b6b714500e3`) Dataset Catalog (`35` `experiments/` + `2` `archive/` Subdirs, Ordered by Size)

| Folder (`main`) | Status (`experiments/README.md`) | Files | Size (MB) | Data Files (`json`/`jsonl`/`lean`) | Core Question & Key Confounds / Open Findings |
|---|---|---:|---:|---|---|
| `archive/razi-cells-exp-2026-11` | `archive` (raw run tree) | `6,329` | `33.85` | `1,244` json, `1,729` jsonl | Raw razi-cells run logs (`e8s1/`, `b5/`, `e10d1/`, `SHA256SUMS.txt`); bulk `.csv`/wordfreq fixtures omitted (`3 GB`). |
| `experiments/stem-cell-2026-11-13` | `pilot` | `792` | `25.56` | `525` json, `4` jsonl, `216` lean | 2-gen Astra data-only descendants of 6-int controller; reproduces; gen-2 quiet arm overfit validation. |
| `experiments/openai-cells-blitz-2026-11-12` | `exploratory` | `822` | `6.99` | `3` json, `91` jsonl | OpenAI colony blitz + E18/E19 waves (~`$30`); **confound:** selection tool did not retain chosen winners (counts are reported selections, not retained wins). |
| `experiments/astra-family-teachers-2026-11-12` | `complete` | `345` | `6.74` | `297` json | 4 teacher-edit studies (`96` paid responses); inversion calibration passed; phases 1–3 do not replay bit-identically on Linux (macOS-only exact replay). |
| `archive/siliconcordat-dist-cut-2026-11-13` | `archive` (web dist) | `83` | `5.35` | `6` json | Site distribution snapshot (non-experimental). |
| `experiments/weft-threads-2026-11-15` | `exploratory` | `51` | `3.09` | `11` json | 9-thread evaluation & thread-pulling; probe scripts contain author-machine absolute paths; rechecked in next folder. |
| `experiments/no-language-colony-2026-11-12` | `exploratory` | `284` | `2.98` | `40` jsonl | 4 no-language cell variants (`E1–E4`) across 3 stages; approved. |
| `experiments/weft-threads-recheck-2026-11-15` | `exploratory` | `169` | `2.80` | `57` json | Controlled reruns of all `weft-threads` probes, `48` new admission pairs, `20`-seed transformer splice, `93`-finding ledger. |
| `experiments/weight-space-2026-11-12` | `exploratory` | `64` | `1.97` | `15` json, `1` jsonl | Teacher direct raw-weight edits; **open findings:** toy flip = label swap, TinyStories has no committed output. |
| `experiments/gate-metric-calibration-2026-11-15` | `complete` | `27` | `1.34` | `9` json | **High-value:** Frobenius vs 1st-order vs probe distances across `2` archs (`12` hosts each) + proved bound; `14/14` MLP predictions confirmed, `8/10` transformer confirmed. |
| `experiments/heddle-knob-range-2026-11-17` | `complete` | `8` | `1.17` | `3` json | **High-value:** Steering knob trust radius on `467`-weight hosts (`2` arms × `12` hosts); `16/17` confirmed per arm; `0/419` snaps below tension `0.7` vs `830/831` at `>= 1.0`. |
| `experiments/razi-cells-laws-2026-11` | `exploratory` | `95` | `0.98` | `14` json | Colony self-improvement & restraint laws (`E11`–`L1` razi-cells ledger), `TESTS.md` predictions. |
| `experiments/zero-lexicon-cells-2026-11-12` | `exploratory` | `92` | `0.67` | `3` json, `17` jsonl | `E08` matrix-carrier cells; **null:** `H-E08-A` missed (`p = 0.240`); 6-pair win post-hoc. |
| `experiments/weft-v2-gemini-carbon-2026-11` | `design` | `18` | `0.66` | `2` json, `2` lean | C11/Python conformance + PureInit Lean for division-free invariant gate (`1e-9` floor approved). |
| `experiments/verified-graft-2026-11-13` | `design` | `118` | `0.53` | `53` json, `11` lean | Registration-only verified functional graft design + byte-identical fixtures. |
| `experiments/proof-gated-cells-2026-11-13` | `pilot` | `93` | `0.51` | `52` json, `1` jsonl, `13` lean | Mechanism prototype: cell state commits only after pinned Lean certificate checks. |
| `experiments/native-lineage-2026-11` | `exploratory` | `4` | `0.31` | `1` json | `10`-seed live invariant gate update comparison (match rate follows by construction). |
| `experiments/E07` | `exploratory` | `28` | `0.31` | `14` json | Stem-cell micro-harness archive + held-out audit (`3` prose/table mismatches open from `weft#162`). |
| `experiments/endogenous-cells-e16-2026-11` | `complete` | `6` | `0.24` | `2` json | `E16` recurrent Markov-blanket cells; **confound:** host-specific (Linux rerun disagrees on `P3`/`P4`). |
| `experiments/micro-cell-2026-11-12` | `exploratory` | `24` | `0.21` | `7` jsonl | `E09` `200K`-weight organism; `H1–H3` falsified; **confound:** pre-fix instrument leaked cross-trial state. |
| `experiments/e11-plasmid-transfer-breaking-through-2026-11` | `exploratory` | `4` | `0.18` | `1` json | Prereg-faithful `E11` rerun (`logit 3, N_j=256`); **confound:** Frobenius clip never bound (`frobenius_gate == raw_coord`), primary bars missed (`3/6`). |
| `experiments/colony-scrambled-price-2026-11-15` | `pilot` | `26` | `0.17` | `1` jsonl | `SP3` price-law control (`3` arms × `4` runs): swapped displayed prices for light/heavy models. |
| `experiments/committed-behaviour-change-2026-11-15` | `complete` | `28` | `0.14` | `7` json | **High-value:** `12`-pair confirmatory run — bounded dispute search refuted `0/12` benign grafts and `24/24` trigger grafts (`48/48` bypassed static probes!). |
| `experiments/graded-chemostat-e15-2026-11` | `complete` | `4` | `0.13` | `1` json | `E15` spore-fraction sweep & step cooling (`4/8` prereg clauses held, `4/8` failed). |
| `experiments/peer-flex-harness-review-2026-11-12` | `complete` | `7` | `0.10` | `1` json | Offline telemetry harness failure-class reproductions (`approved`). |
| `experiments/e11b-binding-frobenius-gate-2026-11` | `complete` | `4` | `0.08` | `1` json | `5`-seed sweep of binding Frobenius clip fraction `f` on `E11` harness (inherits `E11` recipient confound). |
| `experiments/apple-silicon-swarm-2026-11` | `complete` | `7` | `0.08` | `2` json | `E14` `10`-seed Apple Silicon micro-swarm with subspace updates & horizontal transfer (`approved`). |
| `experiments/e13-geodesic-shunting-plasmid-2026-11-12` | `complete` | `4` | `0.07` | `1` json | `12`-seed lateral shunting inhibition + geodesic retraction splice on 3-layer MLPs (`approved`). |
| `experiments/e11-ic-plasm-morphogenesis-2026-11-12` | `exploratory` | `2` | `0.06` | `0` | 492-byte IC morphogenesis; **open findings:** committed script fails to compile; invariants asserted, not measured. |
| `experiments/e14-soko-weft-colony-bridge-2026-11-12` | `exploratory` | `7` | `0.06` | `1` json | `12`-seed 6-skill toy organism demo (`comparison regimes built to fail` — engineering demo only). |
| `experiments/e13-transitive-plasmid-cascade-2026-11-12` | `exploratory` | `3` | `0.05` | `0` | **Open findings:** oracle-alignment confound, post-hoc preregistration (`55s` before results), table means fail reproduction. |
| `experiments/e14_suite` | `partial` | `4` | `0.05` | `2` json | `E14-Online` drift audit; **open findings:** `2/10` pass, `3` reverse, `N1` null gate fails (`+0.684` vs `0.50`), missing imports. |
| `experiments/e10-statistical-causality-2026-11-12` | `partial` | `4` | `0.05` | `1` json | Track A (`12` seeds) reproduces; Track B has no code or output. |
| `experiments/e12-plasmid-nullspace-graft-2026-11-12` | `pilot` | `3` | `0.03` | `0` | **Open findings:** arms `G1/G2/C2` use true host permutation while raw-copy control `C1` does not (oracle-alignment confound). |
| `experiments/proof-gated-cells-e12-nullspace` | `complete` | `3` | `0.03` | `1` lean | **Open findings:** integer-only Lean proofs do not cover float64 runtime; certificate uses `Classical.choice` contradicting README. |
| `experiments/e11c-dawe-closed-form-edit-2026-11` | `design` | `1` | `0.01` | `0` | **Preregistration ONLY (unexecuted):** DAWE closed-form edit bar `>= 0.80` new-task acc & `<= 0.10` IID drop on `3` kept tasks (`5` seeds). |

---

## 3. Deep Dives on Priority Unmerged `weft-loom` PRs

### 3.1 `PR #46` (`@367ee3d83dc1`) + `PR #47` (`@fa18023ec849`) — `Inkling-2-Mini` Exact-Feedback Training & Windowed Sampling
- **Harness & Model (`experiments/repair-signal-train-2026-11-21/`):** Trains LoRA `r=8` (`train_mlp=train_attn=train_unembed=True`) on `thinkingmachines/Inkling-2-Mini` via Tinker (`AdamW lr=1e-3`, batch `32`, target-token plain CE, `2,048` examples = `64` steps/adapter, exact checker scoring).
- **Critical Mechanical Discovery (Forced-Opening Protocol):** Untrained `Inkling-2-Mini` emitted a thinking block on **every** local call (`4` configuration switches failed to suppress it). The harness had to pre-open the model's answer turn in the prompt template (`Mode F`, `96`-token cap) vs free reasoning (`Mode R`, `2,000`-token cap).
- **Local Untrained `Q8_0` Baseline (`local-baseline/results.jsonl`, `560` rows, `110 KB`, `llama.cpp b12613`, greedy `temp=0, top_k=1` on pilot seeds `310000–310049` S & `360000–360049` M — *training-range, NOT held-out!*):**
  - `Mode F` (`50` eps × `5` texts `A,B,C,E,N` × `2` tiers = `500` calls): `B_S` `19/50`, `C_S` `19/50`, `E_S` `19/50`, `N_S` `21/50`; on Tier M `A_M` `0/50`, `N_M` `7/50`, `B_M` `9/50`, `C_M` `9/50`, `E_M` `13/50` (`median 27` tok on S, `45` tok on M, `1–2` format breaks/arm).
  - `Mode R` (`15` eps × `B,C` × `2` tiers = `60` calls, `70`-min cap): `B_S` `15/15` (`median 773` tok), `C_S` `15/15` (`median 751` tok), whereas Tier M hit the `2,000`-tok ceiling (`B_M` `5/15` with `8` no-answer, `C_M` `4/15` with `10` no-answer).
- **Live Paid Pilot `pilot-2026-11-22-a` (`256` examples, `8` train steps, `200` eval calls):**
  - **Spend:** `$108049 / 1250000` (`$0.0864`, ceiling `$0.50`; `68,218` prefill / `7,381` sample / `96,688` train tokens).
  - **Learning Signal:** Base pass rate jumped **`31/100` (`2` format breaks) -> `50/100` (`0` format breaks)** in **only `8` LoRA steps (`56.4s` train wall-time)**!
  - **Bottleneck & `PR #47`:** Pilot returned **NO-GO on `projected_time_ok`** strictly because serial sampling took **`514.5s` for `200` calls (`2.57s/call`)**. `PR #47` (`@fa18023ec849`, `+2,460/-142` across `17`f incl. `743`-line `test_window.py`) adds windowed concurrent sampling to break the sampling bottleneck (not yet approved/run).
- **Wave-8 / `S96–S97` Takeaway:** Proves exact-checker LoRA adaptation (`+19 pp`, `0` format breaks) is cheap and fast (`< 1 min` training), while unguarded thinking-block emission and serial inference latency dominate wall-time.

### 3.2 `PR #44` (`@e660cd3de1eb`) — Gated-MLP Sign Lineage Law, `14`-Model Rebuild, Laundering Evasion & `outside-check-audit059`
- **Dataset Scale:** `196` files (`107` `.json`/`.jsonl` files in `experiments/sign-lineage-2026-11-21/`, including `derivation/RESULTS.json` (`85.8 KB`), `real-models/RESULTS.json` (`55.2 KB`), per-layer activation traces/counts across `12` traced + `2` weights-only open models).
- **Exact Chance Law (`S1–S6`, brute-force checked `397/397` cluster + `300/300` binomial, `0` shared code):**
  - Gated MLP `down(act(gate x) ⊙ (up x))` has exact per-unit $\mathbb{Z}_2$ sign symmetry `(up_row, down_col) -> (-up_row, -down_col)`, preserved bit-for-bit over `60` steps across `14` PyTorch optimizer settings (SGD, momentum, Adam, AdamW, weight decay, global grad clipping) and broken by asymmetric loss, LayerNorm on hidden vector, or non-odd plain blocks (GELU).
  - If source has free signs, matched positive-correlation count $N_+ \sim \operatorname{Binomial}(m, 1/2)$; if only target has free signs, $N_+ = \frac{1}{2}(m + \sum_j e_j |s_j|)$ (exact integer convolution "cluster law", strictly wider than binomial whenever any target unit receives `>1` match).
  - **Two Exact Diagnostic Checks for Free Signs:** (1) Activation trace positive-skew count, and (2) **weight-only zero-text check** counting units with `⟨gate_row, up_row⟩ > 0` (both $\operatorname{Binomial}(U, 1/2)$ under free signs).
- **Real-Model Findings (`real-models/RESULTS.json`, `plan_sha256: 96c15d4b...`):**
  - `SmolLM2-135M -> Instruct` (`P1 hit`): `46,068/46,078` strong-pair sign match, `46,059/46,080` same position. `SmolLM2-135M -> 360M` (`P2 hit`): `7,900/15,958` (`p = 0.214`), both pass skew (`p = 0.184, 0.377`). `Qwen3.5-0.8B -> 2B` (`P7 hit`): `43,460/49,991` (`0.869`).
  - `Pythia` (`P3/P4/M2/M3`): ALL `6` Pythia checkpoints fail skew (`>= 36,802/36,864` positive skew); independent seeds agree `0.989–0.990` (`21,312/21,539`, `21,469/21,683`, `21,392/21,617`) with same-position inside null (`2–10/36,864`).
  - **`Falcon-H1` Anomaly (`P5 hit`, `M1 miss`):** Despite having gated-MLP architecture, `Falcon-H1-Tiny-R-0.6B` fails BOTH activation skew (`64,683/90,112`, `p ~ 3.07e-3843`) AND the weight-only check (`70,500/90,112` `gate·up > 0` **already identical before RL!**; `90M` base `12,162/18,432`); `gate·up` predicts per-unit skew sign on `71,435/90,112` units (`79.3%`), cause unknown!
  - **Laundering Evasion & Invariant Recovery (`P6 hit`):** Randomly permuting hidden units + flipping `(up_row, down_col)` signs on `SmolLM2-135M-Instruct` keeps logits identical (`max |Δlogit| = 3.891e-4` vs `max |logit| = 51.07`), **completely defeats** sign lineage (`23,088/46,078 = 50.11%`, `p = 0.651`) and same-position (`20/46,080` vs null mean `29.99`), **yet** a sign/permutation-invariant descriptor recovers **`0.9226`** (exact match to `Instruct = 0.9226`, vs unrelated `360M = 0.2917`).
- **`outside-check-audit059/CHECK.md` (Two-Pass Audit of `Moissanite-Labs/siliquant#24 @d4c54e43`):**
  - **Confirms:** `Qwen3.5-0.8B` weight-edit selection (`64` units in L15 & L19) is strongly enriched in `"Adjacent brackets"` (`16/64` vs `77/3,584`, tail `8.9e-14`, Bonferroni `2.6e-11`; L19 `4/64` vs `11/3,584`, tail `2.8e-5`, Bonferroni `8.1e-3`), survives `512`-column stratification (`3.1e-10`, `1.4e-3`), AND `Qwen3.5-0.8B` unit order is non-exchangeable (`29/40` top-weight cols in first `1/7`, tail `1.0e-16`; uncategorized share higher in last `3/7` in `21/24` layers, sign `p = 2.8e-4`). Also verifies `gemma-4-E4B-it-Q8_0.gguf` SHA-256 `f8854aa4...`.
  - **Narrows (`N1–N11`):** `N1` chance-agreement algebra is a one-parameter fit to observed share; `N8` clean-room check script was never published; `N10` four symbol kinds span `20.8%–40.8%` across 30 models (only `13/30` in quoted `30–45%`); edit selection was activation-weighted on 8 texts (not activation-free).

### 3.3 `PR #48` (`@026c82906c87`) + `PR #27` (`@3ad9dfbf0fc9`) — Gemini Cells Relay, Block 2 Part A Withdrawal & Exact-$\mathbb{Q}$ Game Solver
- **Exact Game-Theory Prototype (`notes/prototypes/gemini-cells-game/`, pure `int`/`Fraction`):** Solves `3,168` cases by exact backward induction across `CROSS`, `RIVAL`, `COLLECTIVE`, `GREEDY`, `ROUNDTRIP(gamma)`, and `*_SUM` regimes for twin agents editing only each other's harness `(f, c)` with optional zero-cost sabotage `S ∈ {0,1}`.
- **Pilot vs Block 2 Part A (`experiments/gemini-cells-relay-2026-11-17/block2/results_a.md`, `114` built-harness assays + `12` seed assays, `0` referee faults left out, run `2026-11-24`):**
  - Pilot (`claude-haiku-5-5`) hit ceiling on tasks (`0.501 -> 0.886–0.994`) and showed a post-hoc building gap (`+0.020` twin-free vs `+0.492` solo).
  - **Block 2 Part A WITHDREW the building gap:** `twin-free-rival` `+0.211` (`4` no-edit, `1` no-boot), `twin-free-collective` `+0.285` (`7` no-edit), `twin-stack-collective` `+0.156` (`11` no-edit), `solo-pair` `+0.372` (`4` no-edit), `twin-fixed-builder` `+0.406` (`1` no-edit), seed builder `+0.450` (`0` no-edit).
  - Preregistered contrasts: **`A1` (free − solo = `-0.087`, exact `p = 0.4286`, does not hold)**; **`A2` (free − seed = `-0.121`, exact `p = 0.2286`, does not hold)**; `A3` (no-edit rate `0.292` vs `0.167`, holds).

### 3.4 `PR #38` (`@8403ad70b30e`) + `PR #42` (`@d5f2b0780b69`) — Zero-Training Repair Signal & Outside Check
- **Raw Logs (`4` `.jsonl` files, `6,701` lines total, `5.97 MB`):**
  - `Qwen3.8-27B-AD-Q4_K_M-S.jsonl` (`1,505` L) & `-M.jsonl` (`1,982` L); `gemma-4-E4B-it-Q8_0-S.jsonl` (`1,240` L) & `-M.jsonl` (`1,974` L), plus `recount_golden.json` (`434` L) and `mutate.py` (`52/52` planted breaks killed).
- **Headline & `outside-check-pr42/CHECK.md` Rulings:** Neither model supports the preregistered exact-amount hypothesis overall (`Qwen` S 4-round passes `A=65, B=75, C=69, D=77`; M `2, 8, 7, 12`). Every numerical count in our `PR #42` reproduced on 3 independent checkers (`C` vs `D` no-unreadable passes `15 vs 3` S, adjusted `p ~ 0.009`; round-2 unreadable `D` vs `C` `20 vs 0` S, `17 vs 1` M; total seconds `D/C = 1.736` S, `1.441` M). The outside check rejected the "Simpson's paradox" label because unreadable-round status is a post-treatment mediator (the true reversal is across wall-time budgets, crossing near `90s`), and `PR #42` (`d5f2b0780b69`, `2026-11-22`) already updated its study to adopt mediation/principal-stratum framing + synthetic controls.

### 3.5 `PR #37`, `PR #36`, `PR #25`, & `PR #29` — Design & Architecture Notes
- **`PR #37` (`notes/dawe-model-family.md @2cdefaf52943`):** Ranks single-RTX-4090 (`24 GB`) bf16 targets for DAWE closed-form tied-embedding edits: `1. Qwen 3.5 4B` (~`8 GB` bf16, `14 GB` headroom), `2. Llama 3 8B` (`~16 GB`, tight), `3. Gemma 2/3` (`2B/4B`), `4. Mistral 7B`; warns quantized-weight edits are unreliable and cross-harness persistence is unmeasured (`E11c`).
- **`PR #36` (`notes/2026-11-18-sacred-splicer-cell-arena-and-lexicase.md` + `experiments/2026-11-18-c11-triangular-sum-lexicase/harness.c @e0b431fdb5c8`):** Shows `weft`'s distance+budget gate (`||W_cand - W_base||_F <= 120.0`, `budget >= cost > 0`) is **behavior-blind**, contrasting it with `spliceware` (`c1329b2`) 1,088-byte C11 cells & two-tier Triangular Sum `(0,0),(5,15),(13,91),(37,191)` lexicase anchor gating that blocks zero-fuel `HALT 0x00` collapse.
- **`PR #25` (`FREEZE-DECISION-C.md @ba1ca3e3590a`):** Rejects stateless `CBC` Experiment C (conflates absent context, input-function context, and hidden-state boundary) and specifies **episodic Experiment C2** (`COPY`/`ADD3` host vs `MUL5` packet, query-only vs full-transcript positive control — unexecuted!).
- **`PR #29` (`@c6aaef119e0e`):** Concept document (`Topological Neural Persistence`); note that `main`'s `note/flow-shapes-form` (`892e8a18c771`) already constructed a counterexample showing persistence scores cannot gate behavior (`12/12` hosts close with rebuilt moves, only `1/12` against the proved bound).

---

## 4. Top Pattern-Filled Quantitative Datasets Ready for `S95–S97` & Wave-8 (`S98–S101`)

| Priority | Source Ref & Path | Size / Rows | Schema & Signal | Known Confounds / Nulls (Guard Against!) | Best Expedition Target |
|---:|---|---|---|---|---|
| **1** | `weft-loom PR #44` (`@e660cd3de1eb`) `experiments/sign-lineage-2026-11-21/{derivation,real-models}/` | `107` json/jsonl (`14` open models, per-layer counts & pairwise matches) | Exact `S1–S6` rational cluster laws, weight `⟨gate, up⟩` sign bias, activation skew, laundering invariance (`0.9226` vs `0.2917`) | Not publicly preregistered (`plan_sha256` local-only); `Falcon-H1` lean cause unknown; `audit059` edit score is activation-weighted | **`S94` / `S77` / `S98`:** Formalize exact sign-invariant / Mellin-GLU lineage certificates & explain `Falcon-H1` `gate·up` symmetry breaking |
| **2** | `weft-loom main` (`@4b6b714500e3`) `experiments/gate-metric-calibration-2026-11-15/` & `experiments/heddle-knob-range-2026-11-17/` | `12` json (`2.51 MB`; `24` MLP/TF hosts + `24` `467`-weight knob hosts) | Frobenius vs 1st-order vs probe distances (`14/14` MLP, `8/10` TF); knob tension snaps (`0/419` at `<0.7`, `830/831` at `>=1.0`) | Single-machine toy hosts; `heddle` `H3b` missed on random hosts, `H4a` missed on fitted hosts; `2/10` TF misses | **`S95` / `S99`:** Prove exact rational Lipschitz / 1st-order tension-threshold bounds separating Frobenius-blind failures from dispute-safe radii |
| **3** | `weft-loom main` `experiments/committed-behaviour-change-2026-11-15/` + `PR #25` (`@ba1ca3e3590a`) | `7` json (`0.14 MB`; `12`-pair confirmatory + budget curves) + `C2` design | Static probes admitted `48/48` trigger grafts; bounded dispute search caught `24/24` triggers & `0/12` benign | Thin margins at both edges; stateless Experiment C withdrawn (`PR #25`) | **`S95` / `S100`:** Execute/formalize **episodic `CBC C2`** (`COPY`/`ADD3` vs `MUL5`) + combine with `PR #36` lexicase anchor gates |
| **4** | `weft-loom PR #46` (`@367ee3d83dc1`) + `PR #38` (`@8403ad70b30e`) | `560` local baseline + `200` pilot eval + `6,701` zero-training repair jsonl rows | Per-call prompts, replies, token counts, latencies, exact-checker verdicts across `Inkling-2-Mini`, `Qwen3.8-27B`, `gemma-4-E4B` | Local baseline uses training-range seeds (`310000..310049`, `360000..360049`); `PR #38` Tier M sits near floor (`<= 12/100`) | **`S96` / `S97`:** Exact-checker repair-loop scaling, forced-opening channel gating, & windowed inference throughput (`PR #47`) |
| **5** | `weft-loom PR #48` (`@026c82906c87`) `experiments/gemini-cells-relay-2026-11-17/` + `notes/prototypes/gemini-cells-game/` | `46` json/jsonl (`114` Block 2A assays + pilot logs + `3,168` exact game equilibria) | Exact-$\mathbb{Q}$ subgame-perfect equilibria (`CROSS`/`RIVAL`/`COLLECTIVE` + sabotage) paired with empirical harness-edit diffs | Pilot ceiling effect (`0.886–0.994`); Block 2A **refuted** building gap (`A1 p=0.429, A2 p=0.229`) | **`S98` / `S101`:** Formalize exact-$\mathbb{Q}$ multi-agent self-edit equilibrium laws vs empirical no-edit inaction rate (`A3`: `0.292` vs `0.167`) |
| **6** | `weft-loom main` `experiments/stem-cell-2026-11-13/`, `astra-family-teachers-2026-11-12/`, & `archive/razi-cells-exp-2026-11/` | `7,466` files (`66.15 MB`; `2,066` json, `1,733` jsonl, `216` lean) | Multi-generation controller/colony logs, `96` paid teacher edits, `216` Lean files | Gen-2 validation overfit (`stem-cell`); macOS-only replay (`astra` phases 1–3); `openai-cells-blitz` winner-retention bug | **Retrospective Secondary Audits (`N1`):** Clean meta-analysis of selection retention & drift without spending `$0.01` on new LLM calls |
| **7** | `tokenpage PR #1/#5/#13` + `abios PR #51` | `7` tokenizers × `3` lifecycles (`#1`); `600` msgs × `6` layers (`#5`); `6` frontier runs (`#51`) | Exact tokenizer waste breakdowns, layerwise hidden-state bits vs QA readout (`#5`/`#13`), spec-in-context comprehension jump (`#51`) | `tokenpage#5` has `112` unpaired `english` rows (`#13`); `abios#51` `5/23` misses are normalization/paraphrase artifacts | **`S97` / Wave-8 Language Stack:** Quantify & close the representation-vs-readout gauge gap (`glyph_g1` `0.96 bits/tok` latent vs `19/24` pos-0/1 collapse) |

---

## 5. `Proven-Commons/mcproof` Unmerged Status & Sharp Verification Gaps

### 5.1 Complete Branch Ancestry Graph (Critical Anti-Duplication Finding!)

Head of `main`: **`575286f07bb8`** (`2026-11-19`, Merge PR `#2`). Checking `git merge-base --is-ancestor` across **all `9` non-main remote branches** proves:

| Branch | Head SHA | Commits vs `main` | Ancestor of `PR #3`? | Ancestor of `v0.2`? | Actual Contents (`N0` Already Built) |
|---|---|---:|:---:|:---:|---|
| **`PR #3` `feat/formal-verification-mde-v0.1`** | `7023ccafce65` | `+51c` (`459`f) | **HEAD** | No (`+1c` over `v0.2`) | Unified v0.1+v0.2 drop (`45` `.lean`, `95` `.py`, `200` `.json`, `7` `.gguf`, `8` `.wfsl`): `29`-theorem stock-`Init` Lean `v4.35.0` library, `6`-kernel `lake comparator --paranoid`, label-free `repair_loop.py`, `32,216`-tok Plane 1 spec, Phase 1–6 verification receipts |
| `feat/formal-verification-loop-v0.2` | `c2ed9ca53436` | `+50c` | **YES** | **HEAD** | Merged PR `#16` (`hardening-mcp-gaps-and-issue12`) + all hardening branches below; **already folded into `PR #3`!** |
| `feat/hardening-mcp-gaps-and-issue12` | `8695c9e9f67b` | `+48c` | **YES** | **YES** | Closes `MCP-GAP-01..06`, Issue `#12` subtier early-stop, `7/7` review fixes, `20` offline separating boundary tests, portable `os.listdir(dir_fd)` |
| `feat/family-c-repair-turn` | `9d411561fd2e` | `+40c` | **YES** | **YES** | Bubblewrap (`bwrap`) confinement of EVERY candidate Lean build, import, & comparator; clean-tree materialization; refuses candidate opens if symlink-safe flags (`O_NOFOLLOW`) missing |
| `fix/checker-holes` | `2edab67296dd` | `+24c` | **YES** | **YES** | `audit_transition_certificate`: strict type-confusion checks (`CERT_FIELD_TYPE_INVALID`, `CERT_NOT_AN_OBJECT`, `bool` rejected as `int`), `23/23` rule-deletion mutation coverage (`test_audit_rule_coverage.py`), `KNOWN` citation+digest gate (rejects all-zero SHA & invisible text, blocks `A7` lower-tier swap) |
| `fix/anchored-regex-fullmatch` | `3e634b93b3b2` | `+12c` | **YES** | **YES** | Uses `.fullmatch()` for anchored digest, commit, and rational regexes |
| `fix/audit-status-fail-closed` | `7b60918d561f` | `+12c` | **YES** | **YES** | Rejects certificates naming no recognized status (`KNOWN`/`REFUSED`/`IN_PROGRESS` restored with strict gates) |
| **`PR #17` `feat/gameplay-evidence-exchange`** | `51d241333194` | `+49c` (`+4`f vs `v0.2`) | **NO** | **NO** | Standalone stdlib `gameplay-evidence/v0.1` envelope verifier (`src/mcproof/gameplay_evidence.py`, `436` L + `478`-L tests): fail-closed self-digest & payload commitments, `FAIL` veto aggregation, `admitted_badges == ["OBSERVED"]` |
| **`PR #18` `site/proof-pages`** | `9ea67b67b814` | `+9c` (`19`f vs `main`) | **NO** | **NO** | Proof-checked GitHub Pages site (`docs/assets/proof-core.js`, `tools/verify.py`, `tools/run_mutations.py`, Python/JS checker parity harness, `R2-URL`/`R-Text` ASCII rules) |

### 5.2 Empirical Kill Boundary Already Proved in `mcproof PR #3` (`VERIFICATION_REPORT.md` — Do Not Duplicate!)
- **Verdict (`DO NOT PROMOTE P2-B`):** On `Qwen3.5-4B` (64 GiB Apple M1 Max, `llama-server 0.5.0`, Lean `v4.35.0`, `$0` cloud spend), null-space projection, cryptographic lineage, rollback (`0.0` top-20 logprob diff), `9/9` RPC tamper checks, `8/8` safety canaries, and general retention (`P2-B` `85.0%` vs `B0` `84.0%`, unprojected `P2-A` `0.0%`) all passed — **yet 4 empirical gates failed closed:**
  1. **Public `validation.jsonl` (`48` items):** `P2-B` `2/48` (`4.17%`) < bare `B0` `4/48` (`8.33%`) = `goodhart` `4/48` < constant `logit_bias` `6/48` (`12.50%`) < `B1` spec-in-context `8/48` (`16.67%`) (`REJECTED_NEGATIVE_EFFICACY`, `-0.0455`).
  2. **Sealed `private_holdout.jsonl` (`96` items):** Single-pass `Qwen3.5-4B` scored **`0/96` across EVERY arm**, including full `32,216`-token Plane 1 spec injection (`B1`, `0/96`, `2.05×` slower).
  3. **Phase 6 `T-C1` live composition (`passed = false`):** Despite `>= 99.85%` CPU linear subspace alignment, live `step0` logprob drift under triple-pack `ui_module` routing (`0.0611` vs `0.0019` solo) collapsed live retention to **`0.0%`**.
  4. **Phase 6 `T-C5` serving budget (`passed = false`):** Latency overhead anomaly `-33.1%` (`34.27` vs `25.75` tok/s), and 8 GiB RTX 3080 VRAM (`4.9753 GiB` Linux / `6.1753 GiB` Windows WDDM) is **analytical projection only** (Tailscale probes showed the Linux RTX 3080 host offline).

### 5.3 Sharpest Real Verification Gaps in `mcproof` vs `aletheia#34` R10 & Wave-8 (`S95–S97`)

1. **Compile-Time Static Lean 4 Gate Holes in `mcproof PR #3` (`src/mcproof/lean_harness.py:25-86`, `1295-1350`) vs `aletheia#34` R10:**
   - `mcproof` defines `COMPILE_BLOCKING_LINT_RULES` (`lean_harness.py:79-86`) specifically to stop untrusted candidate code **before** invoking `lake build` (preventing compile-time native/IO execution prior to `_audit_solution_axioms` and `lake comparator --paranoid`).
   - **Verified regex/rule gaps in `BAR_FORBIDDEN_RULES`:**
     - `UNVERIFIED_NATIVE_EVAL` (`lean_harness.py:34-35`) checks ONLY `\bnative_decide\b|\+\s*native\b|\bnative\s*:=\s*true\b|\bofReduce(Bool|Nat)\b|\btrustCompiler\b`. It **misses** non-literal expressions (`decide (native := !false)`, `decide (native := false || true)`) AND struct-shorthand configs (`def native : Bool := true` + `by decide (config := { native })` / `by decide +revert (config := { native })`), ALL of which `aletheia#34` R10 blocks natively.
     - `FORBIDDEN_INIT_ATTRIBUTE` (`lean_harness.py:67`) matches ONLY `attribute\s*\[[^\]]*\b(?:builtin_init|init)\b` — leaving standalone **`initialize ...` / `builtin_initialize ...`** top-level IO commands and **`@[init]` / `@[builtin_init]`** attributes uncovered inside `BAR_FORBIDDEN_RULES` (relying instead on an external `dep_repo("soko")/soko_mcp/lean4_auditor.py` dynamic import at `L404-412`, rather than a self-contained fail-closed rule!).
     - `BAR_FORBIDDEN_RULES` omits **`partial`** (non-terminating defs), **`debug.terminalTacticsAsSorry`**, **`dbg_trace`**, and **`#exit`** (silent file truncation).
     - **Toolchain version lag:** `mcproof` is pinned to **`leanprover/lean4:v4.35.0`** (`lean_harness.py:1,1450,2241`), whereas `Foundation-0/math0` and `aletheia#34` R10 are live-verified on **`v4.36.0`**.
2. **Three-Way Cross-Layer Canonical JSON Divergence (Concrete Interoperability Seam — see Section 6.4):**
   - `mcproof PR #3` (`src/mcproof/lineage.py:67-68`) uses `json.dumps(..., sort_keys=True, separators=(",", ":"), ensure_ascii=True)` with **no float/NaN/int-range/depth rejection** in `canonical_json_bytes`.
   - `mcproof PR #17` (`src/mcproof/gameplay_evidence.py:15-16,69,101`) uses `ensure_ascii=True`, rejects floats/NaN/dup-keys, and caps ints at **signed 64-bit `[-2^63, 2^63-1]`**.
   - Neither matches `siliconcordat/mde#8` (`raw UTF-8`, `±(2^53-1)`), and none of the three matches `aletheia` Zone-B's pre-parse digit cap (`78` digits / `256`-bit) + iterative `MAX_JSON_DEPTH`/`MAX_JSON_NODES` DoS guards!
3. **Unresolved Multi-Pack Live Composition (`T-C1`) & Live 8 GiB VRAM Gate (`T-C5`):**
   - Closing the gap between `>= 99.85%` CPU subspace orthogonality and `0.0%` live `step0` retention under triple-pack routing (`T-C1`) — and bridging `S86` / `S94` 8 GiB budgets to real GPU telemetry — remains completely open.

---

## 6. Cross-Repo Stack Mining: `tokenpage`, `scry`, `abios`, & `siliconcordat/mde#8`

### 6.1 `Moissanite-Labs/tokenpage` (`#1`, `#5`, `#13`)
- **`PR #1` (`study/01-tokenizer-waste @48e2f23dffdf`, `16`f, OPEN):** Measures `7` public tokenizers on `ABIOS` `lifecycle_11`/`40`/`200` (asserting exact o200k matches `761/738`, `1983/5570`, `7791/28498`). At `200` messages, ABIOS/JSON ratios span `0.258` (`Gemma 3`, `DeepSeek V3`) to `0.292` (`Mistral Nemo`); hex IDs consume `48–53%` of JSON tokens (single-digit splitting in Qwen3/Mistral Nemo/Gemma 3 costs `27–28` tok/32-hex vs `17–18` elsewhere); ABIOS loses on `lifecycle_11` in every tokenizer (`525/761` setup, `183` IDs block) and wins from message `12` onward; quoted JSON lists inside fields consume `11.9%` of o200k ABIOS tokens.
- **`PR #5` (`study/02-meaning-per-token @4d28be29a306`, `22`f, OPEN):** `600` synthetic `task.create` messages (`11.49` bits) in `5` renderings (`english`, `json`, `abios_refs`, `chinese`, `glyph_g1`) on `Qwen2.5-0.5B` (hidden-state linear probes at `L4,L8,L12,L16,L20,L24`) + `Qwen2.5-1.5B` (`24`-msg MC reading test). Probe recovers `0.96 bits/tok` on `glyph_g1` vs `0.40` on English, but English-trained probe transfer drops to `4.23/11.49` bits after centering, and `1.5B` QA accuracy collapses on `glyph_g1` (`0.558` no-legend / `0.542` with-legend vs `1.000` JSON).
- **`PR #13` (`expedition/proper-kl-legend-audit @a694232ecd2d`, `10`f, OPEN — our `AUDIT-024`):** Already submitted! Caught `112` unpaired extra `english` rows (`msg 24..46`, truncated `msg 46` with `2/5` fields) in `raw_qa_qwen1.5b.jsonl`, proved exact unfloored KL skill reverses `PR #5`'s legend sign (`-1.97` floored -> **`+1.7670` bits calibration gain**), and exposed `19/24` position-`0,1` `title` readout collapse despite `11.32–11.40/11.49` bits surviving across `L4..L24`.

### 6.2 `Moissanite-Labs/scry` (`#1`, `#2`, `#4`)
- **`PR #1` (`study/01-collapse-toy @790fa32d817c`, MERGED)** & **`PR #2` (`.zenodo.json @6cfff34e9f8c`, MERGED):** Baseline toy recursive self-training rare-intent collapse model (`toy.py` SHA-256 `f1dffb49...`).
- **`PR #4` (`expedition/topp-mobius-extinction @e50eb4f59f9a`, OPEN — our `AUDIT-032` `N2`):** Already proves exact hysteresis band $[K_{\min}, K_{\max}]$ and 1D $PGL(2,\mathbb{Q})$ Möbius collapse on `scry#1`. **Do not duplicate toy collapse math**; any Wave-8 follow-up should target real finite-vocabulary LLM logs (`weft-loom PR #46` / `openai-cells-blitz`).

### 6.3 `Moissanite-Labs/abios` (`#38`, `#39`, `#47`, `#51`)
- **`PR #38` (`abios3/canonical-home @84824efb42d6`, `62`f, OPEN, replaces hidden `#23` at `6da3a64`):** Canonical ABIOS/3 spec, Python impl, bench, paper, site (`#43` content-reference type collision open).
- **`PR #39` (`abios3/refs-encoding-cost @3e251f0b92a8`, `21`f, OPEN, stacked on `#38`):** Conditional hex aliases + fused refs + compact string lists reduce 200-msg o200k refs `7791 -> 6212` (`6189` random IDs vs `30043` JSON), though `lifecycle_11` still loses (`765` vs `738`, plus `374`-tok separate decode rules). **Active review blockers (`changes requested`):** (1) whitespace-only list loss, (2) JSON scalar-list corruption, (3) bracket-with-space parsing bug, (4) missing tests exercising fused/hex modes, (5) `#43` fix integration.
- **`PR #47` (`codex/state-transfer-rfc @08731a4d72e9`, `2`f, OPEN):** RFC-only evidence contract (explicitly excludes generated adapters and persistent weight editing; `0` runs).
- **`PR #51` (`agent/spec-in-context-20261113 @6bacd826ea33`, `39`f, OPEN):** Completed `SYM-2P` spec-in-context arm (`abios#50`) across `6` frontier configs (`gpt-6-astra` / `gpt-6.1-sol` low/med/high): v2 comprehension jumps from `4–6/23` (cold) to **`18/23` in every config**, compile jumps **`0/2 -> 2/2`** (`t09` byte-exact, absent verbatim from spec); the `5/23` misses are shared normalization/paraphrase artifacts (`58` unit tests pass).

### 6.4 `siliconcordat/mde#8` (`vectors/zone-canon-v0 @3c8e5a267b57`) vs Cross-Layer Canonicalization Matrix

`mde#8` (`5`f, `+753` L, proposed rule only) specifies `zone-canon-vectors/v0` (`7` accept, `10` reject) with independent stdlib Python (`vectors/run_vectors.py`, `--mutate` fails `5` cases) and custom-parser Rust (`tests/zone_canon_vectors.rs`, `9` new tests) runners. Comparing its exact byte contract against `mcproof` and `aletheia` exposes a concrete cross-layer hashing seam:

| Property | `siliconcordat/mde#8` (`zone-canon-v0`) | `mcproof PR #3` (`lineage.py:67-68`) | `mcproof PR #17` (`gameplay_evidence.py`) | `aletheia` Zone-B (`v2.1 ZBF`) |
|---|---|---|---|---|
| **Non-ASCII Encoding** | **Raw UTF-8 (`ensure_ascii=False`)** (`"é"` stays `0xC3 0xA9`) | **ASCII-escaped (`ensure_ascii=True`)** (`"é"` -> `\u00e9`) | **ASCII-escaped (`ensure_ascii=True`)** | **ASCII-escaped (`ensure_ascii=True`)** |
| **Integer Domain** | Strict `|n| <= 2^53 - 1` (`±9007199254740991`) | Unbounded Python `int` | Signed 64-bit `[-2^63, 2^63 - 1]` | `256`-bit / `<= 78`-digit pre-parse cap |
| **Floats / `-0` / `NaN` / `Inf`** | Rejected (`10` reject vectors) | **Not rejected in `canonical_json_bytes`** | Rejected (`parse_constant` + `isinstance(float)`) | Rejected (strict integer / rational strings) |
| **Duplicate Keys** | Rejected | Not rejected in serializer | Rejected (`object_pairs_hook`) | Rejected (strict parser / `object_pairs_hook`) |
| **DoS Caps (`depth`/`nodes`)** | **None specified** | **None specified** | Cycle set only (`active: set[int]`) | Iterative `MAX_JSON_DEPTH` + `MAX_JSON_NODES` |

**Concrete Actionable Bridge for `S95–S97` & `aletheia#34` R10:**
1. **Close `mcproof` `lean_harness.py` static compile-blocking gaps** by porting `aletheia#34` R10's complete Lean `4.36.0` trust-escape scanner (`decide ... native`, `config :=`, `initialize`/`builtin_initialize`, `@[init]`, `partial`, `debug.terminalTacticsAsSorry`, `dbg_trace`, `#exit`) as self-contained rules (no silent reliance on external `soko`).
2. **Formalize & bridge the `zone-canon-v0` <-> `Zone-B` canonicalization seam** (explicitly pinning ASCII vs raw-UTF-8 profile IDs, integer domain bounds, and iterative depth/node DoS bounds so cross-repo SHA-256 receipts never silently diverge on Unicode or `> 2^53-1` integers).
3. **Target unexecuted high-leverage experiments without repeating `N0` work:** `weft-loom` `E11c` (closed-form DAWE vs `E11b` binding Frobenius trade-off), `PR #25` episodic `CBC C2`, `PR #44` `Falcon-H1` gated-MLP `gate·up` symmetry-breaking mechanism + laundering-invariant certificates (`S77`/`S94`), and `PR #46`/`#47` forced-opening + windowed exact-checker repair scaling (`S96`/`S97`) — skipping one-shot `BetaEdit` synthesis already killed by `mcproof`'s Phase 5 Honest Kill Boundary.

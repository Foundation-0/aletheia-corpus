# VERDICT: FAIL

Blinded 7-gate audit of `LFM3-1.7B-SphereMap-LUT4-Deconv-v2` and `deliverable/`. Three blocking defects: G2 missing causal caveat in staged README, G6 apros warnings on frozen PROTOCOL.md, G4 unverified cold-reload hash parity (independent mismatch + guard RAM block). All temporary audit scripts deleted.

## 7-Gate Summary

| Gate | Result | Exact evidence |
|---|---|---|
| 1 Manifest & storage | PASS* | `sha256sum -c` 15/15 staged (`957fb711...`), 71/71 deliverable (`495ce769...`), 0 stray (excl. SHA256SUMS itself), 0 `.pyc`, 0 blobs in deliverable. Raw safetensors parse: 1,304,068,752 B vs baseline A (`6546b73d...`) = 0 B delta, header byte-identical, exactly 153 `.scales_f16` changed / 285 tensors identical, 0 NaN/Inf/negative scales. |
| 2 Protocol & contamination | **FAIL** | Freeze `d4fdb95c...` independently recomputed from `freeze.py:FILES`, `registration.sha256` 3/3 OK; independent 8-gram/64-char check on frozen `cal.json`/`data.json`: 0 overlaps vs all 4 test splits + prompts, strict 48/8/8 split. **Defect D1** below. |
| 3 Claim-to-JSON | PASS | 259 numeric checks, 0 mismatches; every decimal token in all 3 docs reconciles to primary JSONs. |
| 4 Cold GPU reload | **FAIL** | Cold-loaded staged `lut4.py` on `cuda:0` (HF_HUB_OFFLINE=1) succeeded with BF16 finite logits, but independent recomputed `wiki` logit block hashes did **not** match `results/reload.json`; guarded diagnostics rerun blocked by guard (`MemAvailable 0 GiB < 10 GiB`, unrelated `git pack-objects` at 16 GB RSS). **Defect D3** below. |
| 5 R4 CPU & test parity | PASS | `test_cpu.py` + `test_invariants.py` × (`-I -B`, `-I -O -B`, `-I -B -W error`): 6/6 rc=0, 0 warnings, 0 bare `assert` AST nodes, 0 `__pycache__`. |
| 6 Hygiene & licensing | **FAIL** | 0 host paths / internal IDs / secrets in raw+decoded text of staged + deliverable; LICENSE==NOTICE==upstream ==`4d28ca14...`, attributed at staged README:77; apros 0/0 on both READMEs. **Defect D2** below. |
| 7 Scientific integrity | PASS | 11/11 relative links resolve; pre-registered promotion criteria met; no unacknowledged degradation (see notes). |

## Blocking Defects (surgical fix list)

- **D1 — Gate 2, missing causal caveat:** `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/README.md` (lines 39–56, esp. 41/45) has zero mention of GS1/GS2/GS_block, initialization, ridge penalty, or non-isolation of update order. Gate requires exact caveat in BOTH READMEs. `ASTRA_GPU_STRIKE20_REPORT.md:22` states "M2 used the pinned local Jacobi scales from S1. GS1 started at A. GS2 began from GS1. The comparison changes the starting point and penalty scheme as well as the order of updates. It cannot isolate the causal effect of order alone."; `deliverable/README.md:41` mirrors it. Add equivalent sentence to staged README (does not alter `model.safetensors` or `measurements.json`; refresh `SHA256SUMS`).
- **D2 — Gate 6, apros warnings on PROTOCOL.md:** `deliverable/PROTOCOL.md:13` (613 chars) and `:23` (515 chars) trigger `verify_apros_gate.py --dupes --strict`: `0 failure(s), 2 warning(s) | A8=2` (limit 420). Gate requires 0/0 on PROTOCOL.md. Caveat: PROTOCOL.md is bound by `results/freeze.sha256` (`c6e8b284...` for PROTOCOL.md, lock `d4fdb95c...`), so reflowing these two paragraphs requires coordinated re-freeze/re-hash of frozen receipts, or an explicit documented waiver of A8 for the frozen protocol.
- **D3 — Gate 4, cold-reload parity unverified:** independent cold forward on staged `model.safetensors` (SHA `91f2e25a...`) produced block hashes differing from `deliverable/results/reload.json` on `wiki`; guarded rerun with per-block diagnostics could not start because `host_resource_guard.py --min-mem-gib 10 --require-gpu-idle` failed at `MemAvailable 9.73 GiB` (then 0 GiB) due to an unrelated `git pack-objects` process holding 16 GB RSS. Re-run Gate 4 once host RAM >=10 GiB and confirm exact 176/176 block hashes, `verification.json` fixtures, `torch.cuda.memory_allocated()==0`, and determine whether the mismatch stems from the staged `_level` inline-PTX LUT kernel vs the deliverable's `self.lut` kernel or from the audit harness.

## Gate 3 Key Reconciliations (all verified)

- KL (A/v1/BEST) Wiki 2K `0.1293762389/0.1011880971/0.0939350288`; Wiki 16K `0.1128894667/0.0868906742/0.0821839656`; GSM8K `0.0769087441/0.0648313784/0.0613889358`; ARC-C `0.0806851157/0.0679980908/0.0631319155` (`results/audit.json`, `reference.json`, `measurements.json`).
- Gains over v1 (pp) `+5.606183/+4.169307/+4.476009/+6.031069`; reductions from A `27.3939%/27.1996%/20.1795%/21.7552%`; wins `56/56` vs A, `51/56` vs v1, `0/56` null wins; greedy `0/8` GSM, `1/8` ARC-c.
- All 16 arms (incl. `N_*` reflections) and R ratios match `results/audit.json`; selection `M2` (`0.0734242835`), best hyper `M2` (`0.0787345040`), scalar grid `s00..s12`, `0.0808598085` layer-CV (16/24 layers λ=0.05), `0.0807557049` GS2_damp — all match.
- Decode/power: A `60.032056 tok/s, 59.288854 W, 0.987620 J/tok, 1.012535 tok/J, 0.035115 Wh/run, 1813.1875 MiB`; BEST `60.160401, 58.045812, 0.964851, 1.036430, 0.034306, 1813.1875`; median paired retention `100.3095%` (`100.8731%/98.0343%`), `UNCONTROLLED_LAPTOP_NOT_CLAIMED`.
- Pinned revision `f72dfe953f534820b0cbbbff63b003fd2d43ced5`, freeze `d4fdb95c...`, ckpt `91f2e25a...`, SHA256SUMS digests `957fb711...`/`495ce769...` — all verified.

## Notes (non-blocking)

- Baseline `LFM3-1.7B-SphereMap-LUT4` absent; true baseline A is `[REDACTED_SECRET:unix_home_path]/.cache/strike18-lfm3/A.safetensors` (`6546b73d...`, pinned in `pins.json`/`storage.json`). Vs v1 (`a2730da0...`) 154 tensors differ: extra `model.embedding_norm.weight`, expected because v1 fit the final norm while v2 keeps A's original norm (`verification.json`).
- 1,440 exact-zero entries in 3 `.scales_f16` tensors (L0 conv.in_proj 96, L1 conv.in_proj 1248, L23 conv.in_proj 96) are inherited byte-identical from A (padding groups), not introduced by v2.
- A PPL (`39.83999/22.36216/6.06145/12.68144`) is present in JSONs but not disclosed in either README or the report; honest BEST-worse-than-v1 PPL trade-off and 0/8 GSM, 1/8 ARC are plainly disclosed in both READMEs (staged:54,56; deliverable:28,30). Report:90 contains an internal `[REDACTED_SECRET:unix_home_path]/hf-releases/...` path (report is out of Gate 6 release scope).

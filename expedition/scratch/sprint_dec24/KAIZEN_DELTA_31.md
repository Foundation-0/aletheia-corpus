# KAIZEN_DELTA_31 — Post-Compaction Epistemic Delta Audit

- **Window:** `2026-12-26T08:06:56Z` -> `2026-12-26T08:44:51Z` (`board_head_seq=8431`, `new_files_truncated=true`: `400/549` listed).
- **Counts:** `549` delta files (`cartography/PI_INBOX.jsonl` + `scratch/sprint_dec24`), `0` new commits, `4` new inbox (`LPI-368..371`), `1` PR upd (`weft#562`), `371` open PRs. Read-only, zero GPU/Lean/repo edits, zero pushes/PR actions.
- **Uncovered (`truncated`):** Live disk `>=08:06:56Z` has `16,013` (`eim1_visual_timing`, `15,991` in `.venv`/`.uv`), `2,521` (`portal_coherence_llm`), `107` (`portal_marsmv4`), `9` (`qwen4_arch_genesis`), `6` (`door2_zeta_record`), `5` (`ml7_door1b_dory`), `3` (`dory2_crystalspec_v2`), `1` (`KAIZEN_DELTA_30.md`). Not audited: `depth1/`/`depth2/` mirrors, PNG renders, `.venv`/`.uv` packages.

## Ranked Findings

### 1. [P1 · Unlogged Math Correction / LPI-370] Qwen4 `1/Z` Cliff Claim Refuted + `4/35` Starvation Risk
- **Evidence:** `qwen4_arch_genesis/ASTRA_ROUND1_REDTEAM_AND_SYNTHESIS.md:17` proves exact top-8-of-256 softmax has `Z >= 8/256 = 1/32` and fixed-support Jacobian norm `<= 1/2`; damping by `Z+(1-Z)/4` shrinks uniform-init weight sum to `4/35`. Yet `qwen4_arch_genesis/FINDINGS.md:9` and board `#8430` still state "`L721 lam=0 1/Z cliff`" and prescribe `lam=1/4`.
- **Action:** Correct `FINDINGS.md` / Round 2 spec (`FINAL_V1_ARCHITECTURE_SPEC.md`) to drop the `1/Z` cliff claim and check `4/35` damping against `LPI-365` `c*(Z)` / `Door 1` `M2`.

### 2. [P1 · Disk Bloat & Stale Manifest / LPI-371] `1.13 GiB` Duplicate `.venv`/`.uv` + `17 vs 14` Manifest Drift
- **Evidence:** `eim1_visual_timing/round1_astra63/{.uv,.venv}` (`790M`, `8,519f`) and `round1_opus56/.venv` (`343M`, `7,472f`) account for `15,991/16,013` files in the dir instead of reusing a shared CPU venv. `artifacts/MANIFEST.json` lists `17` images (and omits `bronze_dial_full.json`), whereas `artifacts/images/` has `14` (post-stage removal of `02/07/16`).
- **Action:** Point Round 2 briefs at a single shared CPU venv, purge both `.venv`/`.uv` after Round 1 completes, and regenerate `MANIFEST.json` from the live `14` images + `bronze_dial_full.json`.

### 3. [P1 · Pre-GPU Check & Delta-30 Correction / Door 2 & Dory v2]
- **Correction to `KAIZEN_DELTA_30` #4:** `door2_zeta_record/package.sh:26` is **valid** — parent `projects/zeta-simple-or-double/assemble.py:13` at base `27d0fd52aa5b` handles `--common` (local `door2_zeta_record/assemble.py` is separate). `fresh.log` passed `RC=0` (`08:43:02Z`); `leanexport Bundle` (`PID 54967`) is live.
- **Dory v2 fixes verified, waiter status `UNVERIFIED`:** `build_and_ablate_dory_v2.py:163-166` switched to rel BF16 error (`<2e-2`) and `card.py:143` added `medium_effort=True`. However `dory2_crystalspec_v2/build.log` is `0 B` (`08:04:44Z`) and no `run_v2.sh`/`build_and_ablate` PID appeared in `ps`.
- **Action:** Confirm whether Dory v2 waiter needs re-arming once Door 2 `export`+`check` exits; let `package.sh` run normally against base `27d0fd52aa5b`.

### 4. [P2 · Pre-PR Hygiene / LPI-368 & LPI-369] Stale `prose/02.md` & Partial-Clone Cache Rule
- **Evidence:** `project-89/coherence-llm#1` (`01`) and `#2` (`03`) are live (`apros 0/0`, disclosure footer ok, `SHA256SUMS` ok, `repo/` clean, logged `UPSTREAM_PR_QUEUE.md:802-804`). Patch `02` (`HOLD`) was revised to `q_pre[:, :, :1, :]` + `pos_new[0]` (`revision/02.md` `apros 0/0`, `hygiene.log` ok), leaving old single-query `prose/02.md` behind. Note `q_1..q_{k-1}` cannot trigger new unfolds inside a chunk (causal, not token-wise identical).
- **`portal_marsmv4`:** `SHA256SUMS` `10/10` ok; `MITNC-1.0` / no `CONTRIBUTING.md`, rightly local. Initial object-size query lazy-fetched excluded blobs into Git cache (`FINDINGS.md:2`, later purged).
- **Action:** Remove/archive stale `prose/02.md`; when posting PR #3 state the `q_0`-shared-unfold caveat explicitly. Standardize portal scripts on `git ls-tree -r --long` to prevent lazy blob fetches.

### 5. [P2 · Missed Convergences (Exact Bare Operators)]
1. **Isometry != contraction:** `portal_marsmv4/FINDINGS.md:6` Cayley antipode gain `1.375574979 > 1` vs `ASTRA_ROUND1_FINDINGS.md:6` Householder `||J||=1` gated by `.75*sigma(g)` (`jac_norm=0.3989`, `delta24=5.52e-10`) vs `portal_coherence_llm/FINDINGS.md:11` (measure `lambda_L<0` on live loop). *Check:* reject any orthogonal/unit-norm layer claiming equilibrium without spectral bound `<1`.
2. **Moment/SPD non-uniqueness:** `portal_coherence_llm/FINDINGS.md:9` `(m,sum k,sum k^2)=(4,0,4)` yields distinct `Z=1025/16` vs `16705/128`; `portal_marsmv4/FINDINGS.md:7` `sym(CZ)` indefinite (`diag(QC-I)=(-0.186091858,+0.223243764)`). *Check:* assert SPD / explicit inverse residual on every symmetrized preconditioner (`WS-AMM`/`MP-2S`).
3. **Prefix leak & proxy split:** `coherence-llm` Patch `02` (`pos_new[-1]` leak `10.1824045`) x `ASTRA_ROUND1_FINDINGS.md:3` (QH forced final chunk boundary) -> add `first_output(suf_A)==first_output(suf_B)` (`atol=0`) to Stage-1 harness. Proxy-vs-target gap: `Door 1B` `D1B_CROSS_DAMP` (`-0.000183` KL, `+0.004173` NLL, `KG-D1B-3 FAIL`) x `marsmv4` `Q15(Q8(W))` double-quant (`0.120656->0.120644`).

### 6. [P2 · H4, SOP/K-06 & Unpushed/Tracker Gaps]
- **H4:** Clean. `LPI-371` `claude-opus-5-6` (`PID 52211`) runs pure-math visual timing (`_raw_primary.html` unlinked, blinded to `artifacts/`); `Door 1B/2`, `Dory v2`, `LPI-368/369/370` are non-Claude.
- **Unlogged / unsealed:** `weft#562` (`OPEN/MERGEABLE/REVIEW_REQUIRED`, upd `08:29:57Z`) missing from `UPSTREAM_PR_QUEUE.md` (`weft#560` still `OPEN/APPROVED`). `PI_INBOX.jsonl` still marks completed `LPI-368/369` (and prior `LPI-364/365`) `OPEN`. `ml7_door1b_dory` now sealed locally (`SHA256SUMS` `4/4` ok, `PARTIAL`), yet `publish/aletheia-corpus` remains at `0476dac65` (`0` commits in delta; backlog unchanged: `vel-eng 18d/+2`, `math0 9 gone`, `quant+3`, `wc+1`, `nrdxp+21`).
- **Action:** Add `weft#562` row, mark `LPI-368/369` status in `PI_INBOX.jsonl`, and sync `aletheia-corpus` once Door 2 + Dory v2 close.

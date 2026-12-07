# Executive Receipt: `cave39-peer-triage` (`Foundation-0/cave-expedition` Issue #39 & PR #40)

- **Date (UTC):** `2026-12-06` | **Spend:** `$0.00` (`OMP_NUM_THREADS=1`, `<150 MiB` RAM, `0` `lake build`/PyTorch, `0` Claude calls, `0` public GitHub posts/merges)
- **Repo Slug:** `Foundation-0/cave-expedition` (`isPrivate: false`, `Apache-2.0`, `main @ 4ae533e54144`)
- **Targets:** Issue `#39` (open) & PR `#40` (`claude/aletheia-corpus-recovery-ho8z20 @ 12f5a30ea797`, `65` files, `+24,034 / -0`, `20/20` CI `success`)
- **PR `#40` Verdict:** **`REQUEST_CHANGES`** (narrow, surgical — merge immediately after P0 credential rotation + 4 bounded factual/privacy corrections)

## Artifacts & Exact SHA-256 Digests
- **Full Triage Report:** `$HOME/Projects/expedition/verification/reports/CAVE39_PR40_PEER_TRIAGE_DEC06.md` (`sha256:5f8c45cd5db78a68d5f79d731bac8a444344b9c242ebe1c4953dff91794b52df`, `35,531 B`)
- **Staged `apros` Peer Review Draft:** `$HOME/Projects/expedition/scratch/cave39_pr40/DRAFT_APROS_REVIEW.md` (`sha256:a6701e27f8be755a9bfa39f9e65ca5c808f1118bdaabc31608756227264c5e07`, `10,137 B`)
- **Raw Snapshots + Interposition:** `$HOME/Projects/expedition/scratch/cave39_pr40/` (`issue_39_full.md`, `pr_40_full.md`, `pr_40.diff`, `pr_40_check_runs.json`, `portal_interpose.json`)

## Verification Highlights (`Laws 1–5`)
- **PR `#40` Self-Checks & Hygiene:** `checks/recheck.py` `28/28 PASS` across `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare asserts); `aletheia audit-check --safety-scan` `PASS` (`65/65` files, `0` leaks/CRLF/safety findings); upgraded `2I` check (C9) to exact 0-float $\mathbb{Z}[\sqrt{5}]/4$ (`|2I|=120`, `{1:1080, 2:120, 3:720, 4:1920, 5:1440, 6:4320, 10:4800}`); exact Freudenthal–de Vries $E_8$ tie-bias verified (`||rho||^2=620`, `||mu_inf||^2=31/45`, margin `29/30`, min shifted `d^2=34/45`).
- **Confirmed High-Value Recoveries:**
  1. **`10/10` Class-E unshipped tracks on disk (`0` PRs in `Foundation-0`/`Moissanite-Labs`):** `S220`–`S222` (`0-bpw` RoPE `k_bias` 2-bit KV cache PPL `21,926 -> 14.24`), `S129` (1,000-step rewrite collapse), `S20d` (11-AI claim-to-witness blind spot), `S142` (Andean khipu), `S131` (Cayley steering), `S256`/`S258`/`S259` (resistance/silicon/star-mesh).
  2. **`11` Mechanism Convergences (`05_CONVERGENCES.md` + bare-form transfer test):** led by C1+C8 (unified exact-$\mathbb{Q}$ Sylvester/Schur + Delsarte/Farkas LP certifier for `gfq-codes` 20 records & `point-charges` `n=8`), C2 (Thomson resistor Schur + `S259` fix), C3+C5+C10 (pre-GPU rotation/scale predictor + zero-bit E8 shells), C6+C7 (`S129` compaction monitor + `S20d` self-audit).
  3. **Staged upstream bug reports (`UPSTREAM_PR_QUEUE.md` `154` rows / `62` permissive backlog) & `SOP-19` interposition (`5/7` pillars hit, `U-1..U-5` queued).**
- **Live Verification Catches on PR `#40` (Before Merge):**
  1. `FALSIFIED` as published Lean bugs (`4` board-dispatch/distinct-construction misattributions): `HoloSphereConvergenceTheorems.lean:616-635` (#45 proves BOTH $\overline{U_t}x_t$ & $U_t x_t$); `LoopCDStrang/QuatStrang.lean:323-370` (uses distinct `(U_1^{-1}U_R)^w U_R`); `track-s161` `782,324` ($T(M\oplus M)$) vs `782,242` ($P(M_1,M_2)$) are two distinct constructions; `spectral-inertia/THEOREMS.md` (`1dc18e49`, Lemma 0 + Thm A1) & `continuum/SchurSteklov/PolyIdentity.lean:1124` (230 thms, $\sum M g_j = N^2/4$) ARE published on `main`.
  2. `PARTIAL` open-PR / merged status updates: `S105` is open PR `Foundation-0/aletheia#96`; 3-charge theory is open PR `Foundation-0/point-charges#26`; `point-charges#25/#27` merged `n=8` (`51>49`, crediting Kintali, `N1` — though root `certificates/` lacks `n8` & independent external checker remains needed); McNemar `2,377x` was fixed 6m later in `AUDIT-034R`; `HoloSphereSpinorBarrington.lean` Thm `#47` proves $\sigma_0=-\tau_0$ sign flip (not all pairs).
  3. Privacy hygiene: `04_METHOD:101` claims zero private repo names yet names `aletheia-corpus`; PI must review `02_PI` §5 (67-idea table) & squash `Claude-Session` commit trailer if desired.

## Top Internal System Gaps Diagnosed (`GAP-01..GAP-09`, Exact Live Citations)
1. **`GAP-01` (`P0`, Security):** Clear-text credential in private `aletheia-corpus` raw record (`recovery-evidence/README.md`) -> **PI immediate rotation + `@corpus-compiler` scrubber patch.**
2. **`GAP-02` (`P0`, Compaction Amnesia `51%` IDs vs `3.4%` Formulae):** `reanchor_receipt.py` (`580L`) prints only hashes/counts -> **mandatory `<=30L` `FINDINGS.md` + 4-line semantic anchor + `K-07` `S129` drift check (`kaizen-weaver-v7`).**
3. **`GAP-03` (`P0`, Dropped PI Ideas):** `cartography/PI_INBOX.jsonl` is **`0 bytes` since `2026-11-25`** -> **activate append-only `PI_INBOX.jsonl` + `K-08` unanswered-idea surfacing + resume `TASK_PIFATE.md` (`kaizen-weaver-v7` + `@coordinator`).**
4. **`GAP-04` (`P0`, Shipping & Open-PR Stranding):** **`92` open unmerged PRs across 7 `Foundation-0` repos** + `10` Class-E unshipped tracks + `VALUE_RECOVERY_PROBE*` frozen Nov 25 -> **port `content_survival.py` SHA-256 `main` check (`K-09`) + Merge-Drain Queue + ship Class-E tracks.**
5. **`GAP-05..GAP-09` (`P1`/`P2`):** `kaizen_session_scanner.py` (`9,034L/431 KB`) has `0` epistemic detectors -> add lean `<=250L` `epistemic_health_check.py` (`K-07..K-10`, keeping `AGENTS.md < 24,000 B`); refresh `5d`-stale `epistemic_rag.sqlite`/`EPISTEMIC_WEB_INDEX.json` + bare-form convergence gate; cap `1.54 MB` `frontier_portals.md` / `734 KB` `EXPERIMENTATION_QUEUE.md`; ship `S20d` prose-vs-file self-audit + independent C1/C8 checker; fix `18` public `license: null`/`NOASSERTION` repos.

## Ledgers Updated (`SOP-7`/`SOP-12`)
- `cartography/frontier_portals.md` (`Portal 535`)
- `cartography/EXPERIMENTATION_QUEUE.md` (`EXP-CAVE39-*` 5-item block)
- `cartography/UNLOCK_FRONTIER.md` (`§44` `U-1..U-5` unlock map)
- `verification/AUDIT_LOG.md` (`AUDIT-CAVE39-PR40-DEC06`)

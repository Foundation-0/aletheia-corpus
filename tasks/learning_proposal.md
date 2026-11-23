# Learning Proposal: Post-Compaction SOP Re-Anchor, Active Documentation & Corpus Sync

> **Trigger:** `/learn post compaction relearn of SOPs`
> **Target Scope:** Machine-global (`~/.gemini/config/plugins/aletheia-research/`), updating existing active Rule + Skill (prefer update over creating fragmented rules), plus an optional automatic `PreInvocation` hook.
> **Status:** Proposal only — **zero configuration files have been modified yet**.

---

## 1. What We Learned (Root Cause & Observed Failure)

- **Observed Failure After `/compact` (`2026-11-23T01:53`):**
  1. Context compaction compressed the prior conversation into `<CONTEXT_SUMMARY>`. On the first post-compaction turn, the agent resumed operational execution without looping back to re-read `aletheia-research/SKILL.md` / `QUICK_REFERENCE.md` or running `aletheia diagnose`.
  2. Live inspection revealed **`CS-01` Static-Map drift** (`cartography/frontier_portals.md` was stale at Portal 11 from Nov 20 despite Waves `S20`–`S23` launching) and **`Foundation-0/aletheia-corpus` lag** (PR `#1` still at cutoff seq `#1126` / `S1–S19d`, missing Waves `S20`–`S22` and updated `AUDIT_LOG.md`).
  3. Without continuously written disk-backed ledgers/portals, compaction or process crashes risk losing methodology discipline, active obstructions, and operational guardrails (such as low-RAM concurrency caps and privacy boundaries).
- **Pivotal User Correction:**
  > *"every time you compact you must loop back to the aletheia method to make sure you are actively implementing it. memory compaction risks losing this. you also must actively document your work for the same reason. also the aletheia-corpus should be updated periodically."*
- **Root Cause:** Summaries preserve *task state* ("what PRs are open") much better than *methodological posture* (active Portal-Keeper re-entry, `CS-01..CS-14` anti-pattern guards, continuous documentation, periodic archival). Fixing this requires an **always-on Rule** (injected verbatim on every post-compaction turn), an actionable **Skill runbook** (step-by-step re-anchor procedure), and optionally a lightweight **lifecycle Hook** to trigger automatically whenever compaction happens.

---

## 2. Classification & Budget Check (Per `agy-customizations`)

| Target File | Type | Create / Update | Size / Budget Impact | Rationale |
|---|---|---|---|---|
| `~/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` | **Rule** (`always_on` via enabled plugin) | **Update Existing** | `3,308 B` $\to$ `~4,650 B` (well under `24,000 B` per-file cap and `20,000`-token rules budget) | Universal invariant that MUST survive `/compact` verbatim in `<user_rules>` on every turn. |
| `~/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md` | **Skill** (progressive disclosure) | **Update Existing** | `74` L $\to$ `~108` L (concise; loaded on demand when re-anchoring) | Step-by-step post-compaction SOP reload, living-doc update checklist, and periodic `aletheia-corpus` sync & verification procedure. |
| *(Optional)* `~/.gemini/config/plugins/aletheia-research/hooks.json` + `./scripts/post_compaction_reanchor.py` | **Lifecycle Hook** (`PreInvocation`) | **Create New (Opt-In)** | `0` rule/skill token cost on normal turns; injects a single 1-line `systemMessage` ONLY on the first turn after a new compaction checkpoint appears in `transcriptPath` | Mechanically prevents forgetting the post-compaction reload even across deeply compressed sessions. |

---

## 3. Exact Proposed Diffs

### Change 1 (Core — Update Rule): `~/.gemini/config/plugins/aletheia-research/rules/AGENTS.md`

Append the following compact section at the end of `AGENTS.md` (retaining Laws 1–5 verbatim):

```markdown

## Compaction Resilience, Active Documentation & Corpus Sync (Mandatory SOPs)

6. **Mandatory Post-Compaction & Post-Restart SOP Re-Anchor:**
   Whenever a conversation resumes from `<CONTEXT_SUMMARY>` (after `/compact`) or a crash/restart, **immediately on the first turn** loop back to **The Aletheia Method** before launching new tracks, writing reports, or opening PRs: re-read the `aletheia-research` skill (`SKILL.md` + `QUICK_REFERENCE.md`) and any workspace runbook/living ledger (`docs/ALETHEIA_POST_COMPACTION_RUNBOOK.md`, `EXPEDITION_LIVING_LEDGER.md`), check `cartography/frontier_portals.md` and `verification/AUDIT_LOG.md` for `CS-01..CS-14` drift (run `aletheia diagnose` when in an expedition), and verify all active operational guardrails (resource/RAM concurrency caps, live GitHub `isPrivate`/`state`/`headRefOid` checks, private-repo isolation) before continuing.
7. **Continuous Disk-Backed Documentation (Anti-Amnesia):**
   Never leave active portals, obstructions, prior-art rulings, PR shipments, or verification verdicts solely in transient chat memory. Actively update `cartography/frontier_portals.md`, `verification/AUDIT_LOG.md`, and the workspace living ledger at every closed track, newly discovered obstruction, or shipped milestone so compaction or crashes lose zero ground truth.
8. **Periodic `aletheia-corpus` Archival Sync:**
   During ongoing research expeditions, periodically refresh `Foundation-0/aletheia-corpus` (at every completed wave or ~100 new board messages / ~3 newly verified tracks) via the secret-scrubbed compiler (`--verify-only` across `-I -B`, `-I -O -B`, `-I -B -W error` + `sha256sum -c SHA256SUMS` + `SECRET_SCRUB_RECEIPT.json`), strictly honoring privacy boundaries (never leaking unrelated private repos/orgs) and keeping zero conflicts with collaborator outside-check branches.
```

---

### Change 2 (Core — Update Skill): `~/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md`

Insert a concise **Section 4** (after Section 3 `Executable CLI Workflow`):

```markdown

---

## 4. Post-Compaction SOP Re-Anchor, Living Docs & Periodic Corpus Sync

Execute this exact checklist **on the first turn after every `/compact` or session restart**:

1. **Reload Methodology Ground Truth:** Re-read this `SKILL.md` and [QUICK_REFERENCE.md](references/QUICK_REFERENCE.md) (5 Laws, `R1–R7`, `CS-01..CS-14`, `OWN_TERMS_FIRST`, Law 2b). Never assume the compaction summary preserved every methodological constraint.
2. **Audit for Compaction Drift (`CS-01` & `CS-13`/`CS-14`):**
   - Run `python3 -m aletheia diagnose <expedition-dir> --portals-path <expedition-dir>/cartography/frontier_portals.md`.
   - Check timestamps/heads of `cartography/frontier_portals.md`, `verification/AUDIT_LOG.md`, and any living ledger (e.g., `EXPEDITION_LIVING_LEDGER.md`); update stale entries immediately before starting new work.
3. **Actively Document on Disk at Every Milestone:**
   - Whenever a track freezes, an obstruction or prior-art correction emerges (`CS-13`), or a PR/review ships, append/update `cartography/frontier_portals.md`, `verification/AUDIT_LOG.md`, and the living ledger, and run `aletheia audit-check <doc> --strict-ancestors --safety-scan` (`0` path leaks, `0` `CYA-GAP` findings).
4. **Periodic `aletheia-corpus` Sync (Every Closed Wave or ~100 Board Messages / ~3 Verified Tracks):**
   - Check live `Foundation-0/aletheia-corpus` PRs and cutoff seq vs. current board/tracks.
   - Compile a secret-scrubbed incremental update excluding unrelated private repos/orgs and avoiding collaborator outside-check paths (`git merge-tree --write-tree RC=0`).
   - Verify with `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` (`0` live secrets, `< 95 MiB` per file), and 3-mode `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `tools/compile_aletheia_corpus.py --verify-only`.
5. **Re-Confirm Active Operational SOPs:**
   - Re-check host memory/concurrency limits (e.g., `free -h`, max active workers / external subprocess caps, temp snapshot cleanup) and always verify live `isPrivate`, `state`, `isDraft`, and `headRefOid` before any GitHub write.
```

---

### Change 3 (Optional Opt-In — Automatic Compaction Hook): `~/.gemini/config/plugins/aletheia-research/hooks.json`

*(Only created if you also want an automatic mechanical trigger in addition to the Rule + Skill update.)*

- **`hooks.json`:** Registers a fast (<50 ms) `PreInvocation` Python command hook `./scripts/post_compaction_reanchor.py` (`timeout: 5`).
- **`scripts/post_compaction_reanchor.py`:** Reads `conversationId` and `transcriptPath` from stdin JSON, scans only for compaction/checkpoint events in `transcriptPath`, compares the latest compaction count/offset against a tiny state file in `$PLUGIN_DATA`, and:
  - **On normal turns:** outputs `{}` immediately (zero injected tokens, zero noise).
  - **On the first turn after a new compaction:** outputs a single `injectSteps` `systemMessage` instructing the agent to execute Section 4 of `aletheia-research/SKILL.md` (re-read SOPs, check `frontier_portals.md` / living ledger, and check `aletheia-corpus` sync lag) and updates `$PLUGIN_DATA` so it fires **at most once per compaction**.

---

## 4. Decisions Needed Before Applying

1. **Scope Choice:**
   - **(Recommended)** Apply **Changes 1 + 2** (update `AGENTS.md` Rule + `SKILL.md` Skill inside `~/.gemini/config/plugins/aletheia-research/`), **OR**
   - Apply **Changes 1 + 2 + 3** (Rule + Skill **plus** the automatic `PreInvocation` compaction-detection hook in `hooks.json`).
2. **Corpus Sync Cadence:** Is *"every closed wave or ~100 board messages / ~3 verified tracks"* the cadence you want for `Foundation-0/aletheia-corpus`, or would you prefer a tighter/looser threshold?
3. **Any Additional SOPs to Anchor:** Would you like the `<= 3` active-worker / `<= 1` external-model low-RAM guardrail (`5.7 GiB` host) also hardcoded in `AGENTS.md`, or kept machine-local in `ALETHEIA_POST_COMPACTION_RUNBOOK.md` so the plugin stays portable to larger compute nodes?

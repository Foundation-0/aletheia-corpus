# `EXP-PC-WSC-V1` Preregistration, Turn-0 Interposition & Repo Registration Receipt

- **Date (UTC):** `2026-12-06T04:30:00Z`
- **Status:** **`PREREG_LOCKED_AND_REGISTERED`** (`[PRE-AUDIT / TEAM-OPEN]`, pre-execution — `0` Tier-2 results claimed)
- **Worker:** `pcwsc-prereg-reg` (`#6989`, `#6993`, `H4` 0-Claude, `$0.00` spend)

---

## 1. Org Audit & Dedicated Private Repository (`SOP-11b`, `SOP-14`, `SOP-15`, `SOP-24`)

- **Org Audit Result:** Enumerated existing repos across `Foundation-0` (`62`) and `Moissanite-Labs` (`53`) — `0` exact dedicated fits for Proof-Carrying Weight-Space Compilation (`siliquant` = quantization-only, `silitrain` = training-only, `silistack` = stack manifest, `holoemit` = zero-spill PTX/C11 compiler, `weft`/`heedle` = adaptive runtime).
- **Created Private Repo:** `https://github.com/Moissanite-Labs/pc-wsc` (`isPrivate: true`, `Apache-2.0`, local clone `$HOME/Projects/pc-wsc`)
  - **Commit `main`:** `1878d40aaf6b2524bcdbc255df6d19a3c4e35c6f` (`5` files: `.gitignore`, `LICENSE`, `README.md`, `docs/experiments/pc-wsc-v1/RESEARCH_PROTOCOL.md`, `docs/experiments/pc-wsc-v1/prereg_pcwsc_v1.json`)
  - **Code Scanning Default Setup Check:** `gh api repos/Moissanite-Labs/pc-wsc/code-scanning/default-setup` -> `403` (`Advanced Security` not enabled; no conflicting workflow added).
  - **`apros` & Hygiene Verification:** `aletheia audit-check "$HOME/Projects/pc-wsc" --safety-scan --include-host-hygiene` -> **`PASS`** (`5/5` files, `0` leaks, `0` secrets, `0` `/home/` paths, `0` internal IDs, `0` safety findings).
  - **Breakthrough Tracker Issue #1:** `https://github.com/Moissanite-Labs/pc-wsc/issues/1` (`[Breakthrough Tracker] Proof-Carrying Weight-Space Compilation (pc-wsc-v1) [PRE-AUDIT / TEAM-OPEN]`).

---

## 2. Cryptographic SHA-256 Locks & Turn-0 Interposition (`SOP-12`, `SOP-16`, `SOP-19`)

| Artifact | Path | SHA-256 |
|---|---|---|
| Internal Preregistration (MD) | `$HOME/Projects/expedition/studies/pc-wsc-v1/PREREG_PCWSC_V1.md` | `fcb3d341ddaf8770b77b8bd0cc3eea56a2852af70b9038d8791d557c2a0ce983` |
| Internal Canonical JSON | `$HOME/Projects/expedition/studies/pc-wsc-v1/prereg_pcwsc_v1.json` | `62445098269fa7625fc5493bf1abca6a0ee46817352afc027af4783d080c9d19` |
| Turn-0 Interposition JSON | `$HOME/Projects/expedition/studies/pc-wsc-v1/interposition_turn0.json` | `f2ed154de282a8a7f8a576c4f81a2a1065dabf57e60ff2a87cf264fdc0d95030` |
| Issue #1 Body (External-Clean) | `$HOME/Projects/expedition/studies/pc-wsc-v1/ISSUE_PCWSC_V1.md` | `verified_clean_0_internal_ids` |
| Repo Canonical JSON | `$HOME/Projects/pc-wsc/docs/experiments/pc-wsc-v1/prereg_pcwsc_v1.json` | `1a9650278a508cd1bf796e25a3eec109be966735f2eeabf3be43fc1045d94312` |

- **Turn-0 Interposition (`portal_ingest_interpose.py --json`):** `3/7` pillars hit (`optimization_quantization`, `architecture_silicon`, `pure_math_formal`), `8` archive hits (`S20b/S30/S77/S97/S117/S156b/S164/S175d/S213`, `weft`), `NO_FORCED_BRIDGE` vs `S102` Krein inertia.
- **`Foundation-0/bayt-al-hikma` Heritage (`SOP-16`, `OWN_TERMS_FIRST`, `N0`):** Al-Tusi curl cancellation vs $S^2$ hippopede deviation (`288/3125`), Al-Kashi chord rationalization (`W_max <= 64`), Al-Karaji/al-Samaw'al Schur-complement ring conditioning, Ibn Rushd DOF overfit guard & al-Jazari `0 < mu < 2` proportional feedback stability, and Ibn al-Nafis zero-leakage septal rerouting.

---

## 3. Ledger Sync & Diagnostic Health

- **Appended Ledgers:**
  1. `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (`EXP-PC-WSC-V1`)
  2. `$HOME/Projects/expedition/cartography/frontier_portals.md` (`Portal 520`)
  3. `$HOME/Projects/expedition/cartography/UNLOCK_FRONTIER.md` (`§36`)
  4. `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (`PREREG-EXP-PC-WSC-V1`)
- **`aletheia diagnose`:** **`HEALTHY 100.0`** (`alert_count = 0`, `warning_count = 0` including `--check-sop12 --check-law2b`).
- **`aletheia audit-check --safety-scan --include-host-hygiene`:** **`PASS`** across `Moissanite-Labs/pc-wsc`, all owned `studies/pc-wsc-v1/` prereg files, appended ledger tail slice, and this receipt.

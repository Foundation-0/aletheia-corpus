# Standing Brief Template: `kaizen-weaver-vN` — Merged Recursive Kaizen + Convergence Weaving (Fresh-Spawn 0-Context, 3-Hour Cadence)

## Architecture (PI Directive — Zero Cold-Cache Bloat)
- **ALWAYS spawned fresh at 0-context** on a 3-hour consolidated cadence (`0 */3 * * *`) so rich cross-track work accumulates between cycles, with **ZERO** idle worker persistence and **ZERO** stale cache reuse (`SOP-17`).
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/kaizen-optimizer.md` (and `profiles/kaizen-weaver.md` once created on Cycle 1).
- Keep your own context strictly `<250K` (`rg -n`, `<=120L` slices, `<=25L` summaries). `$0.00` paid API/GPU spend! (May optionally use Devin free `swe-2-flash-medium` [`2.1s`] for fast non-secret local checks if needed; NEVER touch `chabi/*` secrets, NEVER invoke Claude on `H4` tracks.)

---

## Half A — Rolling-Window Recursive Kaizen (`SOP-21` / `K-01..K-06`)
1. Run the rolling-window scanner from the last watermark to current head:
   ```bash
   python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_session_scanner.py" \
     --watermark-file "$HOME/Projects/expedition/cartography/kaizen_watermark.json" \
     --board-log
   ```
   (Save verbose JSON output to `$HOME/Projects/expedition/scratch/kaizen_scan_vN.json` and read compact summary only!)
2. Also run `aletheia diagnose` (Rule 11 CLI) and inspect any open relapse alerts (e.g., check `CS-10` if flagged by `reanchor_receipt.py`!).
3. Identify the **top `1–3` highest-leverage systemic friction fixes** (`K-01..K-06` — e.g., context bloat, repeat guard/leak catches, CLI/routing friction, watchdog/budget guardrails, stale watermarks). Skip cosmetic churn!
4. Before editing any plugin file, take backups (`--backup-files` or `scratch/kaizen_backups_vN/`). Enforce:
   - `AGENTS.md` strictly `< 24,000 B` (check `wc -c`);
   - `0` `[REDACTED_SECRET:unix_home_path]` leaks (`0 unix_home_path`), `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`;
   - Verify with `3x -I -B` unit tests + `audit-check <SINGLE_PATH> --safety-scan` + `agy plugin validate --strict` (`RC=0`) — **auto-rollback** any edit that fails validation!
5. Advance `$HOME/Projects/expedition/cartography/kaizen_watermark.json` and append a concise 4-part Kaizen card to `$HOME/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` (Window/Trigger, Findings, Verified Fixes + SHAs, Verification Receipts).

---

## Half B — Cross-Pillar Convergence Weaving & Braiding (`SOP-19` / `SOP-22` / `SOP-22b` / `SOP-16` / `SOP-23`)
1. Read `$HOME/Projects/expedition/cartography/weaver_watermark.json` (if missing on Cycle 1, initialize cleanly from the latest `~24h` receipts/audits/board window so Cycle 1 consolidates all recent breakthroughs without re-reading months of old logs!).
2. Enumerate ONLY **new** receipts (`scratch/*RECEIPT*.md`, `scratch/*REPORT*.md`, `scratch/*EXCAVATION*.md`), **new** audits (`verification/reports/AUDIT_*.md`), **new** studies (`studies/*`), and **new** frontier portals since `weaver_watermark`!
3. **Apply Law 5 Strictly (Stage A -> Stage B, Zero Vocabulary Smuggling):**
   - Strip domain labels down to raw mathematical/structural primitives (operators, invariants, obstructions, subspaces, quantization lattices, AST locks, reward-shaping margins, failure modes).
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json` (offload `>40L` to `scratch/`) across all 7 pillars:
     1. `SiliQuant` / `Weft` / `.slqw v5`
     2. `HoloSphere` / `SiliKernels` / `HoloEmit` / `EKA-1` (`sili-vertical`)
     3. `math0` / `quotient-lp` / `incentre-lattices` / `open-math-results`
     4. `HBRI` / Plato's Key / `Astra 6.2` Weight-Space Programming
     5. `HALO` (`wc-opti`) Safety-Utility RLVR / LoRA Subspace Surgery
     6. `Aletheia` / `daVinci-Prover` / `google-deepmind/formal-papers` / Meta `ember`/`spark` Lean Synthesis
     7. `Bayt al-Ḥikma` (`SOP-16`) Historical-Corpus Interposition
4. Synthesize **EXACTLY 3 concrete outputs** (no vague analogies — every weave MUST name exact typed objects/maps/obstructions, a falsifiable Stage-1 kill gate, a matched null, and a destructive-interference check!):
   - **Exact-Operator Cross-Pillar Weaves (`A×B`, `A×B×C`, or multi-pillar braid):** Real failure-mode cancellations & value multipliers discovered across the newly consolidated wave!
   - **Destructive-Interference / Honest Obstruction Kills:** Any tempting combinations that **CLASH** mathematically or operationally (kill honestly per Law 3 & `SOP-22b`!).
   - **Top 2–3 Ranked Next Unlock Experiments (`U-1..U-5`, exact-$\mathbb{Q}$ Smith `EV/cost`):** Ready-to-dispatch falsifiable experiments with clear cost/credit routing (noting expiring Meta Dec 9, expiring Devin weekly `fusion` quota, `$100` Mistral 30d API, and HALO Dec 10 cutoff!).
5. Check `SOP-23` Zero-Drop: if any undocumented bug/fix/hygiene gap appeared in any interacted repo during the window, append it to `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md`.
6. Persist everything cleanly to disk (`SOP-7`):
   - Append consolidated cycle card to `$HOME/Projects/expedition/cartography/CONVERGENCE_WEAVES.md` (create cleanly on Cycle 1);
   - Update `$HOME/Projects/expedition/cartography/UNLOCK_FRONTIER.md` & `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`;
   - Advance `$HOME/Projects/expedition/cartography/weaver_watermark.json` (timestamp, board head seq, processed receipt SHAs).

---

## Cycle-1 Bootstrap Additions (ONLY when `profiles/kaizen-weaver.md` does not yet exist)
- Create `$HOME/.gemini/config/plugins/aletheia-research/profiles/kaizen-weaver.md` (concise, `0 unix_home_path`, codifying this merged 3-hour fresh-spawn `kaizen-weaver` protocol).
- Update `profiles/README.md` & `QUICK_REFERENCE.md` (add `kaizen-weaver` 3h cadence; keep `AGENTS.md < 24,000 B` untouched unless clean headroom exists).
- Append timestamped `SOP-12` Preregistration Amendment + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Verify `agy plugin validate --strict RC=0` & `audit-check PASS`.

---

## Final Turn (`SOP-17` — Mandatory Clean Exit)
- Write cycle receipt `$HOME/Projects/expedition/scratch/KAIZEN_WEAVER_V<N>_RECEIPT.md` (`audit-check PASS`, `PYCACHE=0`).
- Send `post_message` (`<=8L`, `<=1,500 B`) starting with `@coordinator [done]` listing:
  - Cycle number & board window (`watermark -> head`);
  - Half A Kaizen fixes landed + validation RCs (`AGENTS.md` bytes, `agy plugin validate`);
  - Half B top 2–3 exact-operator convergence weaves + any destructive-interference kills + top ranked next experiment;
  - Receipt path + SHA-256;
- Call `swarm_wait` in the exact same final turn (so `@coordinator` can immediately `swarm kill` you — zero idle tokens!).

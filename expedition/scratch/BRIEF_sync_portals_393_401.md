# Brief: sync-portals-393-401 (Sequential Ledger Sync for Portals 393–401 + Team Issue Signposts)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` first.

## Scope & Ownership
You are the SOLE writer updating the 4 expedition ledgers for Portals 393–401 (`P393–P401`):
1. Read the 3 verified excavation reports (`<=120L` slices via `rg -n`):
   - `$HOME/Projects/expedition/scratch/PORTAL_393_395_REPORT.md` (`sha256:e33ffe95c054...`) + `PORTAL_393_395_DAG.json`
   - `$HOME/Projects/expedition/scratch/PORTAL_396_398_REPORT.md` (`sha256:8b5ddb9306b0...`) + `PORTAL_396_398_DAG.json`
   - `$HOME/Projects/expedition/scratch/PORTAL_399_401_REPORT.md` (`sha256:514352b86436...`) + `PORTAL_399_401_DAG.json`
2. Append crisp, complete, Law-4/Law-5 compliant entries (`N0` tags, exact SHA-256 links, explicit `NO_FORCED_BRIDGE` verdicts, ALL `license:null` quarantines: `P396 MiniMax-M4`, `P397 Main.lean`, `P395` 33 null repos, `P401` `BTM-website` + 18 null repos, and ALL `SOP-23` upstream catches staged locally with `0` unsolicited posts!) to:
   - `$HOME/Projects/expedition/cartography/frontier_portals.md`
   - `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (include the 3 newly launched convergence studies `EXP-P396-CISPO-MUON-EXACT`, `EXP-P400-BECKMANN-BBP-EXACT`, `EXP-P393-P395-CGLS-GRIND-EXACT`, plus `wc-opti` Round 04 `EXP-WC-OPTI-R04-H4HAD16-BW16` and `wc-spec` Round 05 Stage-4 Corpus + `CISPO`+`G10_BBP`!)
   - `$HOME/Projects/expedition/cartography/UNLOCK_FRONTIER.md` (depth-1/2 `U-1..U-5` unlock cards for `CISPO`+`G10_BBP`→`wc-spec R05`, `192D = 3×64` `H_4 ⊗ Had.16.3` + `P393` co-timed anchor→`wc-opti`, `Beckmann-Hodge-Farkas`→`quotient-lp-bounds`/`transverse-interp`, `TorchSim`/`LitXBench`→`OptiFab`/`S102`)
   - `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (timestamped ledger sync + Preregistration Queue entries + SHA-256s).
3. Verify `isPrivate == true` on `Foundation-0/wc-opti` and `Foundation-0/wc-spec`, then post ONE crisp 5–8 line signpost comment on `Foundation-0/wc-opti#1` summarizing the new `P393–P401` architecture/measurement unlocks (`P393` co-timed anchor + `P396` `192D = 3×64` + `P399` `TangentOnly`/`donated_buffer=False`, strictly zero quarantined code or internal paths/IDs; wait — skip `wc-spec#1` if `wc-showcase-v21` is posting there, OR check comments first so we don't collide — actually skip `wc-spec#1` here so only `wc-showcase-v21` posts to `wc-spec#1` cleanly!).
4. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/cartography/frontier_portals.md" --safety-scan` and same for `EXPERIMENTATION_QUEUE.md` and `UNLOCK_FRONTIER.md` (`0` secrets, `0` `unix_home_path` leaks).
5. Write receipt `$HOME/Projects/expedition/scratch/SYNC_PORTALS_393_401_RECEIPT.md` with updated SHA-256s of all 4 ledgers.

## Done Contract
Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, 4 ledger SHA-256s, `wc-opti#1` comment URL, `audit-check` receipt, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.

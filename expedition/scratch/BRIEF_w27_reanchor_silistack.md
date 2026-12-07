# Brief: `reanchor-silistack` — SOP-6 `aletheia diagnose` + `Moissanite-Labs/silistack#1` Peer-Input Excavation

Load your role profile from `$HOME/.gemini/config/plugins/aletheia-research/profiles/scout.md` first.
Work strictly CPU-only (zero PyTorch/GPU loads, zero weight downloads, zero global `~/.config` edits, zero CAPTCHA bypass, zero internal model/vendor/CLI names).

## Mandatory Tasks
1. **CS-01..CS-31 Drift & Repo State Verification:**
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia diagnose` (NEVER `-I`) and capture compact verdict/CS status.
   - Verify live GitHub `isPrivate`, `state`, and `headRefOid` for:
     - `Moissanite-Labs/silistack` (repo metadata, ALL non-`main` branches, open PRs, issues)
     - `Foundation-0/math0` branch `feat/sidon-gramian-heritage-lean4`
     - `Foundation-0/aletheia-corpus` PR `#1`
   - Note: run any standalone `gh` calls cleanly without chaining `&&` if sandbox-bypassed.
2. **Full Excavation of `Moissanite-Labs/silistack` Issue `#1` (SOP-9/10/16/18/19):**
   - Fetch the issue body AND ALL comments (every comment verbatim/structured, author handles, timestamps, reactions/edits if public).
   - Extract EVERY outbound URL/paper/repo/HF link mentioned in the issue & comments (`depth 1 -> 2`, cycle-safe, public-only).
   - Scan each external peer commenter's public GitHub repos (`isPrivate == false`, non-`main` branches, open PRs) and public HF portfolio (`models`, `datasets`, `spaces`, `collections`) per SOP-10 & SOP-18.
   - Run Turn-0 domain-stripped interposition (`SOP-19`):
     `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "silistack-issue-1" --text "<domain-stripped summary>" --json`
   - Run Historical-Corpus Interposition (`SOP-16`) against `Foundation-0/bayt-al-hikma` & `aletheia-corpus` where exact-operator resonance exists (Law 5 `OWN_TERMS_FIRST`, zero language smuggling).
   - Map every peer technical critique, suggestion, architectural proposal, benchmark, or counterexample directly onto our active stack (`SiliQuant`/`SiliKernels`/`SiliSense`/`HoloSphere`/`Weft`/`S210..S223`/`math0`/`aletheia`) using Law 2 (Steelman before falsifying) and Law 4 (`N0`/`N1`/`N2` + oracle class).
3. **Deliverables (zero `unix_home_path` leaks, `audit-check` PASS):**
   - `$HOME/Projects/expedition/scratch/WAVE27_SILISTACK_PEER_INPUTS.md`
   - `$HOME/Projects/expedition/scratch/WAVE27_SILISTACK_DAG.json`
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <SINGLE_PATH>` on each deliverable.
4. **Final Handoff (SOP-17):**
   - Post `@coordinator [done]` (`<=8L`, `<=1,500 B`) with `aletheia diagnose` CS status, repo checks, key `silistack#1` peer inputs & synthesis highlights, deliverable paths + SHA-256s, AND call `swarm_wait` in the SAME final turn.

# Worker Brief: `portal-scout-dec06` (Excavation of 6 New Portals `P521–P526` + Turn-0 Interposition + `SOP-9`/`10`/`16`/`18`/`19`/`23`)

**Mission:** Fully excavate, license-audit, domain-strip, interpose, and steelman all **6 new PI portals (`P521–P526`)**:
1. `P521`: `https://arxiv.org/html/2105.06332v2`
2. `P522`: `https://arxiv.org/html/2602.17917v1`
3. `P523`: `https://transformer-circuits.pub/2026/priorities-update/index.html`
4. `P524`: `https://deepaksingh98.github.io/projects/safety-wire/`
5. `P525`: `https://ryankim.me/blog/plato-key/`
6. `P526`: `https://github.com/RyanKim17920/platos-key-over-training`

**Read Profile First (Bounded `<=120L` slices):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/scout.md` (if exists; else `$HOME/.gemini/config/plugins/aletheia-research/SKILL.md` §1-§3)

## Mandatory Protocol (`SOP-7`, `SOP-9`, `SOP-10`, `SOP-12`, `SOP-16`, `SOP-18`, `SOP-19`, `SOP-22`, `SOP-23`)
- **NEVER run unbounded `grep -R`**. NEVER bypass CAPTCHAs or private access walls.
- **License & Security Wall First:** Check exact repo/paper licenses (`MIT`, `Apache-2.0`, `AGPL`, `license:null`) and security red flags on EVERY linked GitHub repo (`RyanKim17920/platos-key-over-training`, any `safety-wire` repo, etc.)!
- **Full-Branch & Open-PR Excavation (`SOP-9`) + Author-Graph (`SOP-10`) + Nested-Link DAG (`SOP-18`):**
  - Enumerate all non-`main` branches & open PRs on `RyanKim17920/platos-key-over-training` and any outbound GitHub repos linked from `safety-wire`, `plato-key`, or the two arXiv papers!
  - Scan public (`isPrivate==false`) repos/HF models/datasets of high-signal authors (`RyanKim17920`, `deepaksingh98`, paper authors) and trace outbound links (`depth 1 -> 2`, cycle-safe) — save DAG cleanly to `$HOME/Projects/expedition/scratch/PORTAL_DAG_DEC06_W3.json`.
- **Turn-0 Domain-Stripped Interposition (`SOP-19` & `SOP-16`):**
  - Strip vocabulary labels (`Stage A`) to raw mathematical operators/invariants for EACH portal, run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title ... --text ... --json` across all 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`, `math0`/`quotient-lp`/`incentre`, `S102`, `OptiFab`, `Aletheia`, `Bayt al-Ḥikma` `SOP-16`) AND specifically check braids with **`Moissanite-Labs/pc-wsc` (`G_dual` Dual-Gram, `P_null(M_g ⊙ ΔW)`, `PC-WSC-Seq` `N_cal < K` phase transition, HALO `Gemma-4-31B` safety steering)**! Save full interposition outputs to `$HOME/Projects/expedition/scratch/PORTAL_INTERPOSE_DEC06_W3.json`.
- **Falsifiable Steelman & `SOP-23` Upstream Audit:**
  - Identify concrete bugs/vacuity/missing guards in any public codebases (`UPSTREAM_PR_QUEUE.md`, DO NOT open 3rd-party PRs without PI sign-off!).
  - Propose top 3–5 steelmanned exact-operator experiments + Pure-`Init` Lean `4.36.0` (`Foundation-0/ground0`) targets with pre-registered kill gates and exact-$\mathbb{Q}$ `EV/cost` rankings!
- **Ledger Sync (`SOP-7` / `SOP-12`):**
  - Write full dossier to `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC06_W3.md`.
  - Append concise entries for `P521–P526` to `cartography/frontier_portals.md`, `cartography/EXPERIMENTATION_QUEUE.md`, `cartography/UNLOCK_FRONTIER.md`, and `verification/AUDIT_LOG.md` (append only!).
  - Run `$HOME/.local/bin/aletheia diagnose` on `frontier_portals.md` + `AUDIT_LOG.md` -> confirm **`HEALTHY 100.0`**!
  - Run `$HOME/.local/bin/aletheia audit-check` on dossier/receipt (`PASS`, `0` `/home/` leaks, `PYCACHE=0`).

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, crisp 1-line summary + license/quarantine tag for each of `P521–P526`, top 2–3 exact-operator braids (especially `pc-wsc`/HALO/`ground0` hits!), any `SOP-23` catches, `diagnose` score, dossier SHA-256 & path, then call `swarm_wait(since=...)` in the SAME final turn.

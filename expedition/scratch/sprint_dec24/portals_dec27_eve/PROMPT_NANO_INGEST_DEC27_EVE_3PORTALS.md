# Task: Full SOP-9/10/12/18/19 Portal Excavation & Ledger Ingest (Dec 27 Evening — 3 Portals)

You are an Aletheia portal excavator and ledger engineer. Execute full lossless T^0 harvesting, author-graph/branch/PR excavation, Turn-0 domain-stripped interposition, and ledger registration for THREE new PI portals:

1. **arXiv 2410.00038v1:** `https://arxiv.org/html/2410.00038v1`
2. **jschmied/slrn + Issue #135:** `https://github.com/jschmied/slrn` and `https://github.com/jschmied/slrn/issues/135`
3. **Peer Research — Guided Capacity Expansion Guide for SpinorFlow AI:** already saved verbatim at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec27_eve/PEER_SPINORFLOW_GUIDED_CAPACITY_EXPANSION_RAW.md`

## Mandatory Steps (ZERO Skimming, ZERO GPU, `PYTHONDONTWRITEBYTECODE=1`)
1. **Lossless T^0 Fetch (Portals 1 & 2):**
   - Save work into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec27_eve/`.
   - Fetch `https://arxiv.org/html/2410.00038v1` (and fallback `https://arxiv.org/abs/2410.00038` if HTML is large/chunked) -> save cleaned full extracted text (`T^0`) to `ARXIV_2410_00038_T0.txt` + note exact title, authors, abstract, main theorems/algorithms/numbers, and outbound links (SOP-18).
   - Fetch `https://github.com/jschmied/slrn/issues/135` (full issue body + ALL comments via `gh api`!), repo metadata, ALL non-`main` branches, open PRs (SOP-9), README + key docs/code, AND scan `jschmied`'s public repos (`isPrivate==false`, SOP-10 author graph!) -> save structured T^0 summary to `JSCHMIED_SLRN_T0.md`.
   - Explicitly record for EACH of Portals 1 & 2 whether it is **H4-clean** (pure math/physics/systems with ZERO RL/ML/LLM/quant/inference overlap) or **H4-restricted** (ML/RL/LLM/inference — must route to non-Claude only!).
2. **Turn-0 Domain-Stripped Interposition (SOP-19):**
   - Strip domain labels (Stage A -> Stage B bare operators) for ALL THREE portals and run:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<title>" --text "<bare-operator text>" --json`
     saving raw JSON outputs to `INTERPOSE_2410_00038.json`, `INTERPOSE_JSCHMIED_SLRN.json`, and `INTERPOSE_SPINORFLOW.json`.
   - Map exact bare-operator convergences (ZERO label smuggling!) across our active pillars, especially checking:
     - SpinorFlow `W_mem` + `.pbkc` (Galilean-detrended + bare Zeeman spinors) <-> our `LOCAL43` Programmable Cartridges + Trace Isolation + HKV (`Moissanite-Labs/weft-loom#80`) & `LOCAL46` Meridian Graph Co-Layer.
     - SpinorFlow D'Alembert Re-Equilibration + Adaptive-`K` settling (`1.24x-1.51x`) + `K=2x/3x` stability <-> our `LOCAL45` `ClockGate` (`78.27%` iterations saved, `0` flips) + `EquiQuant` + `LoopedWSP`.
     - SpinorFlow Non-Abelian `SO(4)` percolation threshold (`S_4 x Z_2`) + $S^2 \to S^3$ Hopf lift <-> our `LOCAL42` Post-Transformer (`S_5` exact `L=16..4,096`) & `LOCAL41` `SphereMap v4` ($S^{d-1}$).
     - SpinorFlow One-Way Active Channels (`J_{old<-new}=0, J_{new<-old}=O(1)`) + Polar-Column Extension + Exact Seebeck-Faraday compensation + Bessel $\rho$-Melt + Differential-LR Birth Schedule (curing Trap 5) <-> dynamic growth / continual expansion across `Weft` / `Meridian` / `SiliForge`.
3. **SOP-12 Ledger & Inbox Updates (Check WIP Cap `<=25`!):**
   - Append concise JSONL records for all 3 portals to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (using next sequential IDs after current tail).
   - Add concise entries for all 3 portals to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`.
   - Do NOT bloat `EXPERIMENTATION_QUEUE.md` past the 25 open WIP cap.
4. **Write Crisp Receipt (`<= 55 lines`)** to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec27_eve/NANO_INGEST_DEC27_EVE_3PORTALS_RECEIPT.md`
   Include: exact titles/summaries of `2410.00038v1` and `jschmied/slrn#135` (+ `jschmied` public repos/branches/PRs), H4 status of each, top bare-operator interposition hits across all 3 portals, exact `PI_INBOX.jsonl` IDs added, and top 3 falsifiable next experiments (with kill gates) unlocked by these 3 portals.

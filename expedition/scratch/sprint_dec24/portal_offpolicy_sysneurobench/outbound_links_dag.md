# Outbound Link DAG & Author-Graph Expansion (`LPI-319`: OffPolicy Inc.)

## Depth 0 (Primary Portals)
- `https://offpolicyinc.com/work/ai-in-neuro/` (`LLMs in Systems Neuroscience`, Peter Wang & Nico Christie, Dec 23, 2026; `97,132 B` HTML, `358 L` text).
- `https://github.com/offpolicyinc/sysneurobench` (`91b027b652853dfc5d10e20e34c63798a8f7abf8`, 1 branch `main`, 4 commits by `pwang724`, 0 PRs, 0 issues, 42 archived LLM submissions).

## Depth 1 (Direct Outbound Links from `ai-in-neuro`)
- **Primary Code & Data Repositories:**
  - `https://github.com/offpolicyinc/sysneurobench` (cloned & fully audited, then `/tmp/portal_sysneurobench` cleaned).
  - `https://github.com/MouseLand/cellpose` (`Cellpose-SAM` anatomical baseline used in Task 1 `4 x 5` matrix).
  - `https://dandiarchive.org/dandiset/000168` (`Janelia GENIE` simultaneous 2P + 50 kHz pipette ground truth, `CC-BY-4.0`).
  - `https://www.microns-explorer.org` (`IARPA MICrONS minnie65` 2P + serial-section EM + human-curated 3D nuclei, `CC-BY-4.0`).
  - `https://github.com/laude-institute/harbor` (`Harbor 1.4` dual-container agent/verifier evaluation framework).
- **Primary Literature Citations (28 DOIs across 2 tasks):**
  - *Task 1 Spike Inference & Indicators (14 DOIs):* Suite2p (`10.1101/061507`), CaImAn (`10.7554/eLife.38173`), OASIS (`10.1371/journal.pcbi.1005423`), CASCADE (`10.1038/s41593-021-00895-5`), ENS2 (`10.1016/j.crmeth.2023.100462`), C-SPIKES (`10.1101/2024.12.31.630967`), Chen GCaMP6 (`10.1038/nature12354`), Zhang jGCaMP8 (`10.1038/s41586-023-05828-9`), Inoue XCaMP (`10.1016/j.cell.2019.04.007`), Dana jGCaMP7 (`10.1038/s41592-019-0435-6`), Theis spike benchmark (`10.1016/j.neuron.2016.04.014`), Gauthier false transients (`10.1038/s41592-022-01422-5`).
  - *Systems Neuro Context (7 DOIs):* Bock 2011 (`10.1038/nature09802`), Ko 2011 (`10.1038/nature09880`), MICrONS 2025 (`10.1038/s41586-025-08790-w`), Rigotti mixed selectivity (`10.1038/nature12160`), Kerlin 2010 (`10.1016/j.neuron.2010.08.002`), Ziv place drift (`10.1038/nn.3329`), Rule drift (`10.1016/j.conb.2019.08.005`), Stringer visual geometry (`10.1038/s41586-019-1346-5`), Gallego manifolds (`10.1016/j.neuron.2017.05.025`).
  - *Task 2 3D Registration & Assignment (6 DOIs):* ICP (`10.1109/34.121791`), Coherent Point Drift (`10.1109/TPAMI.2010.46`), SimpleITK (`10.3389/fninf.2013.00045`), ANTs SyN (`10.1016/j.media.2007.06.004`), Bookstein Thin-Plate Splines (`10.1109/34.24792`), Kuhn Hungarian (`10.1002/nav.3800020109`).
- **Authors:** Peter Wang (`@BrainsAndTennis`, GitHub `pwang724`) & Nico Christie (`@nicochristie`, GitHub `nicochristie`).

## Depth 2 (Author-Graph & Sibling OffPolicy Inc. Pages / Public Repos)
- **GitHub Org `offpolicyinc` (`9` public repos, all `private == false`):**
  1. `offpolicyinc/sysneurobench` (`2*`, Python, pushed `2026-12-23`): primary portal.
  2. `offpolicyinc/fly-circuit-exploration` (`26*`, HTML, pushed `2026-10-20`): companion to `/work/fast-weights/` (*Fast-weight continual learning in a fly*: 4-neuron home-navigation synaptic fast weights!).
  3. `offpolicyinc/xbench` (`14*`, Python, pushed `2026-10-03`): companion to `/work/xbench/` (*Xbench: Twitter Vibes as an AI Eval*).
  4. `offpolicyinc/gamecraftgg` (`8*`, HTML, pushed `2026-11-12`): agent pipeline designs, builds, play-tests, and judges browser games in 60s.
  5. `offpolicyinc/deep-sports-analysis` (`76*`, Python, pushed `2026-10-28`).
  6. `offpolicyinc/fruitless` (`35*`, Python, pushed `2026-09-10`).
  7. `offpolicyinc/wc3env` (`32*`, C, pushed `2026-11-01`): Gym env via injected DLL (`/work/wc3env/`).
  8. `offpolicyinc/NotoriousData` (`2*`, Python, pushed `2026-10-19`).
  9. `offpolicyinc/dragonslayer` (`1*`, pushed `2026-10-23`): speech-to-radiology (`/work/dragonslayer/`).
- **High-Signal Sibling Essay Found on `offpolicyinc.com` (Depth 2):**
  - `https://offpolicyinc.com/work/theory-of-mind-circuit/` (*Mech Interping Theory of Mind*): claims in Qwen 3.8-27B, user-belief facts sit as KV rows on sentence-ending periods queried by thinking blocks (links `https://github.com/offpolicyinc/theory-of-mind`). Flagged for separate follow-up against `transverse-interp`.
  - `https://offpolicyinc.com/work/fast-weights/` (*Fast-weight continual learning in a fly*): links `offpolicyinc/fly-circuit-exploration`. Flagged for biological fast-weight follow-up against Strike 1.
- **Personal Public Repos:**
  - `pwang724`: `pwang724/SpreadsheetBench` (eval benchmark), `pwang724/pwang724.github.io`.
  - `nicochristie`: `gflights`, `dominoFitSolver`, `temple-run-overlay`, `Udacity_CarND_P1..P9` (Kalman filter, PID, lane finding).

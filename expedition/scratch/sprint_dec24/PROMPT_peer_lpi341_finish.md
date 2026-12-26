# Continuation: Finalize LPI-341 Excavation Receipt (`peer_lpi341_excavation/`)

A prior Codex run already downloaded the full raw corpus for `https://zenodo.org/records/18109461`, `https://arxiv.org/html/2610.39302v1`, author graphs, and outbound links into `$HOME/Projects/expedition/scratch/sprint_dec24/peer_lpi341_excavation/raw/` (including `arxiv_full_text.txt`, `build_link_dag.py`, Zenodo files, and its 10-check CPU oracle) before hitting its 900s timeout right before writing the final receipt.

## Task (DO NOT re-download what is already in `raw/`!)
1. Inspect `$HOME/Projects/expedition/scratch/sprint_dec24/peer_lpi341_excavation/raw/` (and check what scripts/outputs were already produced there and in `$HOME/Projects/expedition/scratch/sprint_dec24/PROMPT_peer_zenodo_arxiv_excavation.md`).
2. Complete any remaining local script execution:
   - Run `build_link_dag.py` (or finalize `$HOME/Projects/expedition/scratch/sprint_dec24/peer_lpi341_excavation/LINK_DAG.json`).
   - Run the existing CPU oracle `3x` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and save its exact JSON output.
   - Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "LPI-341 Peer Zenodo 18109461 + arXiv 2610.39302v1 + 1.png..4.png" --text "<Stage-B bare operator summary>" --json` and save to `INTERPOSE_RAG.json` (if not already present).
   - Inspect any Zenodo 18109461 files in `raw/` thoroughly (exact titles, authors, equations, theorems, code/data, outbound links, author repos).
3. Produce the complete deliverables ready to feed directly into our upcoming **Gemini 4 Neon XHigh <-> GPT-6.3 Astra Ultra** 4-round ping-pong (`LPI-341b`):
   - `$HOME/Projects/expedition/scratch/sprint_dec24/PEER_LPI341_EXCAVATION_RECEIPT.md` (comprehensive, verbatim equations, exact numbers, author graphs, link DAG summary, exact-operator interposition across all 7 pillars + Dory 2.0 `GDP` + EIM-1 + Horology `LPI-01`, Law-4 `N0/N1/N2` tags, SOP-27 Why-Peel, and concrete hypotheses for the Neon XHigh <-> Astra Ultra ping-pong).
   - `$HOME/Projects/expedition/scratch/sprint_dec24/peer_lpi341_excavation/FINDINGS.md` (`<=30L` compact index with exact claims, verbatim equations, falsifiers, and `file:line` pointers).
   - `SHA256SUMS` in `$HOME/Projects/expedition/scratch/sprint_dec24/peer_lpi341_excavation/` covering key outputs (`sha256sum -c SHA256SUMS` OK, zero `__pycache__`, zero GPU usage, zero `/home/<user>` paths in reusable prose).
   - Concise portal entry appended to `$HOME/Projects/expedition/cartography/frontier_portals.md`.

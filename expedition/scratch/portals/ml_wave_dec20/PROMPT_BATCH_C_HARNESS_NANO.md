You are executing a thorough, zero-skim (`K-11`) Portal Excavation + `SOP-9`/`10`/`18`/`19` + Tooling/Verification Integration analysis on Batch C (8 portals; `LPI-205`).

### Batch C Portals (Excavate ALL 8 Deeply)
1. **`https://github.com/anthropics/rattle`** — Inspect repo (`gh api` / shallow clone into `scratch/portals/ml_wave_dec20/rattle_repo`), branches/PRs (`SOP-9`), exact architecture/verification mechanism, and concrete integration points with Aletheia/Verge!
2. **`https://github.com/Cranot/roam-code`** — Inspect repo (`gh api` / shallow clone), branches/PRs (`SOP-9`), author repos (`SOP-10`), exact code-graph / AST / PageRank / symbol-indexing features, and how to weave into Aletheia's Thin-Coordinator & Verge!
3. **`https://galilei.com/research/who-specs-the-provers/`** — Fetch full article + outbound links (`SOP-18`), distill exact formal-specification/autoformalization critique, and cross-check against our `formal-conjectures#10924` modularity-spec bug + `math0` + `verge`!
4. **`https://www.letta.com/blog/swarm-harness/`** — Fetch full blog post + outbound links/repos (`SOP-18`), distill exact swarm-harness / memory / orchestration primitives, and compare directly against Aletheia's Erlang/OTP + `ext_worker_run.py` + `swarm_pane` architecture (concrete Kaizen upgrades!).
5. **`https://github.com/riverai-org/godel`** — Inspect repo (`gh api` / shallow clone), branches/PRs (`SOP-9`), org public repos (`SOP-10`), exact reasoning/prover/self-improvement architecture!
6. **`https://github.com/jaycewalzer1/open-edith`** — Inspect repo (`gh api` / shallow clone), branches/PRs (`SOP-9`), author public repos (`SOP-10`), exact functionality & primitives!
7. **`https://loom.loom-gateway.workers.dev/`** — Fetch live page/docs/headers/linked repos (`SOP-18`, public-only, zero CAPTCHA bypass!), distill exact architecture/purpose!
8. **`https://github.com/deepfates/inky`** — Inspect repo (`gh api` / shallow clone), branches/PRs (`SOP-9`), author public repos (`SOP-10`), exact functionality & primitives!

### Mandatory Interposition & Synthesis (`SOP-19` + `SOP-27`)
- Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<portal>" --text "<bare-operator primitives>" --json` for the highest-signal portals.
- Apply concise `SOP-27` Why-peeling to the unifying pattern across **Specification (`who-specs-the-provers`, `rattle`, `godel`) × Code/Swarm Harnesses (`roam-code`, `swarm-harness`, `open-edith`, `loom`, `inky`)**, and list concrete actionable Aletheia/Verge upgrades or upstream PR targets (if any bugs/gaps appear!).

Write the complete technical report to:
`$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/REPORT_BATCH_C_VERIF_HARNESS.md`
AND write a dense executive receipt (`<=35` lines) to:
`$HOME/Projects/expedition/scratch/portals/ml_wave_dec20/RECEIPT_BATCH_C.md`.

# Brief: Portal Family P435 — Verified Machine Code, Lean-Faster-Than-Rust, Anti-Cryptoslop & Formal Synthesis Cluster (8 Portals)

## Scope & Target Portals (ALL public; zero CAPTCHA bypass; STRICT `WEIGHTS=0`, CPU-ONLY)
1. `https://tacitresearch.com/blog/proved-faster-machine-code/`
2. `https://kim-em.github.io/blog/2026-7-24-why-lean-is-faster-than-rust/`
3. `https://mrosenberg.pub/blog/cryptoslop/`
4. `https://percisely.xyz/fiat-crypto`
5. `https://henniger.dev/post/djinn/`
6. `https://verified-garbage.dev/posts/announcing-verified-garbage/`
7. `https://aqueduct.verina.io/`
8. `https://github.com/Fortuna-laboratories/lemma/` *(delta check vs our prior `P419` excavation!)*

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`.
- **STRICT `WEIGHTS=0`, CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets printed (`tools/tavily_client.py` safe in-memory only).**
- **License Check First** on every linked GitHub repo (`license:null` => strict zero-copy quarantine!).
- **No bare `assert`s**, `3x -I` bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`), keep context `<350K` (`rg -n`, `<=120L` slices, compact extract files under `scratch/fv_codegen_raw/`).

## Required Protocol Steps (`SOP-9/10/16/18/19/22/23`)
1. **Full Extraction & Nested-Link / Repo-Graph Excavation (`SOP-9/10/18`):**
   - Extract technical content of all 7 blog/platform URLs via `$HOME/Projects/expedition/tools/tavily_client.py` / `curl`, AND diff `Fortuna-laboratories/lemma` vs our prior `P419` baseline (`scratch/PORTAL_FORMAL_CODESIGN_EXCAVATION.md`: check new commits, branches, open PRs, CI status!).
   - Follow high-signal linked public GitHub repos (`depth 1 -> 2`, cycle-safe, check licenses, branches/PRs, Lean/Coq/Rocq/Rust/PTX toolchains!). Record the complete Link DAG.
2. **Turn-0 Domain-Stripped Interposition (`SOP-19` / `Law 5`):**
   - Strip labels to raw primitives (proof-carrying machine code generation, verified compiler/e-graph/superoptimization, constant-time/limb-arithmetic synthesis, Lean 4 IR/reference-counting/specialization vs Rust bounds/aliasing, anti-vacuity/anti-cryptoslop spec auditing, formal benchmark harnesses like Verina/Aqueduct) and run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "Verified Machine Code Lean Faster Than Rust Cryptoslop Verina Lemma" --text "<stripped primitives>" --json` across all 7 pillars (incl. `bayt-al-hikma` `SOP-16`!).
3. **Exact-Operator Synthesis Across All 8 Portals + Direct Bridges Into Our Stack (`Laws 2, 2b, 3, 4, 5`):**
   - **Bridge A (`holoemit` + `silikernels` `DetReduce-Core` + `SiliQwen-4` PTX):** Extract actionable techniques from `tacitresearch` (proved faster machine code), `kim-em` (Lean 4 faster than Rust — FBIP/reference-counting/unboxing/specialization!), `fiat-crypto` (correct-by-construction limb/field arithmetic → directly mirrors `DetReduce-Core` `int64` `Q_safe` & `holoemit` Lean-proved PTX!), and `Fortuna-laboratories/lemma` (CUDA/Bend verified codegen!).
   - **Bridge B (`aletheia` Anti-Vacuity / `cite-audit` + `HALO` Flagship #1 `Proof-Carrying Loom`):** Extract exact failure taxonomies from **`mrosenberg/cryptoslop`** and **`verified-garbage.dev`** and **`aqueduct.verina.io`** and **`djinn`**! Compare their "slop / vacuous-proof / spec-mismatch" attack catalog directly against our `aletheia` Lean verifier (`Sop12`/`Law2b`/`math0` `127/127 []` / `P433` `(3:Nat)=3` catch) and our **HALO Dec-13 Flagship #1 `Proof-Carrying Loom`** — what concrete anti-slop checks should we add to `aletheia` & `HALO`?!
   - **Independent `$0` CPU Verification (`scratch/verify_fv_codegen_cluster.py`, `3x -I` bit-exact, `0` bare `assert`s):** Run exact mathematical/formal checks verifying key claims (e.g., Fiat-Crypto-style exact `int` carry-limb / `Q_safe` equivalence, anti-cryptoslop vacuity taxonomy test suite against our Lean verifier rules, and concrete `SOP-23` upstream PR/contribution opportunities across the linked repos!).
4. **Deliverables & Hygiene Gate:**
   - Write full synthesis report to `$HOME/Projects/expedition/scratch/PORTAL_FV_CODEGEN_CLUSTER_EXCAVATION.md` (with `N0`/`N1`/`N2` tags, Link DAG, `SOP-22` `U-1..U-5` forward unlocks, and `SOP-23` PR table).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/PORTAL_FV_CODEGEN_CLUSTER_EXCAVATION.md --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/host paths, `PYCACHE=0`).
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report/script paths, SHA-256s, key catches/anti-slop upgrades, and strongest bridges into `holoemit`/`DetReduce`/`aletheia`/`HALO`, then call `swarm_wait`.

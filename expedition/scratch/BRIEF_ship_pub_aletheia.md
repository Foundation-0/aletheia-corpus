# Brief: Wave B P0 — `Foundation-0/aletheia` Governance (`CS-33`, `CS-34`) + `aletheia cite-audit` Local Branch Staging (ZERO PUSH!)

## Mission
Prepare a rock-solid, tested, blinded-audit-ready local feature branch for **`Foundation-0/aletheia`** (via `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine` or clean clone per `$HOME/Projects/expedition/scratch/DEC04_REPO_PROMOTION_MANIFEST.md`) landing ALL Dec-04 Aletheia governance & tooling breakthroughs — **DO NOT PUSH** (`isPrivate==false`, holds for blinded external `PASS` + PI sign-off!).

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and `shipper.md`).
- **ZERO REMOTE PUSHES / ZERO PUBLIC PRs / ZERO PUBLIC ISSUE POSTS** (`isPrivate==false`!).
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO host paths, ZERO bare `assert`s, ZERO `license:null` quarantined code.**
- Preserve ALL existing passing tests (`run_all.py`, `audit-check`, `mutate`, `diagnose`, `agy plugin validate --strict`).

## Exact Steps
1. **Read `$HOME/Projects/expedition/scratch/DEC04_REPO_PROMOTION_MANIFEST.md`** (bounded slices) for `aletheia-s168-velocity-engine` status (`dirty=15`, `main@5fd1a241`, TOCTOU catch, `CS-33`/`CS-34` files) and `$HOME/Projects/expedition/scratch/PORTAL_DEEPMIND_AGY_EXCAVATION.md` for the `aletheia/cite_witness.py` (`aletheia cite-audit`) blueprint!
2. **Stage Clean Feature Branch (`feat/cs33-cs34-cite-audit`)** based on latest `origin/main` (`5fd1a241` or current `main`) without losing any uncommitted work in `aletheia-s168-velocity-engine` (create clean git worktree or stash/branch carefully — never destroy work!).
3. **Include & Verify All 4 Components:**
   - **`CS-33` (`SOP-12` Zero-Drop):** `Sop12ZeroDrop.lean` (`11/11` Pure-`Init` Lean `4.36.0`, `leanchecker --fresh RC=0`, literal `[]` axioms) + `aletheia/sop12_guard.py` + unit tests + `mutate` kill gate.
   - **`CS-34` (`Law 2b` Transform-Before-Close):** `Law2bTransformRescue.lean` (`11/11` Pure-`Init` Lean `4.36.0`, `leanchecker --fresh RC=0`, literal `[]` axioms) + `aletheia/law2b_rescue_guard.py` + unit tests + `mutate` kill gate.
   - **Stdlib `aletheia/cite_witness.py` (`aletheia cite-audit` CLI subcommand):**
     - Pure Python stdlib (`0` third-party deps, `0` bare `assert`s, strict symlink/TOCTOU `O_RDONLY|O_NOFOLLOW` file reads, bounded file size, `3x -I` parity):
       1. Local PDF `/EmbeddedFiles` & supplement attachment witness check (closes `P416` phantom `\embedfile` gap).
       2. `O(N+M)` streaming/linear reference-citation witness & DOI/arXiv/URL integrity checker (eliminates `science-skills#18` `O(N·M²)` lockup & `pdfjs` deadlock).
       3. Lean `import all` / `sorry` / `axiom` / `native_decide` / cancelled-CI citation claim checker (closes `P417`).
       4. **Zone-B PDF Prompt-Injection Airlock** scanner (detects hidden text, invisible Unicode `Cf`/`Mn`/RTL/zero-width/white-on-white/prompt-injection directives inside untrusted PDFs/papers before agent ingestion!).
     - Full standalone test suite (`test_cite_witness.py`) + negative/adversarial R5 controls (`3x -I` parity, `mutate` kill gate!).
   - **TOCTOU / Code Hygiene Fix** noted in the manifest (and omit duplicate `codeql.yml` if `cql=configured`).
4. **Full Verification Gate:**
   - Run `PYTHONPATH=<repo> python3 -B -m aletheia diagnose` (check clean health, `CS-33 CLEAR`, `CS-34 CLEAR`).
   - Run full `run_all.py` + `test_cite_witness.py` under `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Run `audit-check <new/modified files> --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/host paths, `PYCACHE=0`).
   - Verify `leanchecker --fresh` `RC=0` on both Lean files.
5. **Deliverable & Handoff:**
   - Write receipt to `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_STAGE_RECEIPT.md` with repo path, branch name, commit SHA, test/mutate/Lean/audit-check receipts, and `git diff --stat main..HEAD`.
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, branch+SHA, and test summary, then call `swarm_wait`.

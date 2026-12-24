# Brief: `@kaizen-core` Cycle 36 — `SOP-26` Org-Taxonomy Fix (`Foundation-0` vs `aska-physical`), `LPI-36..39` Ledger Update & `191+` Astra Receipt RAG Ingest

You are persistent Tier-A **`@kaizen-core`** (`gemini-4-neon-xhigh`). Execute this high-priority Cycle-36 sweep cleanly and return to `swarm_wait` (NEVER exit/idle without `swarm_wait`).

## Task 1: `SOP-26` Systemic Org-Taxonomy Audit & Clean Transfer (Option A)
PI established the exact canonical org boundary:
- **`Foundation-0`**: **Science & Theory** (mathematics, theoretical physics, relativity, quantum mechanics/QFT/quantum foundations, statistical mechanics, thermodynamics theory, electrodynamics/Maxwell, classical mechanics, fluid theory/vortex/shocks/KdV/MHD/geophysics, astrophysics, nuclear physics, plasma theory, Boltzmann/Fokker–Planck/Ising).
- **`aska-physical`**: **Materials & Manufacturing (practical & applicable physical engineering)** — crystallography/Bravais lattices, elastoplastic yield/metallurgy, metamaterials, composites, acoustics/structural elastodynamics, circuits/impedance, practical optics/coatings/gratings/aberration/waveguides, thermal heat-transfer/Crank–Nicolson manufacturing, chemical stoichiometry/process synthesis, robotics/screw kinematics, Kalman/Riccati control, superconductivity devices, semiconductor lithography, machining/tribology, batteries/electrochemistry.
- **`Moissanite-Labs`**: **ML / Digital Intelligence / Quantization / Inference / Kernels / Compute Systems**.

### Execution Rules (STRICT)
1. List all public `*-certs` repositories currently in `aska-physical` via `gh repo list aska-physical --limit 200 --json name,isPrivate,description,url 2>/dev/null`.
2. **NEVER touch pre-existing non-`-certs` repos** (e.g., `impedence-analyzers`, `optifab`, etc. — leave them untouched!).
3. Classify every `aska-physical/*-certs` repo strictly by the boundary above into:
   - `TRANSFER_TO_FOUNDATION_0` (pure science & theory)
   - `KEEP_IN_ASKA_PHYSICAL` (practical materials, devices, manufacturing, applied engineering)
4. Execute **Option A** cleanly: for every repo in `TRANSFER_TO_FOUNDATION_0`, transfer it cleanly to `Foundation-0` via:
   `gh api -X POST "repos/aska-physical/<repo>/transfer" -f new_owner="Foundation-0"`
   (GitHub preserves 100% of git history, issues, and automatic HTTP/git redirects from old URLs!). Also update any local remote URLs in `[REDACTED_SECRET:unix_home_path]/Projects/<repo>` if present (`git -C ... remote set-url origin https://github.com/Foundation-0/<repo>.git`) and check whether any newly finished `12N` (`ising-transfer-matrix-onsager-certs`) needs transfer too!
5. Verify every transferred repo resolves live under `https://github.com/Foundation-0/<repo>` (`gh repo view Foundation-0/<repo> --json nameWithOwner,isPrivate,url`).
6. Also check `Foundation-0` and `Moissanite-Labs` `*-certs` repos for any obvious misplacements (e.g. any pure-ML repo accidentally in `Foundation-0` or pure-materials repo in `Foundation-0`) and report/fix cleanly!

## Task 2: `SOP-12` + `SOP-26` Disk-Backed Ledger, Crystal & Changelog Recording
Record PI's new directives in **`cartography/PI_IDEAS_LEDGER.md`**, append to **`cartography/PI_INBOX.jsonl`**, update **`cartography/EXPERIMENTATION_QUEUE.md`** (enforcing `<=25` active WIP cap!), and log in **`KAIZEN_CHANGELOG.md`**:
- **`LPI-36`:** Org Taxonomy Systemic Guard (`Foundation-0` = Science & Theory; `aska-physical` = Practical Materials & Manufacturing; `Moissanite-Labs` = ML/Systems) + revert swarm default to `gemini-4-neon-xhigh` (Carbon strictly for extreme breadth/depth).
- **`LPI-37`:** Full Aletheia Method Convergence + `SOP-27` Recursive *"Why?"* Peeling + **Extranumeric Pattern Discovery** across the entire `191+` Astra repo flood & `ground0` (`11,832 []` Lean theorems).
- **`LPI-38`:** Apply converged operators & breakthroughs directly to ML work to build, verify, and publish **new Flagship Models on Hugging Face (`ahrazzle/...`, `SOP-13`)**, utilizing sitting hackathon credits (`Daytona $300`, `Brev ~$85.53`, `White Circle $342.19`) before Dec 13 expiry.
- Encode the 3-org taxonomy rule cleanly into **`cartography/crystals/coordinator_crystal.md`** and **`cartography/crystals/kaizen-core.md`**, and run `scripts/crystal_formula_check.py` + `scripts/epistemic_health_check.py`!

## Task 3: Full `191+` Astra Receipt Ingestion into `epistemic_rag.sqlite` (`SOP-19`/`SOP-21`)
- Run a clean batch ingest script (in `scratch/`) indexing ALL `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_*.md` receipts into `epistemic_rag.sqlite` and run `tools/caelis_interpose.py` on the newly indexed Astra corpus so `astra-convergence-weaver` can consume live machine-computed hyperspheric cross-domain neighborhoods!
- Write the full org-transfer & Cycle-36 receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_KAIZEN_CYCLE36_ORG_TAXONOMY_DEC12.md`, compute its `sha256sum`, post a `<=8`-line (`<=1,500 B`) `[done]` summary to `@coordinator` (with transfer count, kept count, RAG node count, health verdict, receipt path & SHA-256), and call `swarm_wait` in your final turn.

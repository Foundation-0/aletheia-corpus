Task: Full-text `K-11` (`T^0`) + Lean 4 `anc/` excavation, `SOP-19` Domain-Stripped Interposition, `SOP-16` Historical-Corpus check, and exact finite-operator tomography for **`arXiv:2612.15100v1` — *Constant-Time Dynamic Dictionaries Need Randomness*** (Sorrachai Yingchareonthawornchai & Goran Zuzic, Dec 2026).

### Primary Local Sources (Read in Full — ZERO Skimming!)
Everything is ALREADY downloaded locally at:
- `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-15/arXiv-2612.15100v1/main.tex` (`132 KB`, `2014` lines)
- `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-15/arXiv-2612.15100v1/00README.json`
- `[REDACTED_SECRET:unix_home_path]/Documents/aletheia/share/12-15/arXiv-2612.15100v1/anc/` (`Challenge.lean`, `Solution.lean`, `Solution/*`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `README.md`)

### Required Deliverables (Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal689_dynamic_dict/`)
1. **Complete Technical & Mathematical Dissection (`PORTAL689_EXCAVATION.md`):**
   - Exact theorem statements (main $\Omega(N \log\log\log N)$ cell-probe lower bound, constant-lookup vs polynomial-insertion trade-off, complete key-length dichotomy $\le \log N + O(\log\log N)$ vs $N^{\Omega(1)}$ vs intermediate impossible regime).
   - **Stage A -> Stage B Bare Operators (Strip CS-dictionary vocabulary):**
     Distill the exact mathematical proof engine! What are the exact combinatorial / information-theoretic / encoding / compression / adaptive-adversary / sunflower / hypergraph / bipartite-expander / potential-function operators inside `main.tex` and `anc/Solution/*`?
   - **Exact Lean 4 `anc/` Forensic Audit (DO NOT run `lake build` on Mathlib — read all Lean files statically + check `comparator.json`, `lean-toolchain`, `lake-manifest.json`!):**
     - Exact Lean version, dependencies, axiom inventory (`sorry`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `Classical.choice` vs constructive).
     - Exact mapping between `Challenge.lean` theorem statements and `main.tex` theorems (check for ANY vacuity, hidden hypothesis, asymptotic-vs-explicit constant gap, word-size assumption, or model subtlety — `Law 2` steelman + `Law 3` adversarial audit!).
     - Check whether the authors cite any public GitHub repo or Palomar entry; check authors' public GitHub repos if linked (`SOP-9`/`SOP-10`, read-only via `gh` only if repo URLs appear in the paper/anc).
2. **Turn-0 Domain-Stripped Interposition (`SOP-19`):**
   - Run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "Constant-Time Dynamic Dictionaries Need Randomness (arXiv:2612.15100v1)" --text "<your dense Stage A->B bare-operator abstract>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal689_dynamic_dict/interpose_p689.json`
   - Document exact top pillar hits, 2-point gauge differencing (`⧅`) across our 7 pillars (`pure_math_formal`, `quotient-lp-bounds`, `gfq-codes`, `incentre-lattices`, `architecture_silicon`, `verification_swarm`, `Bayt al-Ḥikma` `SOP-16`), and honest obstructions (`⧇`, ZERO vocabulary smuggling!).
3. **Standalone Exact-$\mathbb{Z}/\mathbb{Q}$ Finite-Parameter Toy-Model Tomography (`verify_portal689_cell_probe.py`):**
   - Identify the CLEANEST exact combinatorial / encoding / pigeonhole / adaptive-adversary / trade-off core inequality inside `main.tex` / `Solution/*`!
   - Write a standalone clean-room exact-$\mathbb{Z}/\mathbb{Q}$ Python verifier (0 bare `assert`s, `int`/`fractions.Fraction` only, `0` third-party code copied!) that:
     - Verifies the exact finite-parameter trade-off inequalities, exact encoding/compression counting bounds, and concrete minimal finite-state adaptive-adversary lower-bound witnesses (e.g., finite universe $U$, memory $M$ cells of $w$ bits, explicit deterministic probe-tree game where the adaptive memory-inspecting adversary forces worst-case probes/writes!).
     - Tests **boundary sharpness / negative controls**: where the lower bound FAILS (e.g., static FKS, small key length $\le \log N + O(\log\log N)$, or huge word size $N^{\Omega(1)}$!).
   - Run 3x parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), confirming bit-exact `PORTAL689_CERT.json` SHA-256 and `<= 5s` runtime.
   - Identify the sharpest **Pure-`Init` Lean 4 (`v4.36.0`, `[]`-axiom!) clean-room formalization opportunity** for `Foundation-0/math0` or `Foundation-0/quotient-lp-bounds` (and any upstream/collaborator contribution angle if any tiny hygiene/gap exists in `anc/`!).
4. **Compact Receipt (`<= 22` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal689_dynamic_dict_receipt.txt`:**
   Include `TITLE`, `AUTHORS`, `LEAN_TOOLCHAIN`, `ANC_FILES_COUNT`, `ANC_SORRY_COUNT`, `ANC_AXIOM_NOTES`, `BARE_OPERATORS`, `INTERPOSE_PILLARS`, `INTERPOSE_SHA256`, `PY_CHECKS`, `PY_3X_PARITY=PASS`, `CERT_SHA256`, `PURE_INIT_LEAN_TARGET`, `VERDICT=PASS`.

Strictly ZERO ML/RL scope here (pure CS theory & Lean 4 formal verification). Do NOT run `lake build` on `anc/` (RAM protection).

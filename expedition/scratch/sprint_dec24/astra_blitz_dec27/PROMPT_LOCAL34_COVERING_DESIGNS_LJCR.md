# Wave-10 Local Astra Strike #34 — Covering Designs $C(v, k, t)$ World Records (La Jolla Covering Repository + Zero-Axiom Lean 4.37.1)

You are an autonomous frontier mathematical researcher and formal-verification engineer (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your mission: beat **multiple live published upper bounds** for combinatorial **Covering Designs $C(v, k, t)$** (minimum number of $k$-subsets of $\{0,\dots,v-1\}$ such that every $t$-subset is contained in at least one block) against Dan Gordon's live **La Jolla Covering Repository** (`https://ljcr.dmgordon.org/cover/` / `https://www.dmgordon.org/cover/` / `https://ljcr.dmgordon.org/cover/table.html` and recent 2025–2026 literature), and package every verified improvement with **zero-axiom `Init`-only Lean 4.37.1 proofs**, dual independent Python oracles, C++17 deterministic replay, and strict prose/hygiene checks.

**TIME BUDGET:** Target completion in **16–22 minutes** so the deliverable is 100% finished, verified, checksummed, and clean before timeout!

## Mandatory Scientific & Engineering Rules
1. **Live Baseline Fetch & Anti-Stale Check (First 2 Minutes):**
   - Fetch live published upper bounds from Dan Gordon's La Jolla Covering Repository (`ljcr.dmgordon.org/cover/` — e.g. `show_cover.php?v=...&k=...&t=...` or the current tables for $t \in \{3, 4, 5\}$, $k \in \{5, 6, 7, 8\}$, $v \in [14, 36]$) and check arXiv/recent 2025–2026 covering-design papers so you NEVER claim a beat against a stale table. Save exact fetch date (`2026-12-27`), URLs, and baseline values in `deliverable/sources.json`.
   - Select **high-opportunity open cells** where $\binom{v}{t} \le 60{,}000$ (so exhaustive $t$-subset verification in C++, Python, AND Lean 4.37.1 is blazingly fast!) and the gap between lower bound (Schönheim bound) and live LJCR upper bound is $\ge 2$.
   - Prime hunting grounds to probe immediately:
     - $t=3$: $(v,k,3)$ with $k \in \{5, 6, 7\}$, $v \in [18, 35]$ (e.g., `C(20,6,3)`, `C(22,6,3)`, `C(23,6,3)`, `C(25,6,3)`, `C(27,6,3)`, `C(28,6,3)`, `C(29,6,3)`, `C(24,7,3)`, `C(26,7,3)`, `C(27,7,3)`, `C(29,7,3)` — check live LJCR first!).
     - $t=4$: $(v,k,4)$ with $k \in \{5, 6, 7\}$, $v \in [14, 24]$ (e.g., `C(16,6,4)`, `C(17,6,4)`, `C(18,6,4)`, `C(19,6,4)`, `C(20,6,4)`, `C(21,6,4)`, `C(17,7,4)`, `C(18,7,4)`, `C(19,7,4)`).
     - $t=5$: $(v,k,5)$ with $k \in \{6, 7\}$, $v \in [13, 18]$ where $\binom{v}{5} \le 12{,}000$.
2. **High-Power C++17 Search (`-O3`, `OMP_NUM_THREADS=2`):**
   - Build a clean, deterministic, seeded C++17 search engine combining:
     - **Simulated annealing / tabu search** directly on bitmask block sets (`uint64_t` bitmasks, $O(1)$ uncovered $t$-subset delta updates via inverted index from blocks to covered $t$-subsets!), initialized from cyclic/group orbits ($\mathbb{Z}_v$, $\mathbb{Z}_{v-1}\cup\{\infty\}$, $\mathbb{Z}_a \times \mathbb{Z}_b$, or lifted/punctured best known designs) AND free-block annealing (breaking cyclic symmetry when non-cyclic beats cyclic!).
     - **Parallel multi-start** across 2 threads (`OMP_NUM_THREADS=2`) with strict wall-clock capping per cell (e.g. 20–45s per promising cell, intensifying on cells hitting `uncovered <= 3`!).
   - Aim for **5–15+ rock-solid, strictly smaller covering designs** beating live LJCR upper bounds (never count trivial derivations unless clearly separated; focus on genuinely new smaller covering numbers $C(v,k,t) \le b_{\text{new}} < b_{\text{LJCR}}$!).
   - Save deterministic replay seeds and verify the C++ engine reproduces every winning design byte for byte.
3. **Zero-Shared-Code Independent Verification:**
   - Write **two independent stdlib-only Python verifiers** (`oracle_a.py` using integer bitmasks, `oracle_b.py` using sorted tuples / `itertools.combinations`) checking:
     - Exact number of blocks $= b$, every block has cardinality exactly $k$ and entries in $\{0,\dots,v-1\}$,
     - Exhaustive coverage of EVERY single one of the $\binom{v}{t}$ $t$-subsets (exact count verified!),
     - Identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`,
     - Adversarial tamper-rejection tests (dropping 1 block, mutating 1 element, changing block size, truncating file -> non-zero exit!).
4. **Zero-Axiom `Init`-Only Lean 4.37.1 Formal Proofs (CRITICAL!):**
   - Create `deliverable/lean/` with `lean-toolchain` = `leanprover/lean4:v4.37.1` and **ONLY `import Init`** (NO Mathlib, NO `sorry`, NO custom `axiom`, NO `native_decide`!).
   - Prove for EVERY record design that every $t$-subset of `Fin v` (represented by exact bitmask/indices) is covered by an explicit block in the witness list, yielding an exact theorem `C(v, k, t) <= b` with **`#print axioms` reporting ZERO axioms (`does not depend on any axioms`)**!
   - **Pro Tip for Fast Zero-Axiom Kernel Proof:** Use an explicit witness-index array or fast recursive `Nat` bitmask check over sorted tuples $0 \le a < b < c < \dots < v$ (checking `(t_mask &&& block_mask) == t_mask` by indexing directly into the witness block array or checking against an array of bitmasks), keeping `lake build --wfail` AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` fast (< 2 min total, < 2 GiB RAM!).
   - **CRITICAL RAM SAFETY RULE:** NEVER run bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` inside `deliverable/lean/`!
   - Clean `.lake/` completely before computing `SHA256SUMS`!
5. **Deliverable Hygiene, `apros` Gate & Packaging:**
   - Place all shippable artifacts cleanly inside:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local34_covering_designs_ljcr/deliverable/`
     (zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, internal IDs like `LOCAL34`/`LPI-`/`SOP-`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, model/vendor/CLI names, or em-dashes `—`).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <file> --dupes --strict` (`0` failures, `0` warnings) on ALL public Markdown files (`README.md`, `FINDINGS.md`, `REPORT.md`, `WHY_PEEL.md`).
   - State honest scope: lower bounds (Schönheim/published) vs new certified upper bounds; exact covering numbers remain open where lower < upper; priority beyond fetched LJCR snapshot & checked literature remains open.
   - Generate `deliverable/SHA256SUMS` (sorted, covering every file in `deliverable/` except `SHA256SUMS` itself), verify `sha256sum -c SHA256SUMS` RC=0, create zip archive `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local34_covering_designs_ljcr/covering-designs-records.zip`, and verify extracting it into `/tmp/` passes `sha256sum -c SHA256SUMS` byte-for-byte.
6. **Concise Receipt (`<= 35 lines`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local34_covering_designs_ljcr/ASTRA_LOCAL34_RECEIPT.md` summarizing every beaten cell (`(v,k,t)`, live LJCR bound, new certified bound, gain, Schönheim lower bound, total $t$-subsets checked), Lean 4.37.1 build + `leanchecker --fresh` + `#print axioms` summary, C++/Python 3-mode + tamper checks, `apros` gate result, `SHA256SUMS` count & digest, and archive SHA-256.

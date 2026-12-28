# Wave-10 Local Astra Strike #36 — CSS qLDPC BREAK-100 Frontier (`w=8 > 100`, `w=7 > 65`, `w=6 > 40`, `w=5 > 16` + Lean 4.37.1)

You are an autonomous frontier quantum-coding researcher and formal-verification engineer (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your mission: push our exact-certified CSS qLDPC capacity frontier **PAST THE HISTORIC `kd²/n > 100.0` BARRIER** (within the live `qecchallenge.com` CSS schema & qubit limits, strictly beating the live `qecchallenge.com` board, ALL `121` prior exact-certified codes in sibling directories, and ALL eligible direct sums), and package every verified world record with `Init`-only Lean 4.37.1 proofs, independent C++17 + Python exact distance certification, schema-valid `challenge-codes.zip`, and strict prose/hygiene checks!

**TIME BUDGET:** Target completion in **18–22 minutes** so the deliverable is 100% finished, verified, checksummed, and clean before timeout!

## Fast-Start Advantage (Zero Setup Waste!)
1. **Inspect Our Proven Break-80 Engine Immediately (First 90 Seconds):**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local32_qldpc_break80_frontier/ASTRA_LOCAL32_RECEIPT.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local32_qldpc_break80_frontier/deliverable/WHY_PEEL.md` (plus its C++17 search/verifier and live `qecchallenge.com` snapshot `sources.json` / `comparison.csv`, which ALREADY includes all 107 earlier codes + `LOCAL32`'s 14 codes = all `121` prior codes!).
   - Verify the exact maximum qubit count $n_{\max}$ accepted by `qecchallenge.com` (check the live board/schema snapshot — e.g. $n \le 1000$ or $n \le 1024$ — and stay strictly inside valid challenge limits!).
2. **Primary Frontier Targets (Break-100 + All 4 Weights!):**
   - **Weight 8 (`w = 8`) — BREAK-100 (`kd²/n > 100.0`!):** `LOCAL32` achieved `[[608, 156, 18]]` (`kd²/n = 83.13`) and `[[616, 158, 18]]` (`83.10`). Push $n \in [640, 1000]$ (e.g., lifted/cyclic/bivariate-bicycle/quasi-cyclic odd-check families) targeting:
     - `d = 19` with $k/n \ge 0.28$ ($kd^2/n \ge 101$), OR
     - `d = 20` with $k/n \ge 0.255$ ($kd^2/n \ge 102$), OR
     - `d = 18` with $k/n \ge 0.31$ ($kd^2/n \ge 100.4$), OR any strictly higher exact-certified `w=8` frontier records (`85+`, `90+`, **`100+`**!).
   - **Weight 7 (`w = 7`) — BREAK-65 (`kd²/n > 65.0`!):** Beat `LOCAL32`'s `[[640, 128, 17]]` (`57.80`, `+56`). Push $n \in [650, 960]$, $d \in \{18, 19, 20\}$!
   - **Weight 6 (`w = 6`) — BREAK-40 (`kd²/n > 40.0`!):** Beat `LOCAL32`'s `[[612, 68, 18]]` (`36.00`, 3.0x IBM Gross!). Push $n \in [624, 960]$, $d \in \{19, 20, 21, 22\}$!
   - **Weight 5 (`w = 5`) — BREAK-16 (`kd²/n > 16.0`!):** Beat `LOCAL32`'s `[[720, 60, 13]]` (`14.08`). Push $n \in [720, 980]$, $d \in \{14, 15, 16\}$!
   - **Strict Anti-Duplication & Direct-Sum Dominance Rule:** Every reported code MUST strictly beat (a) the live `qecchallenge.com` board, (b) ALL 121 prior codes (`LOCAL3` 9 + `LOCAL11` 35 + `LOCAL16` 48 + `LOCAL27` 15 + `LOCAL32` 14), (c) ALL unrestricted direct sums of prior codes, AND (d) all direct sums of the other new codes in this deliverable!
3. **Exact Independent Distance Certification (Zero Heuristics, Zero Upper-Bound Only!):**
   - For EVERY winning code, certify **EXACT** $d_X$ AND $d_Z$ (`d = min(d_X, d_Z)`) using BOTH:
     1. Deterministic C++17 (`-O3`, `OMP_NUM_THREADS=2`) exact branch-and-bound exploiting cyclic symmetry + odd-check + disjoint-support lower bounds (producing explicit minimum-weight logical witnesses $x, z$ AND exact proof of no lower-weight logical operator), AND
     2. Independent stdlib-only Python exact verifier (checking `H_X H_Z^T = 0 (mod 2)`, exact row weights $\le w$, exact `k = n - rank(H_X) - rank(H_Z)`, exact logical witnesses, and exact distance lower bound via independent code!).
   - Keep exact certification wall-clock fast (e.g., pick cyclic/quasi-cyclic symmetries where exact distance search finishes in seconds to ~1 minute per code, so all winning codes are 100% exact-certified well within your 18–22 minute budget!).
   - Verify 3-mode Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and strong adversarial corruption-rejection tests!
4. **`Init`-Only Lean 4.37.1 Formal Proofs (CRITICAL!):**
   - Create `deliverable/lean/` with `lean-toolchain` = `leanprover/lean4:v4.37.1` and **ONLY `import Init`** (NO Mathlib, NO `sorry`, NO custom `axiom`).
   - Certify CSS commutation, check weights $\le w$, ranks, logical dimension $k$, explicit minimum-weight $X/Z$ witnesses, exact rational `kd²/n` comparisons, and search-rule soundness; run `lake build --wfail` (`RC=0`) and `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` (`RC=0`) keeping peak RAM `< 2.5 GiB`!
   - **CRITICAL RAM SAFETY RULE:** NEVER run bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` inside `deliverable/lean/`!
   - Delete `.lake/` completely before computing `SHA256SUMS`!
5. **Deliverable Hygiene, `apros` Gate & `challenge-codes.zip` Packaging:**
   - Place all shippable artifacts cleanly inside:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local36_qldpc_break100_frontier/deliverable/`
     (zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, internal IDs like `LOCAL36`/`LOCAL32`/`LPI-`/`SOP-`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, model/vendor/CLI names, or em-dashes `—`).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py"` with `--dupes --strict` (`0` failures, `0` warnings) on ALL public Markdown files.
   - Generate `deliverable/SHA256SUMS` (sorted), verify `sha256sum -c SHA256SUMS` RC=0, build `deliverable.tar.gz` (extracting cleanly byte-for-byte), AND build schema-valid `challenge-codes.zip` (with anonymous attribution, ready for `unitaryfoundation/qldpc-challenge`, do NOT submit remotely!).
6. **Concise Receipt (`<= 35 lines`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local36_qldpc_break100_frontier/ASTRA_LOCAL36_RECEIPT.md` summarizing every winning code (`[[n,k,d]]`, `w`, earlier best `k`, gain, `kd²/n`), C++/Python exact certification & tamper checks, Lean 4.37.1 build + `leanchecker --fresh` + axiom summary + peak RAM, `apros` gate result, `SHA256SUMS` count & digest, and archive SHA-256s.

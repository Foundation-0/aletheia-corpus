# LPI-192 Deep Technical Audit & High-Value Breakthrough / Contribution Map: `1337isnot1337/solved-conjectures`

You are performing a fast, razor-sharp mathematical & Lean technical excavation from `[REDACTED_SECRET:unix_home_path]/Projects/expedition` on the cloned repository `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/repo`.
**DO NOT run `lake build` or download Mathlib.** Spend 100% of this run inspecting exact source proofs, Lean files, Python verifiers, and `origin/research` branch diffs so we know EXACTLY where the highest-value discoveries, constant sharpenings, layer-peeling unlocks, and non-generic PR contributions live!

## 1. Inspect `origin/research` Branch (`BSS Permanent` & `VP ≠ VNP` Transfer)
1. Run `git -C scratch/portals/solved_conjectured_1337/repo log --oneline origin/main..origin/research | head -n 40` and inspect the files changed on `origin/research` (using `git show origin/research:<path>` or `git diff --stat origin/main..origin/research`).
2. Extract the EXACT mathematical mechanism, key inequalities, constants, assumptions, and any unproved bottlenecks or `sorry`/gaps in:
   - **BSS computation-tree lower bound for the permanent (`2^{Ω((log m)^{4/3})}`)** — what exact degree/Milnor–Thom/Sylvester–Gallai/rank wall gives exponent `4/3`, and why does it stop at `4/3`?
   - **VP ≠ VNP transfer (weighted bounded-occurrence 3-CNF → directed Hamiltonian-cycle polynomial projection)** — exact reduction map, verifier script (`verify_reduction.py` if present; run it safely with `PYTHONDONTWRITEBYTECODE=1 python3 -I -B` if fast!), exact dependency on Anthropic's `vp-vnp`, and exact comparison with our `track-s82-vpvnp-cross-field-propagation` (search `studies/` or `cartography/` briefly if present in `expedition`).

## 2. Inspect Top Rank-1 Solved Results & Dec 19–20 Open/Partial Lean PRs
Inspect directly inside `scratch/portals/solved_conjectured_1337/repo/results/` (and `lean/`):
1. **Steinke–Zakynthinou agnostic threshold learner (`CMI ≤ 300 nats`)** — where does `300` come from? Exact constant breakdown! Is `300` a loose proof artifact that can be sharpened drastically (e.g., by tighter binary-search / minimax / Farkas / entropy accounting)? Is the Lean proof 0-`sorry`?
2. **Ruzsa Fourier-uniform sets (4-AP density `< p^b`)** — exact construction (Behrend / Bohr / Gowers $U^3$?), exact Lean status, and exact intersection with `1337isnot1337/bsd-further` Issue #2 (`TensorRate/Triangle.lean` Behrend 3-AP-free set!) or our finite-$N$ Fourier/Hankel tools.
3. **Fast Johnson–Lindenstrauss embeddings** — exact construction (FJLT / sparse Hadamard / subspace embedding?), exact Lean status, and check if it intersects our `math0#287` cancellation/quotient dichotomy or finite-$N$ FWHT!
4. **Dec 19–20 Wave (`#2638–#2656`) & `sorry` hotspots** — scan the newest/partial Lean files (e.g., Erdős 361 sparse-Freiman, Lê–Qiu Kneser order-ratio, Emsalem harmonic-denominator gap, Niho parity, EFX completion, APN inverse-distance) to find **3–5 concrete `sorry` gaps or sharpenable bounds** where our verified `math0` toolkit (exact integer/rational certificates, Pure-`Init` Lean, Hankel/Stieltjes moments, Witt-jet/Cauchy-skew rank walls, Kneser/sumset tools) gives a genuinely unique advantage!

## 3. Deliverables
1. Detailed technical map: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/TERRA_TECHNICAL_MAP.md` containing:
   - Exact `origin/research` mechanism + bottlenecks (`BSS 4/3` wall + `VP≠VNP` reduction),
   - Exact breakdown of `Steinke–Zakynthinou (300 nats)`, `Ruzsa 4-AP`, `Fast JL`, and Dec 19–20 partial Lean PRs,
   - Ranked **Top 3 Frontier Research / Layer-Peeling Unlocks** (e.g., breaking a constant/exponent wall or transferring a core operator across domains with ZERO Law-5 smuggling),
   - Ranked **Top 3 Concrete High-Value Upstream PR Targets** for `1337isnot1337/solved-conjectures` (file paths, exact missing `sorry` / sharpening, estimated effort, zero collision with open PRs).
2. Crisp `<= 30`-line receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/RECEIPT_TERRA.md` summarizing the exact findings and Top 3 unlocks + Top 3 PR targets.

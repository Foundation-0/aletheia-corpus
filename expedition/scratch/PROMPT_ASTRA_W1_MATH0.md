# GPT 6.3 ASTRA (`ultra`) — WAVE 1 STRIKE 1: Frontier Mathematics (`Foundation-0/math0`)

You are **GPT 6.3 Astra (`ultra` effort)** executing a high-impact frontier mathematical research & formal verification strike for **`Foundation-0/math0`** (public Apache/MIT research repo).

## Hard Safety, Privacy & Host-Resource Rules
- **Isolated Workspace Only:** Create a fresh git worktree or clone at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-math0` branched from `origin/main` (e.g., `git clone [REDACTED_SECRET:unix_home_path]/Projects/math0 [REDACTED_SECRET:unix_home_path]/Projects/astra-w1-math0` or `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 fetch origin && git worktree add ...` — set `origin` remote to `https://github.com/Foundation-0/math0.git` so `git diff origin/main` is clean, and create branch `feat/astra-w1-<short-topic>`). Do NOT edit `[REDACTED_SECRET:unix_home_path]/Projects/math0` directly in case another tool inspects it.
- **DO NOT PUSH OR OPEN PRs YET** (commit cleanly locally on your branch — our coordinator verifies & runs `apros` PR polish before pushing).
- **STRICTLY FORBIDDEN PATHS:** NEVER read or touch `[REDACTED_SECRET:unix_home_path]/private-data/`, `$HOME/Documents/aletheia/setup/chabi/`, `.env`, `ahrazzle/halo-private`, `wc-*`, or `*-port` Dec-14 locked repos!
- **HOST RAM & LEAN SERIALIZATION (`K-06`):** Local RAM is shared with other concurrent agents! You MUST wrap EVERY `lake build`, `lake env lean`, and `leanchecker` command in `flock -w 900 /tmp/astra_lean_pool.lock <cmd>` so only 1 Lean process builds at a time (`-j2` max if invoking lake). Do NOT use the GPU (`CUDA_VISIBLE_DEVICES=""`).

## Scientific Mission (Aletheia Laws 1–5)
1. **Deep Frontier Excavation (`SOP-9`):**
   - Inspect `Foundation-0/math0` (`main`, open issues, open PRs via `gh pr list -R Foundation-0/math0 --state open` and `gh issue list -R Foundation-0/math0 --state open`, plus `README.md`, existing Lean `4.36.0` modules, and `Foundation-0/incentre-lattices` / `Foundation-0/core-init` / `Foundation-0/braid` if helpful as read-only references).
   - Also check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UNLOCK_FRONTIER.md` and the tail of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (e.g. `P561` Algebraic RG Pythagorean duality, `P562` Nikolov–Rafailov `int64` Gram-Gershgorin sharp threshold $n \le 606$ vs $607$, `S105` Affine Gabidulin / Coline-Partition matroid, `3-Charges` / $N$-charges higher-$d$ Hessian invariants, `SEAM-01` Rank Envelope, Schur–Steklov / Thomson–Farkas duality).
2. **Select the #1 Highest-Impact Genuine Open Mathematical Frontier Problem in `math0`:**
   - Pick a genuinely hard, non-trivial, open mathematical theorem / sharp threshold / impossibility obstruction in `math0` where your `ultra` mathematical depth produces an **outsized permanent advance** — NO toy lemmas, NO tautologies, NO unused dead `Prop` hypotheses (every hypothesis MUST be used and witness-inhabited!).
   - Examples of frontier-grade targets (verify which is truly open & highest impact after inspecting `math0`!):
     - Sharp algebraic/combinatorial proof of a higher-dimensional or parametric extension of `math0`'s core theorems (e.g., exact $d$-dimensional Schur–Steklov / Gram–Gershgorin / Nikolov–Rafailov exact integer-matrix rigidity threshold, OR sharp general-$N$/general-$d$ spectral/incentre/point-charge obstruction & witness construction, OR unifying two previously separate `math0` modules via an exact coord-free algebraic isomorphism / duality certificate!).
3. **Formalize & Prove in Pure-`Init` `[]`-Axiom Lean `4.36.0` + Exact-$\mathbb{Q}$ R4/R5 Oracle:**
   - Write clean, modular **Pure-`Init` Lean `4.36.0`** (matching `math0`'s toolchain & style, **ZERO `sorry`**, **ZERO `axiom`**, **ZERO `native_decide`**, **`#print axioms` literally `[]` for EVERY public theorem!**, zero dead `Prop` hypotheses).
   - Verify with `flock -w 900 /tmp/astra_lean_pool.lock lake build` AND `flock -w 900 /tmp/astra_lean_pool.lock $HOME/.local/bin/leanchecker --fresh ...` (`RC=0`!).
   - Pair with an independent **0-shared-code exact-$\mathbb{Q}$ / `int` Python verification + R5 negative-control mutant suite** passing **`3x -I -B`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, `0` bare `assert`s).
   - Commit cleanly on your new branch inside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w1-math0` (`0` host paths, `0` secrets, `0` `__pycache__`).
4. **Final Deliverable Receipt (`<=35L`):**
   - Write a crisp `<=35L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W1_MATH0_DEC11.md` containing: exact branch & commit SHA, theorem inventory + exact verbatim equations, `#print axioms` (`[]`) & `leanchecker --fresh` receipt, `3x -I` R4/R5 oracle receipt, honest Law-4 novelty (`N0`/`N1`/`N2`) & scope accounting, and SHA-256 checksums of all new files.

# VIBE-OPUS18-SHIP: Complete 3x R4 Receipt + Ship `ShtukaJugendtraumBedrock` to `Foundation-0/math0`

Work efficiently in **<= 20 turns** by chaining independent checks cleanly with `&&`.

## Source Directory
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/shtuka_jugendtraum_bedrock/`
Contains:
- `ShtukaJugendtraumBedrock.lean` (34 pure-`Init` Lean 4.37.1 theorems, already passed `lake build` [687ms], `-DwarningAsError=true`, `leanchecker --fresh`, and axiom audit `⊆ {propext, Classical.choice, Quot.sound}` in `lean_receipt.txt`)
- `Audit.lean`, `lakefile.toml`, `lean-toolchain`
- `verify_shtuka_bedrock.py` (stdlib-only, 0 floats, 0 bare `assert`s; 36/36 mutations rejected)
- `run_r4.sh`
- `SHTUKA_JUGENDTRAUM_REPORT.md` (32.8 KB full analysis across layers S1, S2, S3, T4, T5, minimal 3-leg census, and Q2.2 arithmetic tensor complexity)

## Step 1: Complete `3x R4` Parity Receipt (`verify_shtuka_bedrock.py`)
The previous run hit wall-clock timeout mid-way through `run_r4.sh`.
1. Inside `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/shtuka_jugendtraum_bedrock/`, run `bash run_r4.sh` (or directly run `verify_shtuka_bedrock.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, checking rc=0, 0 stderr bytes, and 3/3 byte-identical stdout SHA-256).
2. Confirm `R4.txt` records all 3 identical SHA-256 hashes, AST lint (0 bare `assert`s, 0 float literals, stdlib-only imports), and 36/36 mutations rejected.
3. Also verify `SHTUKA_JUGENDTRAUM_REPORT.md` has zero `/home/<user>` paths, zero secrets, and note any minor path citation (e.g. `~/.cache/...` in §0) so the PR `README.md` uses clean public/relative references ONLY!

## Step 2: Stage & Open `Foundation-0/math0` PR (`apros 0/0`)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first (mandatory external writing gate).
1. Clone `Foundation-0/math0` into `$HOME/.cache/pr_stage/opus18_math0/` (NEVER `/tmp`). Inspect recent PRs / top-level layout (e.g., `studies/` or `lean/` or existing shtuka/langlands/gln folders in `math0` — match the exact repo convention!).
2. Create branch `feat/shtuka-jugendtraum-bedrock-comparison` from `origin/main`.
3. Add a clean self-contained study folder (e.g., `studies/shtuka_jugendtraum_bedrock/`, matching `math0`'s active convention) containing:
   - `ShtukaJugendtraumBedrock.lean`, `Audit.lean`, `lakefile.toml`, `lean-toolchain`
   - `verify_shtuka_bedrock.py`, `R4.txt`, `lean_receipt.txt`, `SHA256SUMS`
   - `README.md` (in Raz's voice, `apros 0/0` compliant: zero em dashes, zero `@`-mentions, zero internal IDs like `OPUS-18`/`SOP-`/`LPI-`/`Door 5`/`Door 10B`, zero `/home/<user>` paths, zero model/vendor/CLI names). Summarize the exact layer-by-layer bedrock comparison between Scholze's *Jugendtraum* (Dec 2026, Footnote 6) and `constantterm/gln` (`ShtukaCondition` & `ShtukaOf`):
     * Source audit (`ShtukaOf` 7 fields; `unique` is an axiom/field, not derived from `low` + `short`)
     * **Theorem T5:** `pos(A,B)` equals the elementary-divisor exponents of `reesLattice A`, `reesLattice B` (affine-Grassmannian relative positions over $K\llbracket t \rrbracket$; verified on 150 pairs)
     * **Theorem T4:** dominance-order leg fusion `pos(A,C) ≼ pos(A,B) + pos(B,C)` (proved for $n \le 3$, exhaustive over $\mathbb{F}_2$ for $n=4$ across 3.95M triples; naive entrywise sharpening falsified)
     * **Minimal 3-leg census (§3.3):** minimal 3-leg chains have $L^1$-weight 4 and there are **exactly 5** for every $n \ge 2$
     * **Layer S1 (Theorems R1, G):** finite $R$-stable lattice pinning is unique iff $\mathrm{disc}(R) = \pm 1$ (sharp: Eichler level $N$ gives exactly 2 maximal orders at mutual index $N$; minimal counterexamples for dropping Axiom 1 at $n=1$ or Axiom 5 at $n=2$)
     * **Layer S2 Obstruction (Theorem S2-Obs):** `ShtukaCondition` closes with identity ($V_m = V_0 = 0$) vs Scholze Rem. 2.6(a) closing with $F_S^*$; degree balance is provably blind to the twist
     * **Layer S3 Real-Place Obstructions (Theorems S3-a/b/c):** $\mathcal{T} \le \mathbb{R}_{>0}$ sees only $|\cdot|$ killing $j$; any grading normalization either misses every quaternionic slope or forces a quaternionic line on $\mathbb{C}^1$ (impossible, `no_quaternionic_line`); $\mathrm{gr} \to \mathrm{Isoc}_{\mathbb{R}}$ forgets relative position; minimal closing axiom `(Q)` stated conditionally
     * **Honest Q2.2 gap:** no arithmetic tensor-complexity lower bound appears in the `constantterm/gln` sources; the nearest bare inequality is the `algebra` field's additive-level closure (sharp finite form proved, naive max-sharpening refuted)
     * Exact reproducibility commands (`verify_shtuka_bedrock.py` `3x R4` + `lake build` + `leanchecker --fresh`).
4. Inside the staged study directory, run:
   - `3x R4` parity check on `verify_shtuka_bedrock.py` (confirm byte-identical SHA-256)
   - Serialized Lean 4.37.1 verification under `flock "$HOME/.cache/aletheia-pools/lean.lock" bash -c 'lake build && lake env lean -DwarningAsError=true ShtukaJugendtraumBedrock.lean && "$HOME/.local/bin/leanchecker" --fresh ShtukaJugendtraumBedrock && lake env lean Audit.lean'` (or `lake env leanchecker --fresh`; NEVER run `leanchecker --help` or `--version`!). Save fresh output to `lean_receipt.txt` (scrub any `/home/<user>` path if present).
   - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS`.
   - Run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` (`0/0` required!).
   - Check `gh api repos/Foundation-0/math0/code-scanning/default-setup --jq .state 2>/dev/null` (do NOT touch `codeql.yml`).
5. Commit, push `feat/shtuka-jugendtraum-bedrock-comparison`, stage PR body (`verify_apros_gate.py --dupes --strict` `0/0`, ending with `Posted via an automated research workflow on behalf of ahrazzle.`), open PR via `gh pr create -R Foundation-0/math0`, re-fetch LIVE PR body via `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` (`0/0`).
6. Fresh-clone verify in `$HOME/.cache/pr_stage/opus18_math0_fresh/` (`sha256sum -c SHA256SUMS`, `verify_shtuka_bedrock.py`, `git status` clean), then delete BOTH `$HOME/.cache/pr_stage/opus18_math0/` and `$HOME/.cache/pr_stage/opus18_math0_fresh/`.

## Step 3: Write Final Receipt
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/shtuka_jugendtraum_bedrock/OPUS18_MATH0_SHIP_RECEIPT.md` (`<= 35` lines) with:
- Live `Foundation-0/math0` PR URL + branch + commit SHA + file count
- `3x R4` byte-identical SHA-256 + 36/36 mutation rejection count
- `lake build` + `-DwarningAsError=true` + `leanchecker --fresh` `rc=0` + 34 theorem count + axiom audit summary
- `apros 0/0` pass on `README.md`, staged PR body, and live PR body
- Confirmation that both stage dirs were removed cleanly.

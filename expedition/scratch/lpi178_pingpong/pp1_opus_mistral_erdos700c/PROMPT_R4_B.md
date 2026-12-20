You are participating in a live 4-round multi-model mathematical Ping-Pong collaboration on `Foundation-0/math0`.

### Problem Specification — Ping-Pong Combo 1 (`Opus 5.5 ↔ Mistral 5 Flash`): Erdős #700(c) & Consecutive Powerful Triples (Erdős #364)

Target the **hardest unsolved number-theoretic problems** left explicitly open by our freshly verified PRs `Foundation-0/math0#254` (Erdős #364 unequal-gap spacing conjecture) and `Foundation-0/math0#259` (Erdős #700(a) close-triple formula & five-prime minima):

1. **Primary Target — Erdős #700(c):**
   For composite $n$, let $f(n) = \min_{1 < k \le n/2} \gcd(n, \binom{n}{k})$.
   We know $f(n) \le n / P(n)$ where $P(n)$ is the largest prime factor of $n$. Erdős #700(c) asks: **are there infinitely many composite $n$ with $f(n) = n / P(n)$ that are NOT squarefree (or more specifically, characterizing all composite $n$ with $f(n) = n/P(n)$ and resolving whether infinitely many non-squarefree / prime-power-divisible solutions exist, or proving sharp exact structural obstructions on $p^a \parallel n$ via Kummer's carry theorem)?**
   Inspect our freshly shipped `studies/erdos-open-solves-wave4/` (branch `feat/erdos-open-solves-wave4` on `Foundation-0/math0` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_7_erdos_open_wave4/`) and `erdosproblems.com/700` / Onishi's characterisations so we don't duplicate known results — push strictly past Onishi & `#259` into genuinely NEW territory on **#700(c)**!

2. **Secondary Target (if #700(c) hits a provably sharp classical barrier after Round 1–2):**
   **Erdős #364 (Consecutive Powerful Triples) / Sharp Effective Thresholds for Almost-Consecutive Powerful Triples $n, n+1, n+2$**: using our `abc-lean` / Vojta / Pell-conic / $p$-adic valuation machinery, prove a sharp unconditional obstruction (e.g., exact modular/elliptic/Pell exclusion families or sharp effective lower bounds / complete resolution of explicit structured families of consecutive powerful triples $a^2 b^3$, $c^2 d^3$, $e^2 f^3$!).

**Aim high!** If you can settle **Erdős #700(c)** completely (either proving an unconditional infinite family or proving a sharp finite/impossibility classification!) in Pure-`Init` Lean 4.36.0 (or Lean 4.36.0 + Mathlib if needed), that is an instant headline breakthrough. Always keep Law-4 novelty & prior-art accounting 100% honest!


### Shared Ping-Pong State
- Shared working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c`
- Prior round logs:
- Round 1 (claude/claude-opus-5-5): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/ROUND1_A.md`
- Round 2 (vibe/mistral-5-0-flash): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/ROUND2_B.md`
- Round 3 (claude/claude-opus-5-5): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/ROUND3_A.md`
- Target on-disk PR staging directory (NEVER `/tmp`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp1_opus_mistral_erdos700c`
- Target git branch: `feat/pp1-erdos-700c-binomial-gcd`
- Write your round output file to: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/ROUND4_B.md`

### Your Role: Round 4 (Model B — Independent Final Audit, Polish, Verification & Combo Scorecard)
1. Read ALL prior rounds (- Round 1 (claude/claude-opus-5-5): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/ROUND1_A.md`
- Round 2 (vibe/mistral-5-0-flash): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/ROUND2_B.md`
- Round 3 (claude/claude-opus-5-5): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/ROUND3_A.md`) and inspect the staged PR at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp1_opus_mistral_erdos700c` (`branch feat/pp1-erdos-700c-binomial-gcd`) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/PR_BODY.md`.
2. Independently re-verify EVERY SINGLE claim from scratch:
   - Re-compile the Lean 4.36.0 files with `-DwarningAsError=true` into a temp dir outside git (zero `.olean` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp1_opus_mistral_erdos700c`!).
   - Re-run `#print axioms` and `leanchecker -v` (and `--fresh` where feasible) — fix any gap, missed edge case, or prose/hygiene leak cleanly and amend/commit in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp1_opus_mistral_erdos700c` (author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, **DO NOT push or open a PR!**).
   - Re-run the Python verifier in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm byte-identical SHA-256 + 0 floats + 0 bare `assert`.
   - Scan `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp1_opus_mistral_erdos700c` (new study dir) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/PR_BODY.md` for zero leaks (`[REDACTED_SECRET:unix_home_path]`, internal IDs, model/CLI/vendor names, `Co-Authored-By`).
3. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/ROUND4_B.md` (final verification audit report),
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/SUMMARY.md` (`<=25` lines: exact theorem(s) proved, suggested PR title, Lean theorem count, `leanchecker` receipt, SHA-256 hashes, commit SHA, branch name, and what the Ping-Pong combo uniquely unlocked!),
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp1_opus_mistral_erdos700c/COMBO_SCORECARD.json` with keys: `combo`, `problem`, `status` (`PASS`/`PARTIAL`/`OBSTRUCTED`), `rounds_completed`, `branch`, `commit_sha`, `lean_theorems`, `axioms_clean`, `python_r4_clean`, `key_pingpong_unlocks` (list of concrete catches/unlocks across rounds).


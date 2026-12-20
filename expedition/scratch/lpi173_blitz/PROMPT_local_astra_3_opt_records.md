# Local GPT-6.3 Astra (`xhigh`) Frontier Strike #3: New World Records on Open `teorth/optimizationproblems` & Ramsey Multiplicity / Extremal Graph Constants

You are running locally on Linux with full access to Lean 4.36.0 (`lean`, `leanchecker`), Python 3 (`python3 -I -B`), and `git`.

## Mission
We just broke the world records on $K_5$ ($C_{89b}$) and $K_6$ ($C_{89c}$) Ramsey multiplicity (`Foundation-0/math0#206`, beating `teorth/optimizationproblems@4d32733b`) via exact rational blow-up / Cayley / circulant / Schatten-4 certificates!
Now let's break **1–3 BRAND-NEW WORLD RECORDS** (with exact rational Lean 4.36.0 certificates!) on OTHER open constants in `teorth/optimizationproblems` (inspect any local clone of `optimizationproblems` under `$HOME/Projects` or `/tmp`, or check `https://github.com/teorth/optimizationproblems` via `git clone --depth 1` into `/tmp/teorth_opt_ref` — READ-ONLY reference, NEVER push to teorth!):
- Prime targets (avoid duplicating $C_{89b}$/$C_{89c}$ $K_5$/$K_6$, $C_{1a}$, $C_{1b}$, $C_{49a}$, $C_{90a}$, $C_{95a}$, $C_{98a}$, $C_{100a}$ which we already improved!):
  - **Higher Ramsey multiplicity $K_7$ / $K_8$ or asymmetric Ramsey multiplicity ($K_3$ vs $K_4$, $K_3$ vs $K_5$, $K_4$ vs $K_5$, $C_5$ vs $K_4$, etc.)** OR
  - **Turán / Sidorenko / common graphs / edge-chromatic / discrepancy / autocorrelation / Erdős–Szekeres / cap-set / Sidon / Kakeya / Littlewood / Turán-density / pentagon-free / triangle-free chromatic / Ramsey-number lower-bound constants** in `teorth/optimizationproblems`!
  - Pick problems where you can **STRICTLY BEAT the current live benchmark on `teorth/optimizationproblems` `main`** with an **exact rational/integer witness AND a Pure-`Init` Lean 4.36.0 proof** (PLUS if you can prove an exact structural lock/obstruction theorem explaining why the witness wins, even better!).

## Strict Verification & Local PR Staging (DO NOT PUSH!)
1. Verify against the live `teorth/optimizationproblems` benchmark commit SHA so every claimed improvement is 100% honest and strictly beats the live record!
2. Prove the exact rational upper/lower bound(s) in **Pure-`Init` Lean 4.36.0** (`-DwarningAsError=true`, `leanchecker -v` & `--fresh` PASS, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, axioms `⊆ [propext, Classical.choice, Quot.sound]`).
3. Write an independent exact-rational/integer Python oracle (`0` bare `assert`s, `0` floats, positive + negative controls) passing `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`).
4. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for clean external prose (ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs, ZERO model/CLI/vendor names, ZERO `Co-Authored-By`).
5. Clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) to `/tmp/pr_math0_astra_opt_records`, create branch `feat/extremal-optimization-records-wave2`, place under `studies/extremal-optimization-records-wave2/` (ZERO `.olean` files!), commit as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (DO NOT push!).
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_3_opt_records/{PR_BODY.md,HEADLINER_ENTRY.json,FINDINGS.md}` (`FINDINGS.md` <=25L) + also write an optional `TEORTH_PR_DRAFT.md` (strictly for PI review, NEVER submit to teorth!).

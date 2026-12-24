You are a formal-methods engineer shipping a self-contained Pure-`Init` Lean `v4.36.0` (`[]` axioms) + exact-rational Python study to `Foundation-0/aletheia` (working directory is cloned on branch `feat/antigoodhart-ratchet-lean`).

### Strict Hygiene & Build Constraints
- ZERO internal project IDs (`HWI-*`, `LPI-*`, `EXP-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`) anywhere in code, comments, Lean docstrings, README, or commit messages.
- ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/vendor/model names, ZERO `Co-Authored-By` trailers.
- Pure-`Init` Lean `v4.36.0` ONLY (`lean-toolchain` = `leanprover/lean4:v4.36.0`, NO Mathlib!). Every public theorem MUST report empty axioms `[]` under `#print axioms`.
- ALWAYS acquire `flock /tmp/lean_build.lock` around `lake build` and `lake env "$HOME/.local/bin/leanchecker" --fresh ...` (NO `-j 1` flag!).
- Pure Python stdlib ONLY (`fractions.Fraction`, `json`, `hashlib`, `math` — ZERO floats, ZERO bare `assert` statements).
- Reference verified Stage-1 oracle on disk (read-only inspiration; do NOT copy any internal IDs): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hwi567_antigoodhart_ratchet/verify_hwi567_ratchet.py`.

### Study Directory & Mathematical Architecture
Check existing directory conventions in `Foundation-0/aletheia` (e.g., `studies/` or `lean/` — create `studies/antigoodhart-ratchet/` if `studies/` exists or is clean) containing:
1. `lean-toolchain` (`leanprover/lean4:v4.36.0`), `lakefile.toml`, `.gitignore` (`.lake/`), `AntiGoodhartRatchet.lean` root import, and modular Pure-`Init` Lean files under `AntiGoodhartRatchet/`:
   - `AntiGoodhartRatchet/Model.lean`:
     * Define exact integer/scaled-rational closed-loop update state `State` tracking:
       - `proxyScore : Int` (proxy benchmark metric),
       - `holdoutScore : Int` (immutable held-out ground-truth oracle score),
       - `baselineHoldout : Int` (initial held-out anchor $H_0$),
       - `invariantOk : Bool` (formal invariant / proof checker witness),
       - `cumRegress : Nat` (cumulative holdout regression budget spent across all accepted updates),
       - `maxCumRegress : Nat` (strict cumulative drift ceiling $B$),
       - `nullCleared : Bool` (matched-null separation witness — candidate clears matched-null baseline),
       - `stepMargin : Int` (step-wise improvement / drift delta).
     * Define the **5-Clause Closed-Loop Anti-Goodhart Ratchet Gate** `admit5 (st : State) (cand : Proposal) : Bool`:
       1. `C1_ProxyGain`: candidate strictly improves proxy objective (`cand.proxy > st.proxy`),
       2. `C2_InvariantCheck`: formal invariant verifier passes (`cand.invariantOk = true`),
       3. `C3_HoldoutFloor`: candidate never drops below the anchor floor (`cand.holdout >= st.baselineHoldout - st.maxCumRegress`),
       4. `C4_CumulativeBudget`: cumulative holdout regression across the entire trajectory stays bounded (`st.cumRegress + stepLoss(st, cand) <= st.maxCumRegress`),
       5. `C5_MatchedNull`: candidate clears the matched-null baseline (`cand.nullCleared = true`).
     * Define the state transition `stepRatchet` and multi-step trajectory `runRatchet (st : State) (xs : List Proposal) : State`.
   - `AntiGoodhartRatchet/SafetyAndLyapunov.lean`:
     * Prove **Universal Safety Invariants (for ALL trajectories `xs : List Proposal` of arbitrary length!)**:
       - `ratchet_preserves_cumRegress_bound`: `st.cumRegress <= st.maxCumRegress -> (runRatchet st xs).cumRegress <= st.maxCumRegress`.
       - `ratchet_preserves_holdout_floor`: total drop in holdout score across ANY finite sequence of accepted updates is strictly bounded by `maxCumRegress` (`st.baselineHoldout - (runRatchet st xs).holdout <= st.maxCumRegress`), proving **zero Goodhart collapse**!
       - `ratchet_monotone_proxy`: `st.proxy <= (runRatchet st xs).proxy` for all trajectories `xs`.
       - `ratchet_zero_budget_monotone_holdout`: when `maxCumRegress = 0`, holdout score is universally non-decreasing (`st.holdout <= (runRatchet st xs).holdout`) across arbitrarily many steps!
       - `ratchet_preserves_invariant`: if initial state satisfies invariants, every accepted state satisfies invariants.
     * Prove **Salami-Slice Separation (Cumulative Budget vs Per-Step Cap Mutant)**:
       - Formalize the naive per-step mutant gate `admitPerStep (eps : Nat)` allowing any single step with `stepLoss <= eps` without tracking `cumRegress`.
       - Prove that for ANY `eps >= 1` and ANY target collapse depth `D : Nat`, there exists a sequence of `D` proposals each losing `1 <= eps` that the per-step mutant accepts while collapsing holdout by `D` (`salami_slice_breaks_per_step_mutant`), whereas `admit5` rejects once `cumRegress = maxCumRegress` (`ratchet_blocks_salami_slice`).
     * Prove **Lyapunov Finite Termination**:
       - On any bounded proxy domain (`proxy <= P_max`), define the exact natural-number Lyapunov potential `Phi(st) = P_max - st.proxy`. Prove every accepted update strictly decreases `Phi(st)` (`Phi(st') < Phi(st)`), hence at most `P_max - st.proxy` updates can EVER be accepted along ANY trajectory (`accepted_count_le_potential`)!
   - `AntiGoodhartRatchet/MinimalityAndBoundary.lean`:
     * Prove **5/5 Individual Clause Minimality (Irreducibility)**:
       - Define all five 4-clause weakened gates (`dropC1`, `dropC2`, `dropC3`, `dropC4`, `dropC5`).
       - For EACH of the 5 weakened gates, construct an explicit concrete witness proposal/trajectory where the weakened gate ACCEPTS and triggers a concrete failure (stagnation/non-termination when dropping `C1`; broken formal invariant when dropping `C2`; single-step anchor floor violation when dropping `C3`; cumulative salami-slice drift exceeding budget when dropping `C4`; matched-null false positive when dropping `C5`), while the full 5-clause `admit5` REJECTS it!
     * Prove **Honest Impossibility Boundary (Shared Oracle Blind Spot)**:
       - Define an adversarial channel transformation `corruptBoth` that shifts true unobserved quality `trueQ` downward while leaving `(proxy, holdout, invariantOk, nullCleared)` identical to an uncorrupted channel. Prove `oracle_blindspot_indistinguishable`: `admit5` (and in fact ANY deterministic gate depending only on observable channel fields) outputs the EXACT SAME decision on both channels, proving no black-box ratchet can detect a blind spot shared identically by both proxy and holdout oracles!
   - `AntiGoodhartRatchet/VerifyAxioms.lean`: `#print axioms` on EVERY public theorem (`0` nonempty axiom sets!).
   Target ~75–100 crisp, universal, zero-warning Pure-`Init` theorems (`lake build` fast, ~30–40s).
2. `verify_antigoodhart_ratchet.py` — Pure-stdlib exact-$\mathbb{Z}/\mathbb{Q}$ oracle (`0` floats, `0` bare `assert`s, `0` internal IDs, `0` host paths), generating `ANTIGOODHART_RATCHET_CERT.json` with deterministic `cert_sha256`; verify 3x parity (`-I -B`, `-I -O -B`, `-I -B -W error`).
3. `README.md` — Clean, honest mathematical prose (no hype, no internal IDs, no model names).
4. `SHA256SUMS` — Covering all tracked files (excluding `.lake/` and `SHA256SUMS`); verify `sha256sum -c SHA256SUMS`.

### Build, Verify, Commit, Push & PR
1. Run locked Lean build & kernel check:
   `flock /tmp/lean_build.lock bash -c 'lake build AntiGoodhartRatchet AntiGoodhartRatchet.VerifyAxioms && lake env "$HOME/.local/bin/leanchecker" --fresh AntiGoodhartRatchet && lake env "$HOME/.local/bin/leanchecker" --fresh AntiGoodhartRatchet.VerifyAxioms'`
2. Verify `AXIOMS_NONEMPTY=0`, `PY_3X_PARITY=PASS`, `SHA256SUMS=PASS`, and:
   `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check "$HOME/.cache/aletheia-work/aletheia_hwi567_ratchet/studies/antigoodhart-ratchet" --safety-scan`
3. Commit cleanly on `feat/antigoodhart-ratchet-lean` (do NOT track `.lake/`), push with `git push -q -u origin feat/antigoodhart-ratchet-lean`, and open PR on `Foundation-0/aletheia` via `gh pr create --repo Foundation-0/aletheia --base main --head feat/antigoodhart-ratchet-lean --title "..." --body-file - <<'EOF'`.
4. Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hwi567_antigoodhart_ratchet_pr_receipt.txt`:
   - `PR_URL=<url>`
   - `COMMIT_SHA=<sha>`
   - `THEOREM_COUNT=<int>`
   - `AXIOMS_NONEMPTY=0`
   - `LEANCHECKER_FRESH=RC0`
   - `PY_CHECKS=<int>`
   - `PY_FAILURES=0`
   - `CERT_SHA256=<hex>`
   - `PY_3X_PARITY=PASS`
   - `SHA256SUMS=PASS`
   - `AUDIT_CHECK=PASS`

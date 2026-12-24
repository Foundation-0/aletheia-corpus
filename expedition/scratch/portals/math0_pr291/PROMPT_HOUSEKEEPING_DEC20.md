Run concise Aletheia housekeeping and `SOP-8` secret-scrubbed corpus sync in `$HOME/Projects/expedition`:

1. **Update `cartography/MODEL_CAPABILITY_ATLAS.md` (§10 DeepSeek v4.1 Flash section):**
   - Record the measured empirical frontier ceiling (`LPI-193`):
     - **PASS (Sweet Spot):** Forward Pure-`Init` Lean 4.36.0 libraries + exact-`Fraction` verifiers (`math0#289` 135 theorems, `math0#290` 115 theorems, Rung 1 forward 120 theorems + char-2 `perm`/`det`).
     - **FAIL / Ceiling (`rc=124` thinking spiral, 2.3–3.7 MB thinking logs, 0 file edits saved):** Multi-invariant reverse-induction converses in large Lean files (Rung 1 Round-2 `splitCNF` converse) and open combinatorial discovery (`1337isnot1337/solved-conjectures#2074` quadratic-phase rank of `AND_n`, 2× 600s timeouts).
     - Routing takeaway: keep DeepSeek v4.1 Flash (`commandcode` #1 → `opencode-go` #2 → `hermes` #3) on bounded forward formalization & exact verification; route reverse-induction proofs and open discovery to `gpt-6.3-astra`, `vibe/mistral-5-0-flash`, or `claude-opus-5-5`.

2. **Update `cartography/UPSTREAM_PR_QUEUE.md`:**
   - Log as `SHIPPED LIVE`:
     - `https://github.com/google-deepmind/formal-conjectures/pull/10924` (commit `2eee24ab`, Option B `Wikipedia/ModularityConjecture.lean` `qExpansion 1` + `E.LFunction p` `ℚ`-invariance fix; preserves CLA-verified `Co-authored-by:` for `#5519` `@Deicyde` and `#10567` `@Diuven`).
     - `https://github.com/Foundation-0/math0/pull/295` (commit `72f074a8`, stacked on `#294`, `HasseWeilZeros` 10 thms + `HasseWeilRealAxis` 16 thms = 26 `leanchecker -v`-verified theorems, `52/52` axioms clean).
     - `https://github.com/Foundation-0/math0/pull/296` (commit `16775ee3`, stacked on `#295`, `HasseWeilGlobalParity` 14 `leanchecker -v`-verified theorems on the 1,378-module core, `66/66` axioms clean).
   - Log `yuj1r0/murph-conjecture` (`@7d49fdd`) as `NO_PR_FILED` (`LEAN_DEF_GAP` author-disclosed + TeX $\Psi_B$ = `GENUINE_OPEN_CONJECTURE`).

3. **Append concise verified entries to `verification/AUDIT_LOG.md`:**
   - `google-deepmind/formal-conjectures#10924` (shipped `2eee24ab`, `cla/google: SUCCESS` verified on both prior PRs, `Author`/`Commit` `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`).
   - `Foundation-0/math0#295` (`72f074a8`, 26 new theorems, 10,316 jobs, 52/52 axioms, `leanchecker -v` RC=0) & `Foundation-0/math0#296` (`16775ee3`, 14 new theorems, 66/66 axioms, `leanchecker -v` RC=0).
   - `yuj1r0` portal audit (`murph-conjecture` `@7d49fdd` compiled Lean 4.19.0 `MurphAudit.lean` `[propext, Quot.sound]`, `GENUINE_OPEN_CONJECTURE`; `claude-conjecture-01` vacuous; `tractacus5152` verified `binary_pinsker`/`maxEnt_iff_twoFlip_neutral`).
   - Rung 1 Round-2 blinded cross-family audit (`RECEIPT_RUNG1_R2_AUDIT.md`, `VERDICT=FAIL` on 4 completeness gaps despite 137/137 clean Lean theorems → closure upgrade dispatched).

4. **Check `SOP-8` (`aletheia-corpus` sync):**
   - Check the existing compiler script in `$HOME/Projects/expedition` (e.g. `scripts/` or `publish/aletheia-corpus`) and run a clean secret-scrubbed verify/compile check (`3x -I --verify-only`, `SECRET_SCRUB_RECEIPT.json` `0` secrets). Do NOT force-push or break open PRs; if local compile+verify passes cleanly, note whether a push is ready in the receipt.

5. **Write concise receipt (`<=25` lines) to:**
   `$HOME/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_HOUSEKEEPING_DEC20.md`.

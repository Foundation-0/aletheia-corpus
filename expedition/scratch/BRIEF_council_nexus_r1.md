# Mission: `council-nexus-r1` — Blinded External R1 Audit of `EXP-ALETHEIA-NUMERIC-NEXUS` (`studies/aletheia_numeric_nexus/`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Lean ONLY (`K-06`):** Do NOT touch local GPU or load multi-GB models.
- **External CLI Routing (`SOP-11`, `H4` ZERO Claude):**
  - Run blinded external audit via **`commandcode` (`deepseek-v4-pro`, `$0` credits, 0 Claude)** using `scripts/ext_worker_run.py` (fail-closed `rc=2`).
  - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI/internal-worker names inside the prompt passed to the external CLI or snapshot files!
  - **Snapshot Hygiene:** Stage 1 isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/aletheia_nexus_r1_audit/`, verify `POST_RO_SNAP_PARITY_RC=0`, delete snapshot + `rmdir` post-verdict (`SNAP_GONE=1`, `PYCACHE=0`).

## Audit Verification Checklist
1. **Deterministic Host Parity Checks:**
   - Cold `lake build -R`, `-DwarningAsError`, `VerifyAxioms`, & `leanchecker --fresh RC=0` on all **`116` public Pure-`Init` Lean 4.36.0 theorems** (`packages=[]`, `14 [] / 16 [propext] / 86 [propext,Quot.sound]`, `0` `Classical.choice`/sorry/ofReduceBool).
   - `3x -I -B` bit-identical (`oracle.py`, `nexus_miner.py`, `test_nexus.py`, `16/16` R5, `0` float/Div/assert in exact-$\mathbb{Q}$ oracle).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` (`45/45` default + check `--guards` if applicable).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/aletheia_numeric_nexus --safety-scan --lean-audit --include-host-hygiene` (exit 0, `12/12` SHAs).
2. **External CLI (`commandcode/deepseek-v4-pro`) Adversarial Critique:**
   - Aggressively check:
     - **H1:** Exactness of `(p,q)` variational/Hölder Lean proof + `2*alpha_Sigma - beta_w = 1`, AND whether the `189`-cell R05 regression (`INT4_g64` slope `0.2521`, `r=0.7316`, `p=0.0010`) actually reads real R05 disk JSONs with ZERO cherry-picking or synthetic hardcoding!
     - **H2:** Exactness of the `31B` `L15..L55` `isCoherentEmergence` analysis (`lmax +1.54..+6.56%`, `val 5->10/30`, `4/4` separation) against real disk telemetry!
     - **H3:** Exactness of the all-$k$ Thue-Morse `(-1)^k k! 2^(k(k-1)/2)` Lean proof (verify genuine inductive proof for arbitrary `k : Nat`, not finite unrolling!).
     - **H4:** Fairness of the `3/3` `FALSIFIED_NUMEROLOGY` matched-null controls (`582/1000` etc.) and `16/16` R5 falsification controls (zero self-throws).
3. **Deliverables:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_ALETHEIA_NEXUS_R1.md` (`audit-check 0`, zero host paths).
   - Append concise audit row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Clean up snapshot (`SNAP_GONE=1`).
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, `PASS`/`FAIL`, `P0|P1|P2`, report path + SHA-256) + `swarm_wait(since=<head>)` in the same final turn!

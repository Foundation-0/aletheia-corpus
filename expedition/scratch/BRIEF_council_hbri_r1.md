# Brief: `council-hbri-r1` — Blinded Multi-Arch Tier-P1 Adversarial Audit of `HBRI` Fundamental Generator & Stage-1 Probe (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (keep context `<300K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, `H4` ZERO Claude!).

## Target Under Audit
- `$HOME/Projects/expedition/scratch/PORTAL_PLATOS_KEY_REPORT.md` (`sha256:c4788e9c97dbcdc2183aad42cf6d21baa4fe73273722ff456561811e7c58a61d`)
- `$HOME/Projects/expedition/scratch/platos_key_probe/verify_platos_key_generator.py` (`c4f08633`)
- `$HOME/Projects/expedition/scratch/platos_key_probe/STAGE1_RECEIPT.md` (`213158b2`)
- `$HOME/Projects/expedition/scratch/CARDS_PORTAL_PLATOS_KEY.json` (`8438d08b`)
- **DO NOT MODIFY** any target files. Read-only audit + host `$0` re-verification only.

## Mandatory Execution (`SOP-11` + `H4` + Clean-Prompt/Snapshot)
1. **Host Independent Verification (`$0`, CPU-Only):**
   - Verify exact SHA-256 hashes of all target files above.
   - Re-run `verify_platos_key_generator.py` **`5x -I`** (`3x -I -B`, `-I -O -B`, `-I -B -W error`) verifying bit-exact output SHA-256 (`4963a91e...`), `8/8` gates, `10/10` R5 controls, `0` floats/divisions/bare `assert`s!
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/platos_key_probe --safety-scan`.
2. **Blinded Multi-Arch External CLI Panel (`H4` 0-Claude, Tier-P1 Pareto):**
   - Stage clean read-only snapshot at `$HOME/.cache/aletheia-snaps/hbri_r1_audit/` containing `PORTAL_PLATOS_KEY_REPORT.md`, `verify_platos_key_generator.py`, `STAGE1_RECEIPT.md`, and `CARDS_PORTAL_PLATOS_KEY.json` (ZERO model/vendor/tier/CLI names or prior verdicts in snapshot or prompts!).
   - Dispatch 2 independent non-Claude CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
     1. `hermes` (`deepseek/deepseek-v4.1-flash-1017`)
     2. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Adversarial audit focus (`Laws 3, 4, 5`):
     - **Zero-Smuggling / Non-Tautology Audit:** Does `HBRI` ($T_{\text{HBRI}} = P_{\text{read},B}\Sigma_{B,r}^{1/2}U^\star V^{\star\top}\Sigma_{G,r}^{-1/2}P_G^\top$) genuinely unify Plato's Key & Ladybug CSR with non-trivial exact witnesses (no circular construction, no rigged synthetic matrices where the comparison is tautological, genuine `s_PK = 2 > 98/625`, pos-0 spike `50/313`, `mKNN`/`PCA-3` `0/120` vs `120/120`, `18x` Zipf skew `5/8` vs `1`, holonomy `8/145 > 0` vs `0`, and `T5` walls `1/2`)?
     - **Code & R5 Oracle Integrity:** Verify zero float leaks, zero `/` division leaks, domain-valid R5 negative controls (no self-throws/early masks), exact `Fraction` linear algebra soundness.
     - **Honest Novelty (`N0/N1/N2`) & Stage-2 Readiness:** Check prior-art honesty (Hankel/CCA/Procrustes/balanced-truncation/spectral whitening vs novel unification of dense cross-model keys + sparse CSR entity graphs + zero-donor 1-slot placeholder bus for quantized LLMs).
   - Clean up snapshot post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, confirm `SNAP_GONE=1`).
3. **Report & Final Turn (`SOP-17`):**
   - Write `$HOME/Projects/expedition/verification/reports/AUDIT_HBRI_STAGE1_R1_DEC05.md`, `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HBRI_R1_CRITIQUES.md`, and append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on the report.
   - Post `<=8L / <=1,500 B` `[done]` verdict (`PASS` / `REVISE_STAGE1`, `P0|P1|P2` counts, report path + SHA-256, `SNAP_GONE=1`) + `swarm_wait`.

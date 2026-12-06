# Brief: council-sili-eka1-r2

Role: Blinded multi-arch external-CLI council router (`SOP-11`) running Round-2 adversarial verification on `Moissanite-Labs/sili-vertical` local branch `feat/eka1-a3-mla @ c680bacc` before public push to `main` (`$0` push).

## Mandatory Profiles & Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
- Enforce **H4 (0 Claude)** — run 2 independent non-Claude external CLI architectures via `scripts/ext_worker_run.py` (Tier-P1: `hermes` + `vibe`).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside the blinded prompt sent to external auditors!
- Snapshot the `feat/eka1-a3-mla @ c680bacc` working tree (and diff vs `6cc10d20`) + `$HOME/Projects/expedition/scratch/SILI_EKA1_R2_CLOSURE_RECEIPT.md` into `$HOME/.cache/aletheia-snaps/sili_eka1_r2_audit/` (remove snapshot cleanly after verdict).

## Audit Scope
Verify ALL 4 P1 + 7 P2 closures from `AUDIT_SILI_EKA1_INTEGRATION_R1_DEC05.md` (`96c6eb52`) AND perform a fresh adversarial hunt for any new regressions, vacuous tests, C11 UB, CUDA/SASS regressions, Lean axiom/vacuity escapes, strict-JSON gaps, or public-repo hygiene leaks:
1. `P1-1`: `v5_hf_packer` <-> `eka1_adapter` E2E MLA / placement / `codec_histogram` / `HEADER_ABI_CONTRACT` / inspected router dtype + real mock E2E test (`packer_e2e=True`).
2. `P1-2`: `Slqw5ArchiveLoader` fail-closed `mla_ext` validation.
3. `P1-3`: Standalone strict JSON (`object_pairs_hook`, finite floats, underflow/overflow, type-strict ints).
4. `P1-4`: MLA `n_global_attn_layers > 0` enforced across C11, Python, and Lean Theorem 18 (`18/18 []`, `leanchecker --fresh RC=0`).
5. `P2-1..7`: `n_global+n_ssm<=num_layers`, strict `u32`/`rope_theta`, unified `codecs_ref MXFP8_G32`, in-place interleaved RoPE (`R(0)=I`), `write_slqw5_eka1` dtype guard, dropped `D4_4D4STAR gcd=64`, `prefetched_raw` + JSON underflow + `v5_neg=106`.
6. Public repo hygiene: `0` internal IDs (`Track *`/`EXP-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#6xxx`), `0` host paths, `0` secrets, `ELF=0`/`DOT_LAKE=0`/`PYCACHE=0`/`WEIGHTS=0`, Apache-2.0 clean.
7. Independently confirm local test commands (`make test-cpu`, Python `-I -B`/`-O`/`-W error`, `leanchecker --fresh`, `audit-check --safety-scan`).

## Deliverable
- Write full blinded audit report to: `$HOME/Projects/expedition/verification/reports/AUDIT_SILI_EKA1_R2_DEC05.md`
- Append verdict record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/sili_eka1_r2_audit/` post-verdict.
- Emit exact `P0 | P1 | P2` counts and explicit verdict: `CLEAR_FOR_PUBLIC_PUSH` or `FIX_REQUIRED`.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, `P0|P1|P2`, exact verdict) + `swarm_wait`.

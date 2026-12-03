# External Clean-Room Audit Report: `AUDIT-193R2` on Frozen `Track S93` R2 (`track-s93-openai-omega94-vs-vpvnp-forensics/`)

- **Report ID:** `AUDIT-193R2-GPT6`
- **Date (UTC):** `2026-11-25T09:26Z`
- **Auditor Provenance:** OpenAI **GPT-6 Luna** (`opencode-go/gpt-6-luna` via `opencode v2.4.1`, strictly read-only, zero model/harness identity in prompt)
- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s93-openai-omega94-vs-vpvnp-forensics/` (`8` frozen files; `3/8` Lean companion files untouched + `5/8` R2 updates)
- **Verdict:** **`VERIFIED, with a security-hardening caveat`** (`8/8` manifest exact; `18/18` live Lean 4.36.0; `599/599` leaves -> `1,797/1,797` SEC/FR0/FR1 rejections; `15/15 ×3` `-I` replay; caveat: 7-var denylist env scrub passes `LEAN_SRC_PATH`/`LD_LIBRARY_PATH`/`LD_PRELOAD` through, plus minor Thm 10 Lean docstring integer-division prose)
- **Directory Hygiene Post-Run:** Exact `8` files unchanged, `0` `__pycache__`, `0` `/tmp` scratch

---

## Verdict: **VERIFIED, with a security-hardening caveat**

The frozen artifacts, live Lean proof check, replay tests, mutation sweep, and DoS probes passed. I found one verifier-isolation gap and one misleading Lean docstring detail; neither falsifies the checked theorem statements or the report’s Theorem 10 table entry.

### Verified

- **Manifest:** Exactly eight files remained. All SHA-256 hashes matched the supplied pins; line counts and modes matched `REPORT.md:224-232`. The certificate is `0o600`; the other seven files are `0o644`. `REPORT.md`’s full hash is `a33d8ec8335cd9680c88fbbd51396af55b9a73f1e4a3feb2cd0d7664437bb34b`.
- **Lean 4.36.0:** Live `--check --json` succeeded: **18/18** theorems, 18 axiom receipts, **0 `sorryAx`**, **0 `Classical.choice`**, **0 warnings**, and **0 stderr bytes**. The footprint is 2 no-axiom theorems, 1 `[propext]`, and 15 `[propext, Quot.sound]`, matching `REPORT.md:183-204`.
- **Statement parity:** All 18 theorem names match the report table in order. The checked payload/report values match, including Jensen gap **`5/672`**, ParitySmol `k=8` **`2,815,827,300`**, and the honest `False` values for `t14_dual_kernel_nanoda` and `all_three_v23_gates_pass` (`REPORT.md:64, 169, 196-204`).
- **Mutation closure:** Mutated and re-signed all **599 payload leaves** across SEC, FR0, and FR1: **1,797 rejection checks, 0 bypasses, 0 unexpected exceptions**. The verifier’s final canonical payload pin is at `verify_s93_omega94_vpvnp.py:932-936`.
- **DoS and aliasing:** 256-character rational input was accepted; 257/5,000-character rationals and oversized JSON integers were rejected with typed errors. Oversized direct integers in FR0/FR1 returned `INT_BIT_LIMIT`; a 5,000-digit CLI path returned `IO_STAT_ERROR`, not `ValueError`. Repeated build/verify calls returned fresh objects; global provenance tables were immutable (`s93_omega94_vpvnp_oracle.py:56-58, 839-855`).
- **Replay:** `--standalone | cmp -s` passed. Each requested Python mode (`-I -B`, `-I -O -B`, `-I -B -W error`) passed **15/15 tests**.
- **Read-only state:** Final inventory still contains only the original eight files; no repository files or extra directories were created.

### Partial / fragile findings

1. **Lean subprocess environment is not fully scrubbed.** The verifier removes only the seven listed Lean/Elan keys (`verify_s93_omega94_vpvnp.py:73-81, 444-452`). Under a live poisoned environment, those seven were absent from both child environments, but **`LEAN_SRC_PATH`, `LD_LIBRARY_PATH`, and `LD_PRELOAD` were passed through**. A benign preload confirmed the live compiler still ran; this establishes pass-through, not exploitation. This makes the Lean check environment-dependent and less hermetic than a full environment scrub. `REPORT.md:211` accurately describes a *7-variable* scrub, but the broader trust boundary remains fragile.

2. **Theorem 10 prose needs care.** The report table’s cleared proposition, `8*P < 9*P`, matches the actual Lean theorem (`REPORT.md:196`; `OmegaNineFourthsAndSpectrum.lean:223-227`). However, the Lean docstring describes `4 * P < 9 * (P / 2)` as equivalent (`OmegaNineFourthsAndSpectrum.lean:219-222`). Since `P` is an `Int`, Lean’s `/ 2` is integer division; that expression is not equivalent for odd `P`. The formal theorem itself proves the stated cleared inequality—the caveat is the docstring’s division wording.

**No overall falsification found.**

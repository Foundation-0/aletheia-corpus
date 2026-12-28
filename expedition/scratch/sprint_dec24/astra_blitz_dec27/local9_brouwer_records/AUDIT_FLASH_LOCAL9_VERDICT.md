# Blinded Pre-PR Adversarial Verification Audit — `A(37..43, 8, 7)` (local9_brouwer_records)

- **Auditor role:** independent adversarial verifier (blinded pre-PR audit)
- **Source deliverable (read-only, never modified):** `scratch/sprint_dec24/astra_blitz_dec27/local9_brouwer_records/deliverable/`
- **Audit workspace:** `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local9_brouwer7/` (copy; removed after audit)
- **Target PR:** `Foundation-0/math0` @ `studies/constant-weight-code-records-w7/`
- **Audit date:** 2026-12-27 (UTC)

## Check 1 — Integrity & Hygiene: PASS

- `sha256sum -c SHA256SUMS`: **32/32 OK** on the source and **32/32 OK** on the audit copy (exit 0 both).
- Build/hygiene artifacts in deliverable: **0** `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`.
- Host paths: **0** occurrences of `/home/` anywhere in the package.
- Secrets: **0** matches for password/secret/api-key/token/bearer/AKIA/private-key patterns.
- Internal tracking tags: **0** matches for `LPI-`, `SOP-`, `LOCAL9`, `sprint_dec24`, `aletheia`.
- Model/vendor/CLI names: **0** matches (claude/anthropic/openai/gpt/mistral/vibe/cursor/copilot/gemini/llama/deepseek/codex).

## Check 2 — Lean 4.37.1 Fresh Build + Kernel Check: PASS

- Fresh `lake build --wfail` in the temp copy (Lean 4.37.1, `lean-toolchain` pinned): **exit 0**, build completed successfully.
- `Records.lean` imports **`Init` only** (single `import Init` at line 1); **0** `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`Mathlib`.
- `#print axioms` on all seven theorems `Records.A37_8_7` … `Records.A43_8_7` (and on `Packing.selection/count/runJoin/sound`): every one reports **"does not depend on any axioms"**.
- `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v Records` (invoked only in the safe `--fresh` form, under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`): **exit 0** ("replaying Records with --fresh").

## Check 3 — 3-Mode Python Determinism & AST Audit: PASS

- Both independent verifiers (`scripts/masks.py`, `scripts/coordinates.py`) run under `-I -B`, `-I -O -B`, `-I -B -W error`: all exit 0.
- All six stdout captures are **byte-identical** (single md5 `facd80249ffb490c72a9d7ba917a145c` across modes and across oracles) and match `data/distances.txt` exactly; total **9,847,111** pairs.
- `scripts/seal.py` (regenerates Lean declarations in memory and compares): exit 0, "Lean data and checks match the binary files". `scripts/reject.py`: exit 0, "36 malformed inputs rejected".
- AST audit: core exact verifiers `masks.py` (imports: itertools, pathlib, re) and `coordinates.py` (math, os) are **stdlib-only**, **0** bare `assert`, **0** float literals. `seal.py`/`reject.py` also stdlib-only, 0 asserts. (Note: `control.py`/`quantize.py` import numpy and contain float literals, but these are statistical-analysis scripts, not exact verifiers — outside the core-verifier scope of this check.)

## Check 4 — Independent Mathematical & Codeword Spot-Check: PASS

- Wrote a **from-scratch verifier** (zero code reused; frozenset symmetric-difference distance — algorithmically distinct from both delivered oracles' int-XOR-bitcount and sorted-list-merge).
- All 7 code files verified: exact length n, exact constant weight 7 on every word, exact distinctness, exact cardinality (924 / 1099 / 1308 / 1561 / 1861 / 2181 / 2297).
- **All 9,847,111 unordered pairs** checked across the 7 codes: minimum pairwise Hamming distance is **exactly 8** in every code (no pair below 8). Per-code d=8 pair counts (56529, 74830, 99387, 132783, 177559, 228710, 241800) independently reproduce the delivered histograms.
- Gains over Brouwer priors independently recomputed: +6, +19, +42, +49, +10, +72, +47 — all positive.
- **Tamper-rejection test: 4/4 detected** — 1→0 flip (weight broken), 0→1 flip (weight broken), within-word bit swap (weight kept but min distance drops to 6 < 8), duplicate injection (distinctness broken).

## Check 5 — Claim-to-Theorem & Scope Honesty Audit: PASS

- All 7 theorem names exist in `lean/Records.lean`: `Records.A37_8_7` (line 469), `A38_8_7` (731), `A39_8_7` (1013), `A40_8_7` (1397), `A41_8_7` (1803), `A42_8_7` (2237), `A43_8_7` (2693) — matching the FINDINGS.md table exactly.
- Each theorem states `prior < new ∧ Witness n new code` with priors **918, 1080, 1266, 1512, 1851, 2109, 2250** and new bounds **924, 1099, 1308, 1561, 1861, 2181, 2297** — matching `data/prior.json` (Brouwer table snapshot, sha256-recorded) and the code files.
- Scope honesty confirmed: README titles the work "Seven lower bounds"; FINDINGS.md uses a "New lower" column, lists printed **upper** bounds (1776…3526) strictly above every new lower bound, states "The table still leaves room above every construction" and "The certificates establish existence." Optimality remaining open is clearly and honestly conveyed.

## Check 6 — External Prose Gate (apros): PASS

- `python3 -I -B scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, `REPORT.md`: **all three exit 0**, each "PASS … 0 failure(s), 0 warning(s)".

## Check 7 — Target PR Repo Readiness: PASS

- File count: **33 files total** = 32 listed in `SHA256SUMS` + `SHA256SUMS` itself (source and copy identical).
- Permissions clean: 644 on all data/code/docs, 755 only on the two shell scripts (`verify.sh`, `replay.sh`); **0** world-writable, **0** setuid.
- Collision check in `Foundation-0/math0` under `studies/`: GitHub API `contents/studies/constant-weight-code-records-w7` returns **404**; full studies listing (147 entries) shows no same-name or near-name directory (nearest matches — `qldpc-weight6-frontier-w2`, `jdpru-epistemic-weighting-audit`, `rational-abc-cutoff-constant` — are unrelated). Seven local clones also confirmed negative.

## Post-Audit Hygiene

- Source `SHA256SUMS` re-verified after all checks: **32/32 OK, exit 0**, 33 files, untouched.
- Audit workspace `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local9_brouwer7/` **removed completely**; temporary verifier scripts in `/tmp` also removed.

## Observations (non-blocking)

1. `scripts/control.py` and `scripts/quantize.py` require NumPy and use float literals; they are numerical-experiment scripts, not exact verifiers, and the README discloses this ("Only the following commands need NumPy"). The exact verification path (masks/coordinates/seal/reject + Lean kernel) is stdlib-only / axiom-free.
2. The Brouwer prior comparison is dated (snapshot 2026-12-27, digest recorded in `data/prior.json`); FINDINGS.md discloses this dating explicitly. `prior.py --live` exists for re-checking against the live table.

**VERDICT: PASS (7/7)**

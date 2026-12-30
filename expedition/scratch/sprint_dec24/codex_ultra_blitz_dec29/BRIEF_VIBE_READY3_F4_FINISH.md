# Finish & Certify READY-3 Extended F4 Hermitian Grassl Sweep (3,490 cells, n<=256, k<=20)

## Working Directory & Active State
- Workdir: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve`
- `f4_sweep_full.py` (`3490` Grassl cells) was already at `3250/3490` when the previous worker hit deadline.
- `f4_math_audit.py` + `f4_math_audit_out.json` already ran; `f4_lemma_targeted_audit.py` hit `AUDIT_FAILURE: no non-extendable odd-d code found` (check WHY — fix the test generator so it tests genuine non-extendable odd-$d$ $\mathbb{F}_4$ codes!).

## Mission (Zero-Float Exact Farkas Verification + Adversarial Audit + Final Report)
1. **Wait for / Inspect `f4_sweep_full.py` Output:**
   - Check if `f4_sweep_full.py` has finished (if still running briefly, wait up to 120s for completion; if hung, cleanly terminate and inspect partial results or finish remaining cells cleanly with `<=4` workers).
   - Inspect all candidate hits across the full `3,490`-cell grid (`n <= 256, k <= 20`).
2. **Exact Zero-Float (`int` / `Fraction`) Certification of Every Hit:**
   - For EVERY candidate cell where the LP beats Grassl's `d_UB`, run a standalone zero-float exact rational/integer Farkas dual verifier (checking exact Krawtchouk matrix entries, dual positivity, and strict negative objective `obj < 0`) under 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s).
   - Also test higher-order `m=3, 4` Hermitian cuts on the best near-miss cells if fast.
3. **Honest Mathematical License & Adversarial Zero-False-Exclusion Audit:**
   - Fix `f4_lemma_targeted_audit.py` and verify explicitly whether the Hermitian weight-parity cut is: (a) unconditional for all linear `[n, k, d]_4` codes, OR (b) strictly conditional on an explicit extension/divisibility license (e.g., even-weight / Hermitian-extendable codes)! Test against genuine known linear `[n, k, d]_4` codes (including non-even-weight / non-extendable odd-$d$ codes!) and report zero-false-exclusion results honestly!
   - NEVER overclaim an extension-licensed bound as an unconditional Grassl improvement; tag every hit explicitly (`UNCONDITIONAL` vs `EXTENSION_LICENSED` with exact theorem hypothesis!).
4. **Outputs (Ready for 00:01Z ASTRA-2 & Pure-Init Lean):**
   - Save certified hits JSON to `f4_hermitian_full_hits.json` and write concise structured summary `READY3_F4_EXTENDED_REPORT.md` (exact table of all certified hits, license status, adversarial audit pass/fail, 3x R4 hashes, and exact SHA-256 of JSON outputs).

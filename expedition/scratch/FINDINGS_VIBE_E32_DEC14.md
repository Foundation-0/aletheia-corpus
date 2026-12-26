# FINDINGS — `VIBE-E32` Blinded RO Audit (`aska-physical/optifab#38`)

- **Verdict:** **`PASS_WITH_NITS`** (**`0` blockers**, **`0` majors**, **`4` minors** [`3` blinded + `1` mech], **`6` info** [`4` blinded + `2` mech]).
- **Live PR & CI Check:** `aska-physical/optifab#38` (`c3c98603a548911a90bd30cbec062bb3615d3621`, `OPEN`, `MERGEABLE`, `19` files / `+37,802 -0` / `869,246 B`, `19/19` git-blob-SHA exact, **12/12 CI GREEN**).
- **Offline 5-Way Parity (`117.64 MiB` peak child RSS `<250 MiB`):** `16/16` `SHA256SUMS` OK; Python (`-I -B`, `-I -O -B`, `-I -B -W error`) == C11 `-O3` == C11 ASan/UBSan byte-identical (`1,602 B`, `27L`, `0 B` stderr, `0` warnings/ASan findings); stdout SHA-256 `0269b9d935d464007e6eaea2c4fa1acbd4b7c407c5fec0d9a4f359d2b673c322`; `VERIFICATION_SHA256` `c1ee51cf7db05fc308c999a5eaf36a68677fa8a535f2363c27ebc01cf9a19099`.
- **Mutations & Guards (`5/5` runs, `0 B` stderr):** `28/28` Python + `10/10` API guards across 3x `-I`; `28/28` Python + `28/28` C11 + `10/10` guards on C11 `-O3` (`46.8s`) and C11 ASan/UBSan (`298.5s`).
- **Lean 4.36.0 Static Audit:** Pure `Init` (`packages: []`); `339/339` public theorems (`208` `Arith` + `46` `Biruni` + `85` `Sylvester`), `0` axioms `[]`, `0` `sorry`/`admit`/`axiom`/`native_decide`/`Classical.choice`/`ofReduceBool`/`unsafe`.
- **Hygiene & AST Audit:** `WEIGHTS=0`, `WC_PRIV=0`, `0` bare `assert`s (`ast.Assert == 0`), stdlib-only Python, `0` secrets, `0` `/home/<user>` paths, `0` internal IDs, `0` AI model names across PR `#38` diff/body & all `17` added study files.
- **Blinded Reviewer (`vibe 3.2.1` / `mistral-large-4-0`, RO, `VIBE_RC=0`):** `PASS_WITH_NITS` (`0` blockers, `0` majors, `3` minors, `5` info; `1m55s`, `21` steps, `2,154,403` tok [`1,969,152` cached], `$0.00`, `0` bash/write executed).
- **Non-Blocking Minors (`M1`–`M4`):**
  - `M1` (mech): `README.md:15` & PR body say `10^{-12} ||H||_F`, while `morse_biruni_cert.py:845-846,913-914` uses `1e-12 * max(||H||_2, 1.0)` (`0` per-case discrepancy change: `7/15` pose, `14/60` null under both).
  - `M2` (blinded+mech): `check.sh:90-98` status labels inverted (`--fast` runs O3 mutations yet logs `C11_ASAN_AND_O3_MUTATIONS PASS`; full mode runs ASan mutations yet logs `C11_ASAN_PARITY PASS`).
  - `M3` (blinded+mech): `.github/workflows/verify.yml:42` passes `--no-lean --fast`, so Lean build / `#print axioms` / `leanchecker --fresh` run locally rather than in CI.
  - `M4` (blinded+mech): `python/test_mutations.py:62,67` & `185,192` duplicate `# 4.` and `# 21.` comment numbers (`28` distinct mutants built).
- **Cleanup & Integrity:** `$HOME/.cache/aletheia-snaps/optifab_38_audit/` & `/tmp` scratch purged (sibling `funi_schur_audit` untouched); `optifab-biruni-morse` untouched (`git status` clean, `HEAD=c3c98603...`).
- **Full Report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/VIBE_E32_OPTIFAB_38_DEC14.md`

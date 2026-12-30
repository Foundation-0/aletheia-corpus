# Physics0 Opus-03 PR Receipt

Study: reflection-cone many-body continuum bounds (Reflection-Cone Many-Body Bounds & 8th-Order Entropy / Charged Area).
Shipped to `Foundation-0/physics0` under `studies/reflection-cone-manybody-continuum-bounds/`.
Date: 2026-12-29. Verified and shipped by an independent session (zero shared code with the original author).

## Live PR

- URL: https://github.com/Foundation-0/physics0/pull/30
- Number: 30, state: OPEN
- Base: `main`; Head: `feat/reflection-cone-manybody-continuum-bounds`
- headRefOid: `5a28f8699b14398a78321febb5bf689f7fa2b0a8` (matches local commit HEAD)
- Title: "Add reflection-cone many-body continuum bounds study with exact certificates"
- Live body re-fetched via `gh pr view` and re-gated: PASS 0/0. Disclosure line present exactly once.
- Live body matches the staged `opus03_PR_BODY.md` byte-for-byte except a trailing newline GitHub appends.

## Commit

- SHA: `5a28f8699b14398a78321febb5bf689f7fa2b0a8`
- 14 files changed, all under `studies/reflection-cone-manybody-continuum-bounds/`:
  ManyBodyContinuumBounds.lean, R4.txt, README.md, REPORT.md, SHA256SUMS,
  cert_calibration_4x4.json, cert_hubbard_q4.json, cert_j1j2_4x6.json, cert_square_4x6.json,
  lakefile.toml, lean-toolchain, lean_receipt.txt, run_r4.py, verify_exact.py

## Lean 4.37.1 receipt (independent re-run this session)

- Toolchain: `leanprover/lean4:v4.37.1`; `import Init` only (line 1).
- Forbidden tokens (sorry/admit/axiom/native_decide/unsafe): 0.
- Guarded command (host_resource_guard.py, pool lean, min-mem-gib 10, timeout 900):
  `lake build && lake env leanchecker --fresh ManyBodyContinuumBounds`
- Result: `lake build` rc=0 (5 jobs); `leanchecker --fresh` rc=0.
  The lean pool was contended by other concurrent sessions; the guarded run succeeded on retry
  attempt 22 after earlier attempts were refused (competing process / pool full / RAM < 10 GiB).
- Theorem count: 31 (exact, via `#print axioms` on each). The prior lean_receipt.txt said 29; that
  undercounted by missing the two same-line `@[simp]` theorems total_nil and total_cons. Corrected to 31
  in the staged README/REPORT/lean_receipt.
- Axioms: every one of the 31 theorems depends on exactly [propext, Classical.choice, Quot.sound].
- File SHA-256: `144fa4d5394d9a7054744db0a000aa395297571d914181b4dcf6b4c6da4bcbb6` (unchanged).

## 3x R4 receipt (independent re-run this session)

- Runner: `run_r4.py` under `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`.
- Modes: `-I -B`, `-I -O -B`, `-I -B -W error`. All rc=0, empty stderr.
- Byte parity 3/3 PASS; stdout sha256 `38bd5571c1d36c630ee367d17bfc47692f81f1cae49cc188387f5797757e1a4f`,
  1836 bytes, identical across all three modes and matching the recorded `R4.txt`.
- Independent direct run of the verifier (`-I -B`): rc=0, stderr 0 bytes, output byte-identical to the
  JSON body recorded in `R4.txt` (diff empty).
- `sha256sum -c SHA256SUMS`: all entries OK, including the regenerated `R4.txt`
  (`80736645017ce2483e55bb24f79e74b81a53a2ad920b7a0482e26b87f20ece59`, unchanged).
- Zero floats in the exact path (no float literals, no `float()`, no numpy/scipy/mpmath; JSON load uses
  `parse_float=reject`). Zero bare `assert` statements in the staged `.py` files (`verify_exact.py`,
  `run_r4.py`); the verifier uses `require()` so it survives `-O`.
- Verifier output: 24 blocks, 9253 strictly positive pivots, largest block 924; 138 mutations rejected,
  0 accepted; status pass.

## apros 0/0 receipt

- Gate: `verify_apros_gate.py --dupes --strict`.
- `README.md`: PASS 0 failures / 0 warnings.
- `REPORT.md`: PASS 0 failures / 0 warnings.
- PR body (`opus03_PR_BODY.md`): PASS 0 failures / 0 warnings; ends with the automated-posting
  disclosure line as a blockquote.
- Live PR body re-fetched and re-gated: PASS 0/0.

## Scrub notes

- Internal IDs (Strike 3, Opus, Door 80, META-05, LPI-*, SOP-*, host paths, model/vendor/CLI names)
  scrubbed from staged filenames, README.md, REPORT.md, and the PR body. Verifier file renamed
  `verify_opus_strike03_exact.py` -> `verify_exact.py` (content unchanged, hash identical);
  `run_r4.py` reference updated. Raw `OPUS_STRIKE03_REPORT.md` excluded; scrubbed `REPORT.md` published.
- Excluded from staging: `.lake/`, `lake-manifest.json`, `*.log`, `PINGPONG_CRITIQUE_OPUS03.md`,
  `__pycache__`, raw `OPUS_STRIKE03_REPORT.md`, and the `search/` floating-point directory.
- Known residual (out of the stated scrub scope, kept for byte-identity): the JSON key
  `gain_over_door80` appears in `R4.txt` and `verify_exact.py`. It matches no apros-gate pattern and the
  task scoped scrubbing to filenames/README/REPORT/PR body while requiring `R4.txt` byte-identity.
  Renaming it would require regenerating `R4.txt`; flagged here for a follow-up decision.
- Cert JSON base64 blobs contain coincidental short substrings (e.g. "opus") inside encoded integer
  matrix data; all non-base64 cert fields are clean (model = spin_cone / hubbard_q4).

## Peer convergence (read-only, no comments posted)

- `Foundation-0/continuum` PR #102 (OPEN, head `98f43b2d9b82`, latest 2026-12-29T21:32:15Z) and PR #104
  (OPEN, head `c0f35dab73a1`, latest 2026-12-29T10:04:15Z) were inspected read-only.
- Convergence noted in `PINGPONG_CRITIQUE_OPUS03.md`: both threads use telescoped coarse-graining budgets
  and rigid charged-area saturation bounds with exact/kernel-checked certificates; this study's 8th-order
  Pinsker SOS + multi-charge area bound is a natural exact-arithmetic companion. No conflict.

## Cleanup confirmation

- Staging clone `$HOME/.cache/pr_stage/physics0-opus03` deleted after live verification.
- PR body file `$HOME/.cache/pr_stage/opus03_PR_BODY.md` deleted after live verification.
- Local artifacts retained in the project dir: `PINGPONG_CRITIQUE_OPUS03.md` (adversarial audit) and this
  receipt. Background verification processes stopped.

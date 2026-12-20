# Stage S2_VERIFY_DEEPSEEK — Independent Verifier, 3x R4 Auditor & Clean math0 PR Stager

**Verdict: PASS.** All Lean modules build from a clean tree with warnings as errors, all
122 theorems are kernel-checked with standard axioms only, `leanchecker -v` and
`leanchecker --fresh` replay every root module with exit code 0, the exact `ℤ/ℚ`
verifier passes 313/313 checks under three R4 flag sets with byte-identical SHA-256, and
the clean package is committed locally (not pushed) on
`feat/sym2-spectral-defect-and-tate-dim3-bridge` in
`scratch/pr_stage/pr_math0_sym2_spectral_defect_bridge/repo`.

## 0. Inherited state and independent re-execution

Stage `S1_JOIN_OPUS` exited with rc=124 (timeout) while its clean `check.sh` run was in
progress, so it left no memo. It had, however, written a complete candidate package in
`scratch/pr_stage/pr_math0_sym2_spectral_defect_bridge/math0_sym2_tate/` (six Lean
modules, `CheckAxioms.lean`, `check.sh`, `verify_sym2_tate.py`, `README.md`,
`lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `verification/`). This stage did
not trust any of those receipts; every claim below was re-run from scratch, and an
independent zero-shared-code verifier was written in `work/independent_verify.py`.

Artifacts produced by this stage (all under the shared workdir unless noted):
- `work/independent_verify.py` — independent exact-`ℤ/ℚ` cross-checker (RC 0).
- `work/s2_lean_build.log`, `work/s2_axioms.txt`, `work/s2_leanchecker_v.txt`,
  `work/s2_leanchecker_fresh.txt` — Lean receipts.
- `work/s2_r4_base.txt`, `work/s2_r4_opt.txt`, `work/s2_r4_strict.txt` — three R4 runs.
- `scratch/pr_stage/pr_math0_sym2_spectral_defect_bridge/repo/` — cloned `math0` repo
  with branch `feat/sym2-spectral-defect-and-tate-dim3-bridge` and commit
  `85caef980cde565f17af7d6e43da0212d4152310`.

## 1. Lean 4.36.0 package verification

Toolchain pinned in `lean-toolchain`: `leanprover/lean4:v4.36.0`; Lake reports
`Lake version 5.0.0-src+611c117 (Lean version 4.36.0)`. `lakefile.toml` sets
`autoImplicit = false`, `warningAsError = true`, roots
`NeronSeveri, PrimitiveKey, SpectralDefect, Sym2Frobenius, MomentTomography, CurveCounts`.

### 1.1 Clean build
- Command: `lake clean && lake build --wfail`
- Result: **RC = 0**, `Build completed successfully (14 jobs)`.
- No warnings, no `sorry`/`admit`, no `native_decide`, no custom `axiom` declarations,
  no `unsafe`/`partial`/`opaque`/`extern`/`implemented_by`/`run_cmd`.
- Imports: only `Init` (implicit prelude) and sibling modules
  (`PrimitiveKey` imports `NeronSeveri`; all other roots import nothing). Zero Mathlib.
- `CurveCounts` point-count theorems use `decide +kernel` (kernel reduction, no native
  code).

### 1.2 Theorem and axiom audit (`CheckAxioms.lean`, `#print axioms`)
- **Theorem count: 122** across six root modules:
  `NeronSeveri` 47, `PrimitiveKey` 15, `SpectralDefect` 14, `Sym2Frobenius` 23,
  `MomentTomography` 12, `CurveCounts` 11.
- **Audited: 122/122**, zero missing, zero extra, zero disallowed axioms.
- Axiom breakdown (exact):
  - none: 13 theorems
  - `propext` only: 7
  - `propext, Quot.sound`: 3
  - `propext, Classical.choice, Quot.sound`: 99
  - total 122; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- Axiom-free theorems (13): `NeronSeveri.gram3_det`;
  `SpectralDefect.defect_constants`, `SpectralDefect.defect_table`;
  `Sym2Frobenius.each_has_fixed_line`, `Sym2Frobenius.involution_traces`;
  `MomentTomography.semicircle_moments`, `circle_moments`, `nonCM_moments`,
  `torus_moments`, `CM_moments`, `CM_claim_refuted`, `moment_separation`,
  `second_moment_blind`.
- Per-module breakdown:
  - `NeronSeveri` (47): `propext` 3, `propext, Classical.choice, Quot.sound` 43,
    none 1.
  - `PrimitiveKey` (15): `propext, Classical.choice, Quot.sound` 14,
    `propext, Quot.sound` 1.
  - `SpectralDefect` (14): `propext` 3, `propext, Classical.choice, Quot.sound` 9,
    none 2.
  - `Sym2Frobenius` (23): `propext` 1, `propext, Quot.sound` 2,
    `propext, Classical.choice, Quot.sound` 18, none 2.
  - `MomentTomography` (12): `propext, Classical.choice, Quot.sound` 4, none 8.
  - `CurveCounts` (11): `propext, Classical.choice, Quot.sound` 11.

### 1.3 Kernel replay
- `lake env leanchecker -v NeronSeveri PrimitiveKey SpectralDefect Sym2Frobenius MomentTomography CurveCounts < /dev/null`:
  **RC = 0** (4.2 s), replayed all six modules.
- `lake env leanchecker --fresh <module> < /dev/null` on every root module:
  **all six RC = 0**:
  - `NeronSeveri` 56 s
  - `PrimitiveKey` 55 s
  - `SpectralDefect` 53 s
  - `Sym2Frobenius` 53 s
  - `MomentTomography` 52 s
  - `CurveCounts` 53 s

### 1.4 Statement spot-check (substantive content confirmed)
- `NeronSeveri`: exact Gram matrix `G4(t,d)`, `det G4 = t² - 4d = -D`, `G3 = J3 - I3`
  eigenstructure `{2,-1,-1}`, completed squares on `H0⊥` and `H1⊥`, Hodge-index negative
  definiteness, saturated bases and discriminants (`2D`; `6D` odd `t`, `3D/2` even `t`),
  `-Q(2R) = 2D`, rank-gap `D = 0 ↔ scalar`, order discriminant `D = s²(4N - T²)`, and
  the one-step projection counterexample.
- `PrimitiveKey`: cleared square-completion identity, `k²`-scaling lower bound
  `-Q(kv) ≥ 2k²`, torsion freeness, squeeze, strict-gap exclusion, equality witness.
- `SpectralDefect`: exact sum-of-squares defect identity and sharp bound
  `(s+2)F ≥ 2kc²(n+2)`, equality at `λ = c(n+2)/(s+2)`, constants
  `45/2, 5/2, 32/3, 8/3` and table.
- `Sym2Frobenius`: `Sym²` representation law, trace `a² - p`, local factor
  `1 - bY + pbY² - p³Y³` and split `(1-pY)(...)`, fixed eigenvalue `p`, sharp interval
  `[-p, 3p-3]`, endpoints, and the involutive conjugation counterexample with no common
  fixed vector.
- `MomentTomography`: model moments non-CM `(1,0,1,1,3,6,15)`, torus
  `(1,1,3,7,19,51,141)`, CM `(1,0,2,3,10,25,71)`; refutation of claimed `(m3,m4)=(2,7)`;
  exact certificates and slice bounds `m2=1 → m3∈[0,8/3]`, `m2=2 → m3∈[2,14/3]`,
  `m2 ≤ 3`.
- `CurveCounts`: kernel-checked `a_p` tables for the seven curves below `100`, sharp Weil
  bound, attained upper endpoints (`37a` at `p=3`, `389a` at `p=7`), CM inert-zero
  identification, and `a_19 = 0` for both `37a` and `32a`.

## 2. Independent exact-`ℤ/ℚ` Python verification

### 2.1 Zero-shared-code independent cross-check (`work/independent_verify.py`)
Written from scratch by this stage, importing only `fractions.Fraction`; no code or
tables shared with the candidate verifier or Lean files.
- Point counts at all good primes `p ≤ 500` for the four non-CM curves (`11a1`, `14a1`,
  `37a1`, `389a1`) and three CM curves (`27a1`, `32a1`, `49a1`) computed by Legendre
  symbols (`pow(d,(p-1)//2,p)`), not the square-root table used by the candidate
  verifier; brute force at `p=2`. Good-prime counts at `p ≤ 500`: 94, 93, 94, 94 for
  non-CM; 94, 94, 94 for CM.
- Exact checks passed: Hasse sharp bound `a_p² ≤ 4p - 3`; interval
  `-p ≤ b_p ≤ 3p - 3`; `b_p = -p ↔ a_p = 0`; Frobenius gap identity
  `4p - a_p² = 3p - b_p`; moment separation at `p ≤ 500` (per-curve and all 12 CM vs
  non-CM pairs: `Δm2 > 1/2`, `Δm3 > 1`, `Δm4 > 3`).
- Exact model moments recomputed via Weyl Laplacian closure:
  non-CM `(1,0,1,1,3,6,15)`, torus `(1,1,3,7,19,51,141)`, CM `(1,0,2,3,10,25,71)`.
- Lattice identities recomputed over all positive-gap pairs `1 ≤ d ≤ 25`,
  `-10 ≤ t ≤ 10` (`det G4 = -D`, `disc K0 = 2D`, `H0`/`H1` completed-square formulas).
- Spectral-defect identity and nonnegativity; moment-cone polynomial certificates on a
  rational grid; Klein-four conjugation matrices.
- **Result: RC = 0, `INDEPENDENT CHECKS PASSED`.** Sample `a_p` vectors match the
  candidate tables and the S0 empirical tables digit-for-digit.

### 2.2 Committed verifier `verify_sym2_tate.py`
- Size 23,373 bytes; source SHA-256
  `df87322aa9dceb1dab5ec59dfb31bce83532d3d4844615155880f539e5d691b2`.
- Imports only `hashlib, re, sys, fractions.Fraction, pathlib.Path`.
- AST audit: **0 float literals, 0 bare `assert` statements**; all checks go through a
  collector printing `PASS/FAIL`, so behavior is identical under `-O`.
- Coverage: all seven curves at every good prime `p ≤ 10000` (superset of required
  `p ≤ 500`), brute-force cross-check below `100`, `#E(F_{p²})` checks up to `p = 13`,
  local factors, moments, moment cones, `E × E` lattice across 440 positive-gap pairs,
  square completion, spectral defect, Klein four, and Lean-table cross-checks read from
  `CurveCounts.lean`.
- **313/313 checks passed** in each mode; runtime ~13 s per run.
- Three R4 runs (exit code 0 each, outputs byte-identical, 13,840 bytes):
  - `python3 -I -B verify_sym2_tate.py` → SHA-256
    `310b894039b910f4c281610da8c01842644685914898b2e9b8703ae36b2e57f7`
  - `python3 -I -O -B verify_sym2_tate.py` → SHA-256
    `310b894039b910f4c281610da8c01842644685914898b2e9b8703ae36b2e57f7`
  - `python3 -I -B -W error verify_sym2_tate.py` → SHA-256
    `310b894039b910f4c281610da8c01842644685914898b2e9b8703ae36b2e57f7`
- Matches committed `verification/verify_output.txt` byte-for-byte (`cmp` RC 0).

## 3. Scientific verification summary

1. **Trace and Weil side.** Exact `Sym²` trace `b_p = a_p² - p`, local factor
   `1 - bY + pbY² - p³Y³ = (1-pY)(1-(a²-2p)Y+p²Y²)` with mandatory eigenvalue `p`,
   sharp integer interval `-p ≤ b_p ≤ 3p - 3` (upper endpoint iff `p = k²+k+1`,
   `a_p = ±(2k+1)`), and Frobenius-gap identity `4p - a_p² = 3p - b_p ≥ 3`.
2. **Moment falsification confirmed.** The problem statement's CM values
   `(m2,m3,m4) = (2,2,7)` are wrong; exact CM moments are `(0,2,3,10)` (odd moments 0,
   full row `1,0,2,3,10,25,71`), proved in Lean by three independent routes and
   supported empirically at `p ≤ 10000` (e.g. sample `m3 ≈ 2.85–2.90`,
   `m4 ≈ 9.56–9.67`). Non-CM `(0,1,1,3)` is confirmed.
3. **Second-moment blindness.** On `[-1,3]` with mean 0: `m2 = 1` leaves
   `m3 ∈ [0, 8/3]`, `m2 = 2` leaves `m3 ∈ [2, 14/3]`; all four endpoints attained by
   two-point laws with exact dual certificates. Symmetric cap on `[-1,3]` forces `c = 3`
   (`B(1,3,3) = 45/2`, 9× variance-matched `5/2`; vs `32/3` for `[-2,2]`).
4. **Hodge-primitive transfer.** `det G4 = t² - 4d = -D`; `H0⊥` and `H1⊥` are negative
   definite under `Q` for `D > 0`, and `-Q` gives positive-definite even lattices with
   minimum norm 2 and exact discriminants `2D` (`H0⊥`) and `6D` (odd `t`) / `3D/2`
   (even `t`) for `H1⊥`; CM orders `Z[ζ3]`, `Z[i]`, `Z[(1+√-7)/2]` give `(6,18)`,
   `(8,6)`, `(14,42)`. The graph residual satisfies `-Q(2R) = 2D > 0` iff `φ ∉ Z`, with
   exact order-discriminant formula `D = s²(4N - T²)`. Square completion, `k²`-scaling
   torsion freeness, squeeze, and strict-gap condition transfer to `-Q|_{H0⊥}`.
5. **Local-to-global obstruction.** The involutive conjugation example on trace-zero
   `2×2` matrices has a fixed line at every element but trivial common fixed space, and
   `a_19(37a) = a_19(32a) = 0` shows a single Frobenius does not detect CM rank. The Lean
   package explicitly does not formalize geometric intersection inputs, the NS
   identification, Hasse bound, or Sato–Tate/Hecke equidistribution, and claims nothing
   about Tate beyond `E×E` or analytic continuation of `L(Sym² E, s)`.

## 4. Staging, hygiene, and commit

- Repository cloned: `git clone --depth 1 https://github.com/Foundation-0/math0.git
  .../pr_math0_sym2_spectral_defect_bridge/repo` at base commit `f467429`.
- Branch created: `feat/sym2-spectral-defect-and-tate-dim3-bridge`.
- Clean directory `sym2_spectral_defect_tate_dim3/` contains 16 tracked files:
  `.gitignore`, `CheckAxioms.lean`, `CurveCounts.lean`, `MomentTomography.lean`,
  `NeronSeveri.lean`, `PrimitiveKey.lean`, `SpectralDefect.lean`, `Sym2Frobenius.lean`,
  `README.md`, `check.sh`, `lake-manifest.json`, `lakefile.toml`, `lean-toolchain`,
  `verify_sym2_tate.py`, `verification/leanchecker_v.txt`,
  `verification/verify_output.txt`.
- Excluded: `.lake/`, all `.olean`/`.ilean` artifacts (verified absent in committed tree
  and working copy).
- Hygiene audit on committed tree (`git grep` on `HEAD`):
  - zero `/home/` paths;
  - zero internal IDs (`LPI-*`, `EXP-*`, `SOP-*`, `pp*`, `S0/S1/S2`);
  - zero model/CLI/vendor names (no mistral/astra/opus/claude/codex/deepseek/openai/
    vibe/gemini/gpt/anthropic);
  - zero `Co-Authored-By` trailers;
  - zero `sorry`/`admit`/`native_decide`/custom axioms.
- Author and committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
- Commit message: `Add Sym^2 Frobenius, Hodge-primitive NS(E x E) lattice, and
  moment-cone Lean package`.
- **Exact commit SHA: `85caef980cde565f17af7d6e43da0212d4152310`**
  (short `85caef9`; tree `c10217dd0b4e7bfb6e822a994b6e12e0f356392e`; 16 files,
  2,714 insertions; working tree clean; 1 commit ahead of base; **not pushed**, no PR
  created).

## 5. Commands executed (reproduction)

```sh
cd .../pr_math0_sym2_spectral_defect_bridge/math0_sym2_tate
lake clean && lake build --wfail
lake env lean CheckAxioms.lean
lake env leanchecker -v NeronSeveri PrimitiveKey SpectralDefect Sym2Frobenius MomentTomography CurveCounts
for m in NeronSeveri PrimitiveKey SpectralDefect Sym2Frobenius MomentTomography CurveCounts; do
  lake env leanchecker --fresh "$m"
done
python3 -I -B verify_sym2_tate.py
python3 -I -O -B verify_sym2_tate.py
python3 -I -B -W error verify_sym2_tate.py
python3 -I -B .../work/independent_verify.py

cd .../repo
git checkout -b feat/sym2-spectral-defect-and-tate-dim3-bridge
# copy clean files into sym2_spectral_defect_tate_dim3/
git add sym2_spectral_defect_tate_dim3
GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" \
GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com" \
git commit -m "Add Sym^2 Frobenius, Hodge-primitive NS(E x E) lattice, and moment-cone Lean package"
```

## 6. Final status table

| Item | Result |
|---|---|
| Lean clean build (`lake build --wfail`, v4.36.0) | PASS (RC 0, 14 jobs) |
| Theorems | 122 across 6 modules |
| Axiom audit | 122/122; 13 none, 7 `propext`, 3 `propext+Quot.sound`, 99 all three; 0 forbidden |
| `leanchecker -v` | RC 0, 6/6 modules |
| `leanchecker --fresh` | RC 0, all 6 modules (52–56 s each) |
| Independent zero-shared-code verifier | PASS (RC 0, `p ≤ 500`) |
| Committed verifier | 313/313 checks, 0 float, 0 bare assert |
| 3x R4 output SHA-256 | `310b894039b910f4c281610da8c01842644685914898b2e9b8703ae36b2e57f7` (all 3 identical) |
| Branch | `feat/sym2-spectral-defect-and-tate-dim3-bridge` |
| Commit SHA | `85caef980cde565f17af7d6e43da0212d4152310` |
| Hygiene | PASS (zero leaks, zero `.lake`/`.olean`, author/committer set) |
| Push / PR | Not performed (as instructed) |

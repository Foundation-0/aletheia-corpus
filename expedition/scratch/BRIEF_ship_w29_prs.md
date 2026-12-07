# Shipper Brief: `ship-w29-prs` — Ship 4 R2-PASS Wave-29 PRs (`Foundation-0/{aletheia,continuum,quotient-lp-bounds}` + `Moissanite-Labs/siliquant`)

## 0. Mandatory Profile & Strict Boundaries
- First read `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (`L1..120`, freshly hardened by Kaizen Cycle #57!).
- **STRICTLY CPU-ONLY (ZERO GPU, ZERO Claude, ZERO weights/ELF/`.pyc`).**
- **Standalone network commands (`SOP-20`):** Run `git push` and `gh` commands standalone (no `&&`/`;`/`||`/`$(...)` around pushes!).
- **Verify `isPrivate == false`** on EVERY target repo before cloning/pushing/commenting!
- **Check `gh api repos/<owner>/<repo>/code-scanning/default-setup --jq .state 2>/dev/null`** on EVERY repo — NEVER add duplicate `codeql.yml` when `"configured"`!
- **ZERO internal IDs** anywhere in filenames, code, commit messages, PR titles/bodies, or tracker comments (`NO` `S237`, `S238`, `Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `R1/R2`, `#5xxx`, `unix_home_path`). Rename `s237`/`S237`/`s238`/`S238` identifiers into clean permanent domain names!
- **`CLAIMS-RULING F(c)`:** On `Moissanite-Labs/siliquant`, include ZERO laptop power/energy (`W`/`J/tok`/`Wh`) claims in public GitHub `README.md`/PR/issue comments!
- Stage temporary clones under `$HOME/.cache/ship-w29/<repo>/` and delete them after confirming ALL 4 PRs are OPEN, NON-DRAFT, MERGEABLE, and **100% CI + CodeQL GREEN**!

## 1. Four Clean Upstream PRs (Inspect Each Repo's Layout, Open PRs & `.github/workflows/` First!)
1. **PR 1 — `Foundation-0/aletheia` (`feat/exact-psd-dual-cert`):**
   - Integrate the R2-PASS (`0C/0H/0M`) exact pure-`int`/`Fraction` fraction-free $LDL^{\mathsf T}$ & diagonally-dominant PSD certificate engine (`s237_psd_cert_core.py` -> clean module name per `aletheia` layout + tests + R5 controls, Py3.11/3.12/3.13 clean, zero internal IDs!).
2. **PR 2 — `Foundation-0/continuum` (`feat/exact-bareiss-diagdom-psd`):**
   - Integrate the R2-PASS pure-`Init` Lean `4.36.0` (`[Quot.sound, propext]`, 0 `Classical.choice`) `SchurBareiss.lean` & `DiagDom.lean` modules (clean namespace without `S237`) + exact-$\mathbb{Q}$ verifier & tests matching `continuum`'s repo layout & CI!
3. **PR 3 — `Foundation-0/quotient-lp-bounds` (`feat/flag-dual-soundness-census`):**
   - Integrate the R2-PASS pure-`Init` Lean `4.36.0` (`[Quot.sound, propext]`, 0 `Classical.choice`) `DualSoundness.lean` & `CensusBoundary.lean` + independent zero-shared-code exact-$\mathbb{Q}$ flag-algebra PSD dual-gap verifier (documenting independent dual-gap verification of `Ergodex-Labs/Ramsey-6-6-result` $R(5,6)\le 81$ & $R(6,6)\le 144$ with explicit Law-4 McKay census coverage boundary, zero internal IDs!).
4. **PR 4 — `Moissanite-Labs/siliquant` (`feat/lossless-bf16-tbe-bf16x-study`):**
   - Integrate the R2-PASS (`0C/0H/0M`) bit-exact lossless BF16 codec & benchmark study (`s238_codec_lib.cpp` + CPU ASan/UBSan test + Python exactness/compression suite from `track-s238-tbe-bf16x/`, clean permanent naming without `S238`, ZERO weights/ELF, ZERO laptop `W`/`J/tok`/`Wh` claims!) documenting the architecture complementarity (`TBE` `2.2833x` on Gemma-4 / `1.5037x` on Qwen vs `bf16x` `1.3041x` on Inkling/Qwen) and the honest `sm_86` `0.675x` bandwidth-vs-ALU wall falsification (explaining why 4-bit lossy quantization wins on high-BW `sm_86` while `bf16x` targets low-BW unified-memory `sm_121`!).

## 2. Verification, CI & Tracker Updates
- Before every commit: run repo local tests + `lake build` (if Lean) + `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/.cache/ship-w29/<repo>" --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/warnings/`.pyc`/internal IDs!).
- Commit with `git commit -s`, push standalone, open **NON-DRAFT** PR (`gh pr create`), wait for ALL CI + CodeQL jobs to go **100% GREEN** (fix any CI issue cleanly; NEVER `--draft`/`--admin`/`--force`).
- Post concise Law-4 public updates on the open Breakthrough Tracker issue in each of the 4 repos (`SOP-15`, `0` internal IDs).
- Delete `$HOME/.cache/ship-w29/`.

## 3. Handoff
Write `$HOME/Projects/expedition/scratch/PR_WAVE29_RECEIPT.md` (`aletheia audit-check PASS`) with ALL 4 PR URLs, commit SHAs, CI counts, and tracker comment URLs, then close with `post_message` (`<=8L / <=1,500 B` `[done]` + receipt path & SHA-256) + `swarm_wait` in the same final turn.

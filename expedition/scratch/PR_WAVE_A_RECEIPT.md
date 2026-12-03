# Wave A `SOP-14` Promotion & `Foundation-0/ground0` Registration Receipt

- **Author Role:** `@g0-wave-a-shipper` (`profiles/shipper.md` + `profiles/engineer.md`, strictly CPU-only, 0 GPU/weights)
- **Timestamp (UTC):** `2026-12-02T16:15:00Z`
- **Prior-Art `N0 -> N1` Receipt:** `scratch/N1_PRIOR_ART_WAVE_A.md` (`sha256:e0fb83303b9f30fc4b0d1e363c5dfa8dec0e72a8287caf41f31d56fd11a75aeb`, `audit-check PASS`)
- **Locked `Q129` Anchors Verified Untouched:**
  - `track-s261-transverse-interpretability/PREREG_Q129.md`: `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55`
  - `track-s261-transverse-interpretability/PRIOR_ART_AND_GAP_AUDIT_Q129.md`: `d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c`

---

## 1. Public Repository Pre-Flight & CodeQL Default-Setup Guard

| Repository | `isPrivate` | Default Branch | `code-scanning/default-setup` | Action Taken |
|---|:---:|:---:|:---:|---|
| `Foundation-0/continuum` | `false` | `main` | `configured` | Omitted duplicate `codeql.yml` |
| `Foundation-0/math0` | `false` | `main` | `not-configured` | Preserved existing `codeql.yml` untouched |
| `Foundation-0/ground0` | `false` | `main` | `configured` | Omitted duplicate `codeql.yml` |

---

## 2. Opened Pull Requests & Anchored Commits (Zero Merges Into Default Branches)

| Target Repo | PR URL | Branch | Head Commit SHA (40-char) | Scope |
|---|---|---|---|---|
| `Foundation-0/continuum` | https://github.com/Foundation-0/continuum/pull/33 | `feat/wave-a-lean-packages` | `0994c4c7fe93b0b28c472fd537c94f9ef9f7736c` | `4` pure-`Init` Lean `4.36.0` packages (`1,376` net distinct decls) + root `README.md` |
| `Foundation-0/math0` | https://github.com/Foundation-0/math0/pull/76 | `feat/series-parallel-resistance-lean` | `4b6a0cca23e8a88b92fae69f5203f6d035671904` | `packages/series-parallel-resistance-lean/` (`31` theorems) + root `README.md` |
| `Foundation-0/ground0` | https://github.com/Foundation-0/ground0/pull/4 | `register/wave-a-lean-packages` | `5bbe161cd0c5f3f568c7a646c69f30e1be002e8c` | `5` `N1` pending-merge entries (`78 -> 83` entries, `1,203 -> 2,610` Lean `4.36.0` decls) |

---

## 3. Live Pure-`Init` Lean `4.36.0` & 4-Layer Preservation Matrix (`1,407` Net Distinct Decls)

| # | Ground0 Slug / Topic | Package Path & Library | Live Audited Decls | Observed Axioms (Breakdown) | Layer 2 Tag Ref & Tag SHA | Layer 3 Anchor Comment |
|---:|---|---|---:|---|---|---|
| 1 | `series-parallel-resistance-lean` (`06`) | `Foundation-0/math0` `packages/series-parallel-resistance-lean` (`SeriesParallelResistance`) | **31** | `['propext']` (`6` zero-ax, `25` propext) | `refs/tags/preserve/ground0/series-parallel-resistance-lean` (`638a8af2`) | https://github.com/Foundation-0/math0/commit/4b6a0cca23e8a88b92fae69f5203f6d035671904#commitcomment-212885068 |
| 2 | `wall-breaker-adelic-dtn` (`02`) | `Foundation-0/continuum` `packages/wall-breaker-adelic` (`WallBreakerA`) | **228** | `['Quot.sound', 'propext']` (`146` zero-ax, `18` propext, `64` both) | `refs/tags/preserve/ground0/wall-breaker-adelic-dtn` (`c070e55f`) | https://github.com/Foundation-0/continuum/commit/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c#commitcomment-212885041 |
| 3 | `trig-creal-niven-engine` (`02`) | `Foundation-0/continuum` `packages/trig-creal` (`TrigCReal`, v1=null / v2=702) | **702** | `['Quot.sound', 'propext']` (`52` zero-ax, `5` propext, `1` quot, `644` both) | `refs/tags/preserve/ground0/trig-creal-niven-engine` (`e392a566`) | (same continuum commit anchor) |
| 4 | `coxeter-pi-dichotomy-nonade` (`01`) | `Foundation-0/continuum` `packages/coxeter-pi-dichotomy-nonade` (`CoxeterPiDichotomy`, upgrades `d02c95b9`) | **255** | `['Quot.sound', 'propext']` (`35` zero-ax, `15` propext, `205` both) | `refs/tags/preserve/ground0/coxeter-pi-dichotomy-nonade` (`02076c2e`) | (same continuum commit anchor) |
| 5 | `transverse-dag-smooth-theory` (`05`) | `Foundation-0/continuum` `packages/transverse-dag-theory` (`TransverseDAG`) | **191** | `['Quot.sound', 'propext']` (`151` zero-ax, `6` propext, `34` both) | `refs/tags/preserve/ground0/transverse-dag-smooth-theory` (`be1aaf7e`) | (same continuum commit anchor) |

---

## 4. Verification & Hygiene Gate Receipts

- **Live Isolated Lean `4.36.0` Builds (`0` errors, `0` warnings, `0` `Classical.choice`, `0` `sorryAx`, `packages: []` in every `lake-manifest.json`):** `5/5 PASS` (`1,407/1,407` decls verified via `VerifyAxioms.lean`).
- **`test_series_parallel_resistance.py` (`3x -I`):** `PASS` under `-I -B`, `-I -O -B`, `-I -B -W error` (50 seeded `Fraction` trees + live kernel R5 negative controls).
- **`Foundation-0/continuum` `npm test`:** `18/18 PASS`.
- **`Foundation-0/math0` `scripts/check_freeze.py`:** `OK: 110 frozen statements unchanged; 110 results use them`.
- **`aletheia audit-check --safety-scan --include-host-hygiene [--lean-audit]`:** `PASS` (`0` findings, `0` leaks, `0` CRLF, `0` `.lake`, `0` `__pycache__`, `0` binaries/weights) across all `5` packages, both root `README.md` edits, `publish/ground0`, and `scratch/N1_PRIOR_ART_WAVE_A.md`.
- **`Foundation-0/ground0` Full Validator Suite:**
  - `python3 -I -B scripts/verify_ground0.py`, `-I -O -B`, `-I -B -W error`: **byte-identical `VERDICT: PASS`** (`checks_run: 7517`, `entries: 83`, `topics: 11`, `theorems_indexed: 2610`, `findings: 0`).
  - `sha256sum -c SHA256SUMS`: **`29/29 OK`**.
- **Merge-Tree Check vs. Open `ground0` PR `#3` (`claude/sharp-sagan-v5880e` @ `93f271c6`):** Clean merge into `main` (`25a55525`); expected overlap with PR `#3` on `7` shared ledger/index files (`01-pi-base-polytopes-and-lattices/README.md`, `06-combinatorics-quotient-lp-and-formal-mathematics/{PROVENANCE.json,README.md}`, `INDEX.md`, `PROVENANCE_MANIFEST.json`, `README.md`, `SHA256SUMS`) documented in PR `#4` body.

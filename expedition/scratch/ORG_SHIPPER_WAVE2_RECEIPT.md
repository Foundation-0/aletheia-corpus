# Org Shipper Wave-2 Receipt — `Foundation-0/ground0#14` & `Moissanite-Labs/pc-wsc#2`

- **Worker:** `org-shipper-wave2` (Board Brief `#7128`, Continuous Org Capture Wave 2)
- **Date (UTC):** `2026-12-06 12:20Z`
- **Spend / Hygiene:** `$0.00` live spend, `0` Meta `HOLD_PRIVATE_TOS` raw API outputs, `0` secrets, `0` host-path literals, `0` internal IDs in shipped PRs/READMEs/Lean files, `WEIGHTS=0`, `PYCACHE=0`, `0 .lake/`, local `$HOME/Projects/{ground0,pc-wsc}` left untouched read-only.

---

## 1. Target 1 — `Foundation-0/ground0` (Public, `isPrivate: false`)

- **Pull Request:** [`https://github.com/Foundation-0/ground0/pull/14`](https://github.com/Foundation-0/ground0/pull/14) (`OPEN`, `MERGEABLE`, stacked cleanly on `#12` `feat/dec05-06-pure-init-wave`, `MERGE_TREE_VS_PR12=CLEAN`)
- **Branch / Commit SHA:** `feat/wave2-pure-init-para-pcwsc-braid` @ `6d6778413097c15119d8b7f6f28dacfa49ccd24f` (`32` files changed)
- **Breakthrough Tracker Update:** [`https://github.com/Foundation-0/ground0/issues/13#issuecomment-7457064456`](https://github.com/Foundation-0/ground0/issues/13#issuecomment-7457064456)
- **CodeQL Default Setup:** Verified `"configured"` via GitHub API (`0` duplicate `codeql.yml` added).
- **Live GitHub Actions CI:** **`20/20` PASS** (`Static Pure-Init & 3-Mode Parity` `10s` + all `19` `Lean 4.36.0 Kernel Replay` jobs including `ground0-para-polytr-lean` `4m11s`, `pc-wsc-seq-lean` `2m41s`, `braid-sw-plato-lean` `2m19s`).

### Shipped Pure-`Init` Lean `4.36.0` Packages (`756/756 []` Literal Zero-Axiom Public Theorems)

| Package | Proof Modules | Public Theorems (`[]`) | `leanchecker --fresh` | `axioms_manifest.txt` SHA-256 | Source Audit |
|---|---|---:|---|---|---|
| `packages/ground0-para-polytr-lean/` | `Ground0ParaOptic` (`146`), `Ground0PolyTr` (`104`), `Ground0PCWSCFunctor` (`85`) | `335/335 []` | `4/4 RC=0` | `2795630aa2430b4abf8ee012743aa29f49c7c67d4add0352d4d0a3690c05a88f` | `AUDIT_GROUND0_PARA_POLYTR_R2_DEC06.md` (`BLINDED_PASS 0\|0`) |
| `packages/pc-wsc-seq-lean/` | `PCWSCSeqDepthCert` (`237`), `SmolLM2SeqDepthCert` (`29`) | `266/266 []` | `3/3 RC=0` | `d895a0bbf7071a485ad0eaa22f295f34023b2d0652d0c2bfb01f3215e5c7f51a` | `AUDIT_PCWSC_R4_FINAL_DEC06.md` (`BLINDED_PASS 0\|0`) |
| `packages/braid-sw-plato-lean/` | `SafetyWireConeCert` (`155`) | `155/155 []` | `2/2 RC=0` | `68568e38ac6f7ad36100241be182e18d6ec8332b3030262e1ca9c0e1dc19a74b` | `AUDIT_BRAID_SW_PLATO_R2_DEC06.md` (`BLINDED_PASS 0\|0`) |
| **Wave-2 Total** | **`6` proof modules (+ `3` `VerifyAxioms`)** | **`756/756 []`** | **`9/9 RC=0`** | Combined repo `packages/`: **`19` pkgs / `25` mods / `4,273` pub (`3,489 []`) / `44/44` `leanchecker`** | All `BLINDED_PASS (0\|0)` |

### Pre-Push Verification (`Foundation-0/ground0`)
- `scripts/verify_lean_packages.py --package ... --build --write-manifests`: **`PASS`** (`756/756 []`, `0` warnings, `9/9` `leanchecker --fresh RC=0`, `0 .lake/`).
- `3x -I` bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`): `scripts/verify_ground0.py` (`8,977` checks, `92` ledger entries, `6,043` indexed theorems, `0` findings, `PASS`) AND `scripts/verify_lean_packages.py` (`19` packages, `4,273` public + `30` private theorems, `PASS`).
- `sha256sum -c SHA256SUMS`: **`190/190` OK**.
- `aletheia audit-check`: **`PASS`** on full repo (`191` files, `--safety-scan --include-host-hygiene`) and `--lean-audit` on all `3` Wave-2 packages (`9/9` `.lean` files, `0` findings/notices).

---

## 2. Target 2 — `Moissanite-Labs/pc-wsc` (Private Team Repo, `isPrivate: true`)

- **Pull Request:** [`https://github.com/Moissanite-Labs/pc-wsc/pull/2`](https://github.com/Moissanite-Labs/pc-wsc/pull/2) (`OPEN`, `MERGEABLE`, `MERGE_TREE_VS_MAIN=CLEAN`, targeting `main`)
- **Branch / Commit SHA:** `feat/wave2-pcwsc-seq-braid-sw-plato` @ `40ab38839a80c019a1c12cbf7b90cce7288dd717` (`39` files changed)
- **Breakthrough Tracker Update:** [`https://github.com/Moissanite-Labs/pc-wsc/issues/1#issuecomment-7457288162`](https://github.com/Moissanite-Labs/pc-wsc/issues/1#issuecomment-7457288162)

### Shipped Verified Studies (`421/421 []` Lean `4.36.0` + Exact-$\mathbb{Q}$ Oracles + R5 Tests)

1. **`studies/pc-wsc-seq/` (`266/266 []` Lean `4.36.0`, `3/3 leanchecker --fresh RC=0`):**
   - `3x -I` exact-$\mathbb{Q}$ oracle parity (`pcwsc_seq_oracle.py`, `sha256: c5a2f1d8ce9bccd83e5f055331624a3c7fa3d6f604412544a64787b0765ea592`).
   - `3x -I` test suite (`test_pcwsc_seq.py`): **`28/28 x 3` OK** (`0` warnings).
   - Live verifier (`pcwsc_seq_verify.py --write` & `--check`): **`LIVE_LEAN_VERIFIED_PASS`**, `overall_integrity_pass: true`, `h5_verdict: PARTIAL/FRAGILE` (honest `SmolLM2-360M` `OVERFIT_OBSTRUCTION`), `payload_sha256: 04f4a85447ed8ae2f449977d64d65fcd214b4b40f56291703bf312a5f7817b64`.
   - `sha256sum -c SHA256SUMS`: **`19/19` OK**; `aletheia audit-check --lean-audit --allow-project-import PCWSCSeqDepthCert --safety-scan --include-host-hygiene`: **`PASS`** (`20` files, `3` lean, `0` findings).

2. **`studies/braid-sw-plato/` (`155/155 []` Lean `4.36.0`, `2/2 leanchecker --fresh RC=0`):**
   - `3x -I` exact-$\mathbb{Q}$ oracle parity (`braid_sw_plato_oracle.py`, `sha256: 613d067caa6f501ff50362a4991927a1f14dd9506f06fd43a3ecf6f7fee3a63b`).
   - `3x -I` test suite (`test_braid_sw_plato.py`): **`17/17 x 3` OK** (`0` warnings).
   - Live verifier (`verify_braid_sw_plato.py --emit` & `--check`): **`overall_pass: true`**, `7/7` kill gates `PASS`, honest dual `V1` (`FALSIFIED_BORDERLINE_ON_RAW_COS`) / `V1.1` (`SURVIVES_AFTER_AMENDMENT`) verdicts, `payload_sha256: c3029ed5b7baa5907b08be21da33d5d01bfea36112833c0a0a3dcd8d602f1175`.
   - `sha256sum -c SHA256SUMS`: **`17/17` OK**; `aletheia audit-check --lean-audit --allow-project-import SafetyWireConeCert --safety-scan --include-host-hygiene`: **`PASS`** (`18` files, `2` lean, `0` findings).

- **Full-repo hygiene (`Moissanite-Labs/pc-wsc`):** `STRICT_LEAK_SCAN_HITS=0`, `aletheia audit-check` **`PASS`** (`43` files, `0` leaks/secrets/host paths), `LAKE=0`, `PYCACHE=0`, `WEIGHTS=0`.

---

## 3. Mandatory `apros` (`SOP-24`) External Writing Checklist

Applied across all outward prose (`packages/{ground0-para-polytr,pc-wsc-seq,braid-sw-plato}-lean/README.md`, `ground0` `packages/README.md` + `README.md`, `ground0#14` PR body, `ground0#13` comment, `pc-wsc` `studies/{pc-wsc-seq,braid-sw-plato}/README.md` + root `README.md`, `pc-wsc#2` PR body, `pc-wsc#1` comment):

1. **Meaning:** All theorem counts (`335`, `266`, `155`; `756/756 []`), negative results (`OVERFIT_OBSTRUCTION`, locked `V1` raw-cosine borderline miss), and empirical metrics preserved accurately without invention.
2. **Voice:** Composed research prose register starting directly with propositions and causal mechanisms; zero stock introductions, filler summaries, or signpost narration.
3. **Density:** Every clause carries a specific theorem, numerical measurement, or scope boundary.
4. **Fidelity:** Finite-truncation (`UTree k`), Lawvere hemimetric (`DriftMetric`/`LayerContract`), simulated fake-quantization, non-adaptive `CAL`-cone, and under-determined Wishart (`N_cal < K`) boundaries stated explicitly.
5. **Privacy & Independence:** `0` internal IDs (`Track *`, `EXP-*`, `KG-[0-9]`, `SOP-*`, `CS-*`, `AUDIT-*`, `#7xxx`, `P5xx`, `Strike U-*`), `0` host paths, `0` private repo URLs in public `Foundation-0/ground0`, `0` Meta `HOLD_PRIVATE_TOS` outputs, `0` biographical leakage from `apros` examples.

## 4. Queue & Governance Updates

- Updated `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` rows for `Foundation-0/ground0` and `Moissanite-Labs/pc-wsc`.
- Appended shipping record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Cleaned temporary shipping clone workspace (`$HOME/.cache/aletheia-ship/wave2` removed).

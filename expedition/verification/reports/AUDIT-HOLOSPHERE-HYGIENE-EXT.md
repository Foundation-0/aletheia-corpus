# External & Deterministic Hygiene Audit Report — `AUDIT-HOLOSPHERE-HYGIENE-EXT`

- **Audit ID / Queue Item:** `AUDIT-HOLOSPHERE-HYGIENE-EXT` (`#4022`)
- **Repository / Branch / Commit:** `publish/holosphere-issue9-11-13-hygiene` (`fix/issue-9-11-13-hygiene`, `HEAD = 7b63a1052f60af43865dedc410c6531af8e5b533`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T18:09:00Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via **`muse 1.4.25` (`muse-wonder-full-1.0`, `--reasoning-effort high`)** (`10,134 B` static audit of `pages.yml`, `scripts/gen_lean_viewer.py`, `docs/index.html`, `docs/MANIFESTO.md`, `research/SCORECARD_S106_S114.md`, and `tests/test_pages_explorer.py`), cross-checked directly against all `6` files plus live `3× -I` `tests/run_all.py` (Torch venv), `tests/test_pages_explorer.py`, `scripts/gen_lean_viewer.py --check`, and symlink/bad-UTF-8 repro probes (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`5` PR Diff Files + Viewer Generator)

| File | SHA-256 |
|---|---|
| `.github/workflows/pages.yml` | `66202c811f0e3517d4f64758dd8b40d55780876b13189ca2f510b97a15267f28` |
| `docs/MANIFESTO.md` | `e4031a0a150604c826564c53164f69152cc38099c12c16e169875da9248150e4` |
| `docs/index.html` | `eb202f17f7ed79fd7118a7c9347cb8bf409544d7be1578f5400cbdf34c4a33ae` |
| `research/SCORECARD_S106_S114.md` | `e90f4e3feee7040f6655b37fcc60dbca7f1140f7a0827314b80a3c3c41ad0025` |
| `tests/test_pages_explorer.py` | `b2b8a44f7a2de0bf6d1255630201e57d5846b66bdf06de0468d53046bac2f8d3` |
| `scripts/gen_lean_viewer.py` *(checked)* | `2b8363538eba709b580201a59b25728e35e6dcf3c177d6e6c5d50d20b5dec95e` |

---

## 2. Deterministic & Functional Verification

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, Torch venv):** `tests/run_all.py` produced bit-identical output (`SHA-256 = 896c0ecc6e7e8c5ae2b5aca432b8a6ab73e30756b836a656d20a6d0b467a3c9e`).
- **Explorer Suite (`tests/test_pages_explorer.py`):** `Ran 7 tests in 0.226s — OK`.
- **Theorem Viewer Check (`scripts/gen_lean_viewer.py --check`):** `OK` (`5 suites, 51 theorem statements`).
- **Positive Consistency Checks:**
  - `docs/index.html:2658-2659` renders `suite.label` and `suite.code` via safe `textContent`; `pages.yml` SHA-pins all `4/4` GitHub Actions (`:25,:28,:39,:52`) and excludes `MANIFESTO.md` (`:32-36`).
  - `51` theorem count (`213.8 KB` / `213,828 B`), `24`-entry Atlas (`docs/index.html:2473-2498`), dynamic FPS (`:380, :2734-2739`), `No committed receipt` on `su2_holonomy_scan_sm86.cu` (`:763`), and `0` `Zone-B Clean` occurrences in `SCORECARD_S106_S114.md` / `MANIFESTO.md` all match on-disk state.

---

## 3. Blocking Findings (External Audit + Live Reproductions)

### Finding 1 (HIGH): Unpinned Executable Third-Party JS CDN (`cdn.tailwindcss.com/3.4.17`) Without SRI or CSP
- **Locations:** `docs/index.html:11-12, :17`; `tests/test_pages_explorer.py:311-322`
- **Details:** While KaTeX, Three.js, and Tone.js (`docs/index.html:20-27`) carry `sha384-…` `integrity` + `crossorigin="anonymous"`, `<script src="https://cdn.tailwindcss.com/3.4.17">` (`:12`) executes remote third-party JavaScript on the GitHub Pages origin with **no `integrity` hash and no Content-Security-Policy**, and `test_pages_explorer.py:311` codifies the carve-out (`"All 4 CORS-enabled CDN assets"`, also omitting Google Fonts at `:17`). Any upstream compromise of the Play CDN endpoint executes arbitrary JS directly in the origin.

### Finding 2 (MED): `HOLOSCRIPT SANDBOX COMPILER` Uses `new Function(...)` With Unrestricted `globalThis`/`document` Access
- **Location:** `docs/index.html:1308, :1317-1326`
- **Details:** `compileHoloScript` executes user-provided code inside `new Function('std', ...)` (`:1318-1326`), which does not shadow or restrict `globalThis`, `window`, `document`, `fetch`, or `Function` despite the `"HOLOSCRIPT SANDBOX COMPILER"` / `"Construct sandboxed evaluator"` framing (`:1308, :1317`) and zero CSP mitigation.

### Finding 3 (MED): `scripts/gen_lean_viewer.py` Accepts Symlinks, Overwrites Non-Atomically, & Crashes Uncaught on I/O or UTF-8 Errors
- **Locations:** `scripts/gen_lean_viewer.py:122, :202, :210, :214, :235`
- **Live Reproductions & Mechanics:**
  1. `build_suites` (`:122`) and `main` (`:202`) check `.is_file()` without `is_symlink()` / `O_NOFOLLOW` / `S_ISREG` guards, and `:235` uses `write_bytes(...)` in-place rather than `O_NOFOLLOW` + atomic replace. Live probe `gen_lean_viewer.py --check --html <symlink>` exited **`RC=0` (`OK`)**.
  2. `except GeneratorError` (`:214`) fails to catch `UnicodeDecodeError` (`:125, :210`) or `OSError`: passing invalid UTF-8 exited **`RC=1`** with a raw `UnicodeDecodeError` traceback instead of a structured error exit.

### Finding 4 (MED): Weak Regex-Format Hygiene Tests & Residual `"60 FPS"` Comment
- **Locations:** `tests/test_pages_explorer.py:284-292, :318-330, :332-343`; `docs/index.html:1466`
- **Details:**
  1. `docs/index.html:1466` retains `// Reusable scratch arrays for zero GC during 60 FPS mesh updates`, evading `:284-292`'s narrow substring list.
  2. `:318-320` and `:328` check only 64-char base64 / 40-hex *format* rather than actual digest equality; `:332-343` checks preamble strings without requiring `†` per energy figure; and no test verifies `textContent` escaping in `selectLeanTab` (`:2658-2659`).

### Finding 5 (MED): Uncontrolled Laptop NVML Energy Readings Still Decide Locked `C3` Gate Verdicts
- **Locations:** `research/SCORECARD_S106_S114.md:3, :5, :64, :68, :69`; `docs/MANIFESTO.md:4, :53, :56, :60`
- **Details:** Both documents carry explicit `"uncontrolled and provisional"` preambles (`SCORECARD:5`, `MANIFESTO:4, :53, :60`), yet locked gate `C3` verdicts (`SCORECARD:64, :68`) and the headline `-40.1%† mJ/tok†` claim (`MANIFESTO:56`, `SCORECARD:60`) still depend operationally on those uncontrolled laptop measurements (and `SCORECARD:3, :69` rely on the `:5` preamble).

### Finding 6 (LOW): Minor Scope / Framing Nits
- **Locations:** `.github/workflows/pages.yml:13-14`; `docs/index.html:681, :684`; `scripts/gen_lean_viewer.py:84, :104, :145`
- **Details:** `pages.yml:13-14` grants workflow-level `pages: write` / `id-token: write` to the `build` job as well as `deploy`; `docs/index.html:681, :684` headlines `"Zero-Spill Silicon Receipts"` around a flagship kernel card that has `"No committed receipt"` (`:763`); and `gen_lean_viewer.py:145` escapes `</` without escaping `<!--`.

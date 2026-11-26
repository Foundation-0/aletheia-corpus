# External & Deterministic Delta-2 Audit — `holosphere` Hygiene & Explorer (`#4086`)

- **Timestamp (UTC):** `2026-11-26T19:07:00Z`
- **Target Repo / Commit:** `publish/holosphere-issue9-11-13-hygiene` (`9cd6810bc0dc7f15d67f72759cf1b4cc4aa801bb`, `git merge-tree --write-tree origin/main HEAD` -> `RC=0`, `6` diff files)
- **External Auditor Provenance:** `claude 2.1.332` (`Read,Grep,Glob` read-only audit; zero prompt leakage of model/harness identity), cross-checked with deterministic gates, `22/22` mutation testing, live `gh api` commit verification, live CDN SRI SHA-384 verification, and CLI edge probes under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`.
- **Verdict:** **`PASS`** (`0 HIGH`, `0 MED`, `14 LOW` non-blocking follow-up notes; sole offline-unverified action SHA confirmed live via GitHub API)

---

## 1. Audited Diff Manifest (`6` Files at `9cd6810bc0dc7f15d67f72759cf1b4cc4aa801bb`)

| File | SHA-256 |
|---|---|
| `.github/workflows/pages.yml` | `c25abdc5c3bbb60cdd4f61fc62977a9270ae01fbd7250502cb106aa9726fac65` |
| `docs/MANIFESTO.md` | `226b61ef6e5c28e499d6a77956f7ca6e249899683c1dc9e8c9af26c697263492` |
| `docs/index.html` | `b1c081cbf84de9d6df4691c8f6ac990dabe4a6a3f1c97339ea70355ea1e7c2b` |
| `research/SCORECARD_S106_S114.md` | `29335a676a029f2a0f543369c24f44ac6527b6c7c088ec74b951eed1a272db04` |
| `scripts/gen_lean_viewer.py` | `4d588bc9cd4712d238186df97e53b29431083233d3b225e6897d1ef16ec50f4f` |
| `tests/test_pages_explorer.py` | `241a5bcde405acc866756464cb24e6b2506cc6dc13d401f537542db1d71650b0` |

## 2. Deterministic & Live Supply-Chain Gates

| Gate | Command / Scope | Observed Result |
|---|---|---|
| `aletheia audit-check` | `audit-check . --strict-ancestors --safety-scan --strict-unseeded --scripts scripts/gen_lean_viewer.py tests/test_pages_explorer.py` | **`PASS`** (`passed: True`) |
| `3× -I --check` | `-I -B`, `-I -O -B`, `-I -B -W error` on `scripts/gen_lean_viewer.py --check` | **Bit-identical** (`39fa91613c2b7e94dfcf08bb27a57b5a53b9e0ae415a48623f1e7c01837a1469` ×3) |
| Explorer R5 Suite | `python3 -I -B tests/test_pages_explorer.py` | **`9/9 OK`** (`1.329s` / `1.454s`) |
| Full Repo Suite | `python3 -I -B tests/run_all.py` (GPU venv, CPU mode) | **`45` tests run, `0` skipped, `passed: true`**, `summary_sha256 = 077878f911e160ac6adbc7813612a609478454b662a1b2f06b543ebc55ddb0ad` |
| `aletheia mutate` | `mutate scripts/gen_lean_viewer.py --max-mutants 0 --timeout 25 --workers 4` | **`22/22` KILLED**, `0` survived (`passed: True`) |
| Git Mergeability | `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** |
| GitHub Actions SHAs | Live `gh api` check across all `4` commit pins in `.github/workflows/pages.yml` | **4/4 Verified:** `actions/checkout` (`11d5960a326750d5838078e36cf38b85af677262`), `actions/configure-pages` (`983d7736d9b0ae728b81ab479565c72886d7745b`), `actions/upload-pages-artifact` (`56afc609e74202658d3ffba0e8f6dda462b719fa`), `actions/deploy-pages` (`d6db90164ac5ed86f2b6aed7e0febac5b3c0c03e`) |
| CDN SRI SHA-384 | Live `curl` + `openssl dgst -sha384` against `docs/index.html:21,22,25,28` | **4/4 Byte-Matched:** KaTeX `0.16.9` CSS/JS (`sha384-n8MVd4...`, `sha384-XjKyOO...`), Three.js `r128` (`sha384-CI3ELB...`), Tone.js `14.8.49` (`sha384-c6Uo4N...`) |

## 3. Security, Hygiene & Edge Verification Summary

1. **HoloScript Evaluator (`docs/index.html:1287-1737`):** Zero prototype/constructor/eval escapes identified (`__proto__`/`constructor`/`prototype` blocked across identifiers, properties, and keys; functions excluded from member lookup; no string/template literals; null-prototype script objects; assignment restricted to block frames; `16 KiB` / `1024`-token / `512`-node / `2048`-step bounds; DOM error output uses `textContent`).
2. **Tailwind Play CDN Removal, CSP, & Least Privilege (`docs/index.html:9,13`, `.github/workflows/pages.yml:11-43`):** Replaced dynamic `cdn.tailwindcss.com` JIT compiler with precompiled static Tailwind `v3.4.17` CSS (`docs/index.html:13`); added `<meta>` CSP (`connect-src 'none'`, `object-src 'none'`); verified workflow least-privilege permissions (`contents: read` build, `pages: write` / `id-token: write` deploy).
3. **Energy & Provisional Telemetry Qualifiers (`docs/index.html`, `docs/MANIFESTO.md`, `research/SCORECARD_S106_S114.md`):** No ungrounded `60 FPS` claim in `docs/index.html`; `MANIFESTO.md` and `SCORECARD_S106_S114.md` qualify `mJ/tok†` readings with daggers (`†`) and label `C3` provisional / deferred from locked gates.
4. **`scripts/gen_lean_viewer.py` File Safety (`:119-203,:353-389`):** Live probes confirmed `RC=2` on oversized input (`16 MiB + 1`), `RC=2` on invalid UTF-8, `dir_fd` `O_NOFOLLOW | O_NONBLOCK` + `S_ISREG` leaf read, `O_EXCL` atomic write with temp cleanup, and `RC=0` on clean `--check` (ancestor symlinks allowed by design for repo checkout traversal).

## 4. Non-Blocking `LOW` Follow-Up Notes (`14` Items)

1. **`docs/index.html:9,:18` (pre-existing Google Fonts + CSP):** External Google Fonts stylesheet remains from `origin/main` (gained `referrerpolicy="no-referrer"`), and `<meta>` CSP includes `'unsafe-inline'` plus broad CDN origins (`jsdelivr` / `cdnjs`).
2. **`docs/index.html:1860,:1861,:2187` (HoloScript self-DoS):** Repeated string concatenation `[x]+[]` or full 34×84 fiber rendering is local-editor-only (user-typed/preset only, no URL/storage input).
3. **`research/SCORECARD_S106_S114.md:68`:** Paired metric `1.31×/1.36×†` places one trailing dagger across both numbers.
4. **`scripts/gen_lean_viewer.py:359-389` (EPIPE):** Live closed stdout (`HOLO_STDOUT_EPIPE`) and closed stderr (`HOLO_STDERR_EPIPE`) exit `RC=120` on Python exit-flush `BrokenPipeError` / silenced diagnostics.
5. **`scripts/gen_lean_viewer.py:292-293` (`<!--` escape):** `<!--` -> `<\!--` is valid JS but not valid JSON if `json.loads` parses a Lean source containing `<!--` (`\u003c!--` avoids this).
6. **`scripts/gen_lean_viewer.py:129-134`:** `fh.read(MAX_FILE_BYTES)` checks `st_size` first rather than reading `MAX_FILE_BYTES + 1` to reject mid-read growth.
7. **`scripts/gen_lean_viewer.py:106-116,266-270`:** `_check_dir_safe` closes its directory handle before individual Lean file opens (narrow TOCTOU window).
8. **`scripts/gen_lean_viewer.py:94-95,124,160`:** Parent ancestors above the leaf dir are followed after `realpath` check.
9. **`scripts/gen_lean_viewer.py:170-175,187`:** Atomic replacement writes mode `0o644 & ~umask` and omits parent-directory `fsync`.
10. **`scripts/gen_lean_viewer.py:185,194`:** Double `os.close(fd)` if `os.close(fd)` raises `EIO` could skip temp cleanup.
11. **`scripts/gen_lean_viewer.py:316-319`:** A Lean source file containing the literal `END_MARKER` string can break block replacement on the next pass.
12. **`tests/test_pages_explorer.py` (`test_07`, `test_08`, `test_09`):** `test_07` SRI skips `<link>` / `referrerpolicy`, CSP checks only `unsafe-eval`, energy regex permits greedy dagger matching and misses `0.80×`; `test_08` stubs helpers and skips `valueOf` / budget caps; `test_09` skips EPIPE / mode preservation / `<!--` JSON validity.

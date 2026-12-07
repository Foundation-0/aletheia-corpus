# Audit & Review Drafts — `Foundation-0/ramanujan#2, #3, #4, #5` and `Moissanite-Labs/MDE#3`

- **Targets Audited (Read-Only):**
  1. **`Foundation-0/ramanujan#2, #3, #4, #5`** (**4 OPEN ISSUES** by `@ahrazzle` / `sparky-118`, `0` comments each, `0` open PRs; repo `main @ fc78be0837662d5815c1c46e914fa91765540e9a`).
  2. **`Moissanite-Labs/MDE#3`** (**OPEN NON-DRAFT PR** by `@orda-aska`, `0` reviews, `CONFLICTING` / `DIRTY` vs `main @ af4e1d1a`, head `34fa15f71d849030b4aa632eb5943477d9f2e752`, `9` files `+1,891/-3`, `0` GHA diffs, `2/2` CodeQL green).

---

## Summary Matrix

| Target | Kind | Local Verification & Hygiene | Recommended GitHub Action |
|---|---|---|---|
| `Foundation-0/ramanujan#2..#5` | 4 Open Issues (`main @ fc78be08`) | `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: **`PASS`** (`23` files, `11` `.py`, `3` `.json`, `0` bare asserts, `0` leaks); `tests/run_all.py` bit-identical across all 3 `-I` modes (`Bundle SHA-256: a62ebad9fb02c933...`); `ramanujan verify --json` bit-identical across `-B`, `-O -B`, `-B -W error` (`092a7151e32718e9...`); all `4/4` issues **100% live-reproduced** + 2 deeper catches (`pgl2_mellin` missing `all_passed` & `L970-991` second RMT tautology) | **COMMENT on `#2`, `#3`, `#4`, `#5`** (corroborate all 4 + concrete fix details preventing fail-open regressions) |
| `Moissanite-Labs/MDE#3` | Open Non-Draft PR (`34fa15f7`, `9` files `+1,891/-3`, `CONFLICTING`) | `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` on all `9` PR files: **`PASS`** (`0` leaks, `0` bare asserts, `0` findings); PR branch tests: `51/51` `unittest`, `11` (`1` skip) `v0.1` fixtures, `mep.integrity` `65/65` OK across `-B`/`-O -B`/`-B -W error`; prototype `2026-11-18-lexicase-anchor-gate.py` bit-identical across all 3 `-I` modes (`02f2143d9499a8f7...`) | **`REQUEST_CHANGES`** (blocked on `CONFLICTING` rebase over merged PR `#2` + `SHA256SUMS` regeneration + Q2 status preservation + 4 concrete factual/comment fixes) |

---

## 1. Ready-to-Post Corroboration Comments — `Foundation-0/ramanujan` (`main @ fc78be08`)

*(Baseline repo checks at `fc78be08`: `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS` (`23` files, `0` bare asserts, `0` leaks); `tests/run_all.py` passes bit-identically across `-I -B`, `-I -O -B`, `-I -B -W error` with `Bundle SHA-256: a62ebad9fb02c933d0a114e237bbec98a89be34d0654e58cb7c5908bd3ac2e58`; `python3 -m ramanujan verify --json` is bit-identical across `-B`, `-O -B`, `-B -W error` with SHA-256 `092a7151e32718e99d280675796795538d1975f84022f42740727634c17d9efe`. All four issues below are confirmed live on `fc78be08`.)*

### Comment for `Foundation-0/ramanujan#2` (*numpy is a hard import, the zero-dependency claim is false*)

Confirmed live on `main @ fc78be08`:

- Blocking `numpy` (`sys.modules["numpy"] = None`) causes `import ramanujan.cli` to crash immediately with `ModuleNotFoundError: import of numpy halted` at `ramanujan/btz_graphs.py:35` (imported eagerly at `ramanujan/cli.py:17`), preventing even `ramanujan list` or `ramanujan verify --module pgl2_mellin` from running.
- Meanwhile `pyproject.toml:5,10` declares `dependencies = []` ("Exact zero-dependency pure-stdlib verification instruments") and `tests/run_all.py:11` repeats "Zero third-party dependencies".
- Cleanest fix: lazy-import `btz_graphs` in `cli.py` and move `import numpy as np` inside `btz_graphs.py` Part C2 (so `list` and the 3 pure-stdlib modules `mock_shadows`, `pgl2_mellin`, `sums_mixers` truly run with zero third-party deps), and either declare `numpy` under `[project.optional-dependencies]` (`sampled = ["numpy"]`) or in `dependencies` while updating `pyproject.toml` and `tests/run_all.py` docstrings to match.

### Comment for `Foundation-0/ramanujan#3` (*CLI sets verified without reading all_passed*)

Confirmed live on `main @ fc78be08` — and the blind spot is even slightly wider than `sums_mixers`:

- Live repro: stubbing `cli._MODULES["sums_mixers"]` to return `{"all_passed": False}` still produces `receipts["sums_mixers"]["verified"] == True`, `bundle["all_verified"] == True`, and exit code `0` (`ramanujan/cli.py:85-99`).
- **Important fail-closed caveat for the fix:** inspecting all four modules' return payloads at `fc78be08` shows:
  - `sums_mixers.run_all_pillars()` returns `"all_passed": True` (`float_count=11`),
  - `pgl2_mellin.run_all()` returns **no top-level `all_passed` key**, never raises on `False` nested pillar booleans, and hardcodes `"epistemic_status": "VERIFIED"` (`L1032`),
  - `btz_graphs.run_all()` (`float_count=30`) and `mock_shadows.run_all_probes()` (`float_count=0`) raise via `require()` internally and return no top-level `all_passed` key.
- Therefore, checking `payload.get("all_passed", True) is True` in `cli.py` would still fail open whenever a module omits `"all_passed"` (including `pgl2_mellin`!). Recommend adding an explicit computed top-level `"all_passed"` conjunction to every module (checking every nested boolean in `pgl2_mellin` rather than hardcoding `"VERIFIED"`), requiring `payload.get("all_passed") is True` (default `False`!) in `cli.py:run_verify`, and returning exit code `1` from `cli.main` when `not bundle["all_verified"]`.

### Comment for `Foundation-0/ramanujan#4` (*BTZ Part C is sampled float, not exact zero-float*)

Confirmed live on `main @ fc78be08`:

- `btz_graphs.run_all()` emits **`30` float fields** in JSON (from Part C2's `np.random.default_rng(20260401)` `30,000`-sample $G$ estimator and `400 x 24` Gaussian quantization benchmark at `btz_graphs.py:903-984`, guarded with float tolerances `1e-12`, `1e-6`, `1e-9`), and `sums_mixers.run_all_pillars()` emits **`11` diagnostic float fields** (`strict_zero=False`).
- Although `cli.py:42-43` honestly labels `btz_graphs` as `oracle_class="exact+sampled+anchor"` and `strict_zero_json_floats=False`, **`cli.py:88` still hardcodes `"exact_math_zero_floats": True`** for all four modules unconditionally, and `pyproject.toml:5` / `btz_graphs.py` top framing mix zero-float exact claims with Part C2's sampled float benchmark.
- Recommend tying `exact_math_zero_floats` (or renaming to `strict_zero_floats`) to `strict_zero and float_count == 0`, clearly isolating Part C2 as sampled float64 in `btz_graphs.py` and `README.md`, and optionally adding a pure-exact `--exact-only` mode that skips Part C2.

### Comment for `Foundation-0/ramanujan#5` (*Mellin scale equivariance check cannot fail*)

Confirmed live on `main @ fc78be08` — plus a second near-tautology right above it in the same function:

1. **`ramanujan/pgl2_mellin.py:1000-1004` (exact tautology):**
   - `mellin_scale_equiv` evaluates `a * b == b * a` and `a * (1 / c) == a / c` in `Fraction` for `a = (s-1)!`, `b = lam_m ** (-s)`, `c = lam_m ** s`. Both conjuncts are field axioms in $\mathbb{Q}$ and cannot fail for any nonzero `lam_m` and any integer `s`.
2. **Additional catch right above at `ramanujan/pgl2_mellin.py:970-991` (`rmt_families`):**
   - `rmt_families` constructs `(phi_fn, taylor_fn)` by hand, where e.g. `"binomial_1_plus_x_neg_3_2"` literally defines `taylor_fn(n)` as `Fraction((-1) ** n, factorial(n)) * _falling_poch_ratio(Fraction(3, 2), n)`, repeating line 989's `Fraction((-1) ** n, factorial(n)) * phi_fn(n)` verbatim instead of computing `[x^n] f(x)` independently from power-series arithmetic.
- **Concrete non-tautological replacement in pure $\mathbb{Q}$:**
  - Compute Taylor coefficients `[x^n] f(x)` independently via power-series ops (e.g. `_exp_neg_series`, `ps_mul`/`ps_inv`, and series dilation `[x^n](D_lam f) = lam^n * [x^n] f`), extract $\phi_\lambda(n) = (-1)^n n! [x^n](D_\lambda f)$, and verify the Mellin moment recurrence $M\{e^{-\lambda x}\}(s) = \frac{s-1}{\lambda} M\{e^{-\lambda x}\}(s-1)$ (base $M\{e^{-\lambda x}\}(1) = 1/\lambda$, integrated by parts directly) against $\Gamma(s)\,\phi_\lambda(-s) = (s-1)!\,\lambda^{-s}$ and against $\lambda^{-s} M\{e^{-x}\}(s)$, plus a negative control with a perturbed scaling exponent that must evaluate `False`.

---

## 2. Ready-to-Post Review Body — `Moissanite-Labs/MDE#3` (`REQUEST_CHANGES`)

Disciplined research write-ups and honest epistemic tagging (`verified` / `source claim` / `proposed`) across Q1–Q4 and Q6. Verified the PR branch locally at `34fa15f71d84`:

- `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` on all 9 changed files: **`PASS`** (`0` leaks, `0` bare asserts, `0` safety findings; `0` `.github/workflows/` changes; `mep/` and `v0.1/` untouched).
- Offline suites on the PR tree: `unittest` **`51/51` OK**, `v0.1/test_fixtures.py` **`11` OK (`1` skipped)**, `python3 -m mep.integrity --root . --verify` **`65/65` OK** (`unlisted_files: []`) across `-B`, `-O -B`, and `-B -W error`.
- Prototype `docs/research/prototypes/2026-11-18-lexicase-anchor-gate.py`: deterministic and bit-identical across all 3 isolated `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`, stdout SHA-256 `02f2143d9499a8f7...`), matching all non-epsilon metrics (`||W0||_F = 18.548`, budget `9.274`, attack `1.798` / `5.492` / `1/4`, honest B1 `4.637e-1` / `4/4`, B2 `4.637` / `4/4`, stepping-stone C `3.811e-2` / `9.915e-2` / `3/4`; machine-epsilon null-space residuals vary slightly by BLAS: `7.478e-16` / `7.407e-15` here vs `5.72e-16` / `5.89e-15` in the note).

Requesting changes for one merge blocker plus four concrete factual/comment fixes:

### Blocker
1. **Rebase onto `main` (`af4e1d1a`, post-PR `#2`) and regenerate `SHA256SUMS`:**
   - PR `#3` currently reports `CONFLICTING` / `DIRTY` against `main` because merged PR `#2` (`dawe_gpatch`) also edited **`CHANGELOG.md`**, **`docs/OPEN-QUESTIONS.md`** (marking Q2 `"in review"` in `ecd14b8`), and **`docs/research/INDEX.md`**.
   - Additionally, `main @ af4e1d1a` currently fails `mep.integrity --verify` (`4` mismatched files + `6` unlisted files from PR `#2`). Rebasing `#3` onto `main`, preserving Q2's updated status in `docs/OPEN-QUESTIONS.md`, and regenerating `SHA256SUMS` with `python3 -m mep.integrity --write --root .` will resolve both the merge conflicts and the manifest drift in one clean pass.

### Concrete Factual & Comment Fixes
2. **Stale contradicting comment in `docs/research/prototypes/2026-11-18-lexicase-anchor-gate.py:83-86`:**
   - Lines 83–86 still say *"The large one shows the failure mode plainly: key leakage stays ~0 while near-boundary anchor behavior degrades"*, whereas after switching to the percentile difficulty ladder (`L40`), `B2` actually outputs **`anchors = 4/4 Tier1 PASS Tier2 PASS`** (matching the header at `L12-13` and the note at `L34`). Please update that comment so code and output agree.
3. **Arithmetic precision on `(37, 191)` in `docs/research/2026-11-18-anchor-gated-load-verification.md:25`:**
   - $T(37) = 37 \times 38 / 2 = \mathbf{703}$, and $703 \bmod 256 = \mathbf{191}$ (1-byte `uint8` wraparound). Worth stating `T(37) mod 256 = 191` explicitly so readers do not read `(37, 191)` as an exact integer triangular number.
4. **Two overstated `verified` claims regarding `Moissanite-Labs/spliceware`:**
   - `docs/research/2026-11-18-merkle-cell-delta-binding.md:23` tags **`verified`**: *"the ARX sponge is invertible-free and deterministic across platforms for integer ops"*. In `spliceware`'s C11 code (`v1_genesis.c:33`, `v2_adaptive_loop.c:62`, `v3_evogenesis.c:106,114`), words are read/copied in **native host endianness** (and via packed `uint64_t *` casts in v1/v2), so the hash is deterministic on same-endianness hosts only — not across big- vs little-endian platforms until explicit little-endian serialization is used.
   - `docs/research/2026-11-18-homologous-splice-and-adaptive-priors.md:23` tags **`verified`**: *"The v2 substrate compiles clean and runs"*. On Linux GCC 16.2 (`-std=c11` without `-D_DEFAULT_SOURCE`), `v2_adaptive_loop.c:419` fails with `error: implicit declaration of function 'usleep'` (clean on macOS clang or Linux with `-D_DEFAULT_SOURCE`).
5. **Two-Zone Airlock / `siliconcordat/mde#8` alignment note (non-blocking, for Q3/Q2 next steps):**
   - If canary anchors are bundled inside `_meta` by the delta producer (Zone A), a malicious producer can optimize a rank-$k$ delta directly against those public anchors (echoing your honest caveat at `L38`/`L46`). For a true blinded Zone-B load gate (and canonical float-free envelope checks along the lines of `siliconcordat/mde#8`), the host should evaluate **host-held/blinded canaries** alongside any producer-supplied structural metadata.

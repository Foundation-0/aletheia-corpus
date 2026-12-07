# Siliconcordat Stack Draft PR Reviews (`loom#7`, `loom#9`, `mde#8`, `warp#14`)

> Read-only clean-room collaborator audits across 4 unreviewed (`revs=[]`) `@orda-aska` Draft PRs on `siliconcordat/*` (zero GitHub writes or repository mutations performed).
> Audited with `aletheia v2.0.0` (`audit-check --strict-ancestors --safety-scan`) and offline self-contained test replays across isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) plus standard modes (`-B`, `-O -B`, `-B -W error`).
> **Toolchain disclosure:** `cargo`/`rustc` are not installed on this audit host; `siliconcordat/mde#8` (`tests/zone_canon_vectors.rs`) was audited line-by-line alongside live execution of `vectors/run_vectors.py`, `--mutate`, and `sha256sum -c SHA256SUMS`.

## 1. Summary Matrix

| PR | Head SHA (pinned) | State / Merge | Diffstat / GHA | Aletheia v2.0.0 (`--strict-ancestors --safety-scan`) | Offline Tests | Recommended Action |
| --- | --- | --- | --- | --- | --- | --- |
| `siliconcordat/loom#7` | `64c797d30da167db74df7196685c45db3dd22797` | `OPEN` Draft / `MERGEABLE` | `+2,454/-3` (`5` files) / `0` GHA | **`PASS`** (full repo: `19` files, `6` `.py`, `0` findings) | `67/67` (`-B`, `-O -B`, `-B -W error`); `53/53` `verify_inertia.py` (`-I -B`, `-I -O -B`, `-I -B -W error`); `--report` sizes exact | **`COMMENT`** (approval-grade once undrafted; align `inertia_cert.frac` with `margin_cert.frac` canonical lowest-terms) |
| `siliconcordat/loom#9` | `b2c5c33a3dbd486cbad0c6524391fc5cfc2400f8` | `OPEN` Draft / `MERGEABLE` | `+4,070/-3` (`4` files) / `0` GHA | **`PASS`** (full repo: `18` files, `5` `.py`, `0` findings) | `50/50` (`-B`); `36/36` `verify_gate_contracts.py` & `gatecheck.py --self-test` (`-I -B`, `-I -O -B`, `-I -B -W error`); `--report` `18/18` lines byte-exact | **`COMMENT`** (must-fix crash bug before undrafting: `gatecheck.py:242-244` `ZeroDivisionError`/`ValueError`/`OverflowError` in `leaf_mutants` -> `Engine.r3()`; minor prose dup at `docs/09:568-569`) |
| `siliconcordat/mde#8` | `3c8e5a267b570b6e5b0b2c2febe61700631cddfb` | `OPEN` Draft / `MERGEABLE` | `+753/-0` (`5` files) / `0` GHA | **`PASS`** (all `5` PR-touched files, `0` findings; untouched fixture `broken_syntax.py` excluded) | `sha256sum -c SHA256SUMS` `39/39 OK`; `run_vectors.py` `7 accept, 10 reject, 0 failures` (3 `-I` modes); `--mutate` `5` float failures `exit 1` (3 `-I` modes); Rust audited line-by-line (`cargo`/`rustc` absent) | **`COMMENT`** (approval-grade once undrafted; optional extra vectors + depth cap/`HashSet` if Rust parser is promoted to `src/`) |
| `siliconcordat/warp#14` | `ef7c292d7beba0eddebaba418488d66fc836f964` | `OPEN` Draft / `MERGEABLE` | `+118/-10` (`7` files) / `0` GHA | **`PASS`** (all `7` PR-touched files, `0` findings; `3` pre-existing bare asserts in untouched test files) | `unittest` `61` tests `OK (skipped=1)` (`-B`, `-O -B`, `-B -W error`); `pytest` `57 passed, 30 subtests passed` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`REQUEST_CHANGES`** (must-fix **HIGH** fail-open bug: `cli.py:67` & `verifier.py:85-87` coerce `null`/`0`/`""`/`[]`/`{}` -> `False`, silently disabling Stage-1 adapter hashing!) |

---

## 2. Pinned File SHA-256 Receipts

- **`siliconcordat/loom#7 @ 64c797d30da1`:**
  - `README.md`: `d0240ff750106023c16d80ee620d73280eb35d4a1632d1a820a3b4ac6da5e33c`
  - `docs/10-exact-inertia-certificates.md`: `93f007c5370065952a0729587c04e06dcd4c5bf68bee209ba34eea4ccf1d0f02`
  - `scripts/inertia_cert.py`: `f1b188f120a8b01aa6ff9e4b36dab42897e107964fa6328b2a5a8ac46fcafede`
  - `scripts/margin_cert.py`: `0721fbe36548ebf52c27c70db557d92c39572dc6bf27b00c655d344ac0bf5cfc`
  - `scripts/verify_inertia.py`: `9ebcc6c9b0a1db0b4810849482fad8e9637cead05cdae689783c31ed2f0a84c0`
- **`siliconcordat/loom#9 @ b2c5c33a3dbd`:**
  - `README.md`: `5472fbede603d7ba2219876e523d4db709e5c7d3563e4579b678dd5b4b18f1cf`
  - `docs/09-gate-contracts.md`: `3f0b59273f534a3762e184f0def3cc1dd13a68aede15272562a1b0cfd2db3ced`
  - `scripts/gatecheck.py`: `cddaa58665890770f5b7be3ad582a783ee527c4de1898e4529e548d65f493ca3`
  - `scripts/verify_gate_contracts.py`: `e1de970783b796a740bb9d6ae3e9714d713f42e050632d22345cda0360a1cb42`
- **`siliconcordat/mde#8 @ 3c8e5a267b57`:**
  - `SHA256SUMS`: `20bf370ee3183537fc9c446a95ec3ca05e39390ed7389701b2bd330d09839dec`
  - `tests/zone_canon_vectors.rs`: `2aded83421209d4f0515d15582b068838e672db7252da69439b404e3b8ebe7e6`
  - `vectors/README.md`: `a818afbdc536c73cde190b1337971eada569cf2509c8d1a24ef73a5908beada1`
  - `vectors/run_vectors.py`: `fb84234030a0581bc021991cf45c7f20e9dfa02f9d5595416ea2c78d703be0aa`
  - `vectors/zone-canon-v0.json`: `725358287e66cd9a9773afee832a292f3ac965c3fe8544375ff6a755d555bd24`
- **`siliconcordat/warp#14 @ ef7c292d7beb`:**
  - `src/warp_modeld/cli.py`: `50dde4f311cad688811acbeed6d2e794c4cf4450f8a6c4dd5ab21efcbc24195e`
  - `src/warp_modeld/verifier.py`: `48b56db0e680e0714daba63da12bf14498587243729e8fd892721e4811274e72`
  - `tests/helpers.py`: `72a7e931e5dc0bafc8d44ef00d12c2076cbcd0357bdcb1467f765a83fb3c002b`
  - `tests/test_adapter_file_required.py`: `70b229480354384ff85a8f145beec142eb29b381b771e556b0ffa7ad15cc4e6c`
  - `tests/test_end_to_end_daemon.py`: `b58f5f381c491968ef3544b62337645197cded553362ac3968e2368ec31ddd47`
  - `tests/test_lattice_state_isolation.py`: `84a21b8b4795eade51b83afb389dbb2c001deff7d0e7ace1efefb70aa9d7a2f7`
  - `tests/test_weft_zone_alignment.py`: `260e30f1c50a75954ab836162f8d0ebcb60a510a36d68fedfdfe88ee68157047`

---

## 3. Ready-to-Post Collaborator Reviews

### 3.1 `siliconcordat/loom#7` (`COMMENT` while Draft — Approval-Grade)

```markdown
Clean-room audit of `64c797d30da1` (`+2,454/-3` across 5 files, 0 workflow changes).

### Verified Locally
- **Hygiene & static scan (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** `PASS` across the full snapshot (19 files, 6 Python files, 0 bare `assert`s, 0 CRLF, 0 safety findings).
- **Full 4-suite `unittest` (`verify_math.py`, `verify_convergences.py`, `verify_lattice.py`, `verify_inertia.py`):** `Ran 67 tests — OK` across all 3 modes (`-B`, `-O -B`, `-B -W error`).
- **Isolated `scripts/verify_inertia.py`:** `Ran 53 tests — OK` across all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
- **`scripts/verify_inertia.py --report` (`-I -B`):** Reproduced the exact certificate byte sizes and inertias quoted in `docs/10-exact-inertia-certificates.md:355-360` (`r=4`: `2,077` B `(4, 0, 0)`, `r=8`: `10,056` B `(8, 0, 0)`, `r=16`: `56,943` B `(16, 0, 0)`, `r=32`: `353,164` B `(32, 0, 0)`).
- **Soundness review (`inertia_cert.py` & `margin_cert.py`):** Pure-`Q(i)` `P M P* = L D L*` identity check, `block_inertia` (`inertia_cert.py:84-92`: with `b != 0` and `det = a*c - |b|^2 >= 0`, `a*c > 0` guarantees `a + c != 0`), overlapping-block rejection, `margin_cert.py` diagonal non-negative `D` check, and Weyl / Frobenius margin checks are all sound, with clean guard-removal mutants and clear claim-status tagging throughout `docs/10`.

### Minor Non-Blocking Polish Items
1. **Rational spelling mismatch between `inertia_cert.py` and `margin_cert.py`:**
   - `scripts/margin_cert.py:32,52-60` strictly enforces canonical lowest-terms `p/q` (`CANON = re.compile(r"-?(0|[1-9][0-9]*)/[1-9][0-9]*")` plus `s != "-0/1" and gcd(p, q) == 1`), rejecting `"-0/1"`, `"0/2"`, `"00/1"`, and `"2/4"`.
   - `scripts/inertia_cert.py:16,42-47` uses `NUM = re.compile(r"-?[0-9]+/[1-9][0-9]*")`, which currently accepts all four non-canonical spellings (`"-0/1"`, `"0/2"`, `"00/1"`, `"2/4"`).
   - While `margin_cert.py:12` notes `inertia_cert.py` was left unchanged and `docs/10-exact-inertia-certificates.md:386` says *"Ours reads that form now"*, tightening `inertia_cert.frac` to the same canonical check (single lowest-terms spelling, no `"-0/1"`, no leading zeros) removes the format divergence between the two checkers and aligns directly with the R3 single-spelling rule in `loom#9`.
2. **Programmatic non-`str` input (`scripts/inertia_cert.py:74-81`):** `parse()` catches `(ValueError, RecursionError)` but not `TypeError`, so calling `inertia_cert.check(None)` or `margin_cert.check(None)` from Python raises `TypeError` instead of `CertError` (the CLI path always reads a `str`, so library-only).
3. **`README.md` rebase coordination:** Both `#7` (`README.md:29,33-35,42-45`) and `#9` edit the `Research Documents` table and `Check the Math` block (easy rebase once one lands).

Core math, exact checkers, and tests are solid — ready to approve once undrafted (with item 1 optionally tightened).
```

---

### 3.2 `siliconcordat/loom#9` (`COMMENT` while Draft — Fix Concrete Crash Bug in `gatecheck.py` Before Undrafting)

```markdown
Clean-room audit of `b2c5c33a3dbd` (`+4,070/-3` across 4 files, 0 workflow changes).

### Verified Locally
- **Hygiene & static scan (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** `PASS` across the full snapshot (18 files, 5 Python files, 0 bare `assert`s, 0 CRLF, 0 safety findings).
- **`scripts/gatecheck.py --self-test`:** `SELF-TEST OK` (`leaky`: `R1 fail 5, R2 fail 9, R3 fail 11, R4 fail 2, R5 fail 2`; `strict`: all `pass 0`) across all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
- **`scripts/verify_gate_contracts.py`:** `Ran 36 tests — OK` (including all 32 harness sabotages going red) across all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`), plus `Ran 50 tests — OK` across all 4 repo suites (`verify_math`, `verify_convergences`, `verify_lattice`, `verify_gate_contracts`) under `-B` and `14/14 OK` for the 3 sibling suites under `-B -W error`.
- **`scripts/verify_gate_contracts.py --report` (`-I -B`):** All 18 output lines match `docs/09-gate-contracts.md:644-661` byte-for-byte.

### Concrete Bug to Fix Before Undrafting
1. **Uncaught `ZeroDivisionError` / `ValueError` / `OverflowError` crash in `scripts/gatecheck.py:242-244` (`leaf_mutants` -> `Engine.r3()`):**
   ```python
   if re.fullmatch(r"-?\d+/\d+", v):
       n, d = map(int, v.split("/"))
       out += [("rational-as-decimal-string", format(float(Fraction(n, d)), ".17g"), False)]
   ```
   Because `Engine.r3()` (`scripts/gatecheck.py:409-412`) calls `leaf_mutants(v)` on every string leaf of every **rejected** fixture before filtering `lab not in SAME_VALUE`, passing any rational gate whose rejected fixture set includes a zero-denominator or huge-digit control (for example, `loom#7`'s own `zero_denominator` `"1/0"` or `entry_past_digit_limit` `"1/" + "9"*5000`) crashes the harness:
   - `leaf_mutants("1/0")` -> `ZeroDivisionError: Fraction(1, 0)` (reproduced end-to-end: `Engine.r3()` on a minimal strict gate with `Fixture("zero-denom", '{"val":"1/0"}')` aborts with `ZeroDivisionError`)
   - `leaf_mutants("1/" + "9"*5000)` -> `ValueError` (Python's 4,300-digit integer string limit)
   - `leaf_mutants("1" + "0"*400 + "/1")` -> `OverflowError: integer division result too large for a float`

   **Suggested fix (`scripts/gatecheck.py:242-244`):**
   ```python
   if re.fullmatch(r"-?[0-9]+/[0-9]+", v):
       try:
           n, d = map(int, v.split("/"))
           if d != 0:
               out += [("rational-as-decimal-string", format(float(Fraction(n, d)), ".17g"), False)]
       except (ValueError, ZeroDivisionError, OverflowError):
           pass
   ```
   Adding a regression fixture with `"1/0"` in `verify_gate_contracts.py` will pin this cleanly.

### Minor Polish
2. **Duplicate consecutive sentence in `docs/09-gate-contracts.md:568-569` (§9 item 3):**
   - L568: *"A sharper design, named in the record, would hold the room to think equal across arms and read a decimal as a number."*
   - L569: *"The record names a sharper design that gives every arm the same room to think. That design needs its own preregistration and has not been run."*
   These two lines repeat the same point and can be merged into one sentence.
3. **`README.md` rebase coordination:** Already noted in the PR description (overlaps `#7` and `#5`).

Otherwise the conformance harness, sabotage suite, exact rational proofs, and goodness-of-fit / Ising decimation verification are extraordinarily thorough and reproducible.
```

---

### 3.3 `siliconcordat/mde#8` (`COMMENT` while Draft — Approval-Grade)

```markdown
Clean-room audit of `3c8e5a267b57` (`+753/-0` across 5 files, 0 workflow changes, no behaviour change to `src/zone_manifest.rs`).

### Verified Locally
- **Hygiene & static scan (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** `PASS` on all 5 PR-touched paths (`SHA256SUMS`, `tests/zone_canon_vectors.rs`, `vectors/`), 0 bare `assert`s, 0 CRLF, 0 safety findings.
- **Checksums:** `sha256sum -c SHA256SUMS` passed `39/39 OK` (including all 4 new entries).
- **Python reference runner (`vectors/run_vectors.py`):** Passed `python: 7 accept, 10 reject, 0 failures` (`exit 0`) across all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
- **Negative control (`vectors/run_vectors.py --mutate`):** Failed all 5 float reject cases (`float_small_0.00001`, `float_small_1e-05`, `float_1e16`, `float_1e+16`, `float_zero_point_zero`), printing `python: 7 accept, 10 reject, 5 failures` (`exit 1`) across all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
- **Adversarial Python edge probes on `run_vectors.canon()`:** Verified accept of raw `0x7F` (`b'{"a":"\x7f"}'`), raw `U+FFFF` (`b'{"a":"\xef\xbf\xbf"}'`), and short/lowercase control escapes (`b'{"a":"\\b\\f\\n\\r\\t\\u000b\\u001f"}'`); verified `Reject` on `-9007199254740992` (`-2^53`), escaped duplicate keys (`{"a":1,"\u0061":2}`), lone high/low surrogates (`\ud800`, `\udc00`), and `-Infinity`.
- **Rust runner (`tests/zone_canon_vectors.rs`, 499 lines) — toolchain note:** `cargo`/`rustc` are not installed on this audit host, so `cargo test --test zone_canon_vectors` was not executed here; `tests/zone_canon_vectors.rs` was audited line-by-line instead. Every rule clause (`LIMIT = (1i128 << 53) - 1`, `-0` rejection, float/exponent/leading-zero rejection, post-unescape duplicate-key rejection, surrogate-pair decoding + lone-surrogate rejection, UTF-8 byte-order == code-point key sorting, raw UTF-8 including `0x7F`, and `< 0x20` short/`\u00xx` escaping) matches `vectors/run_vectors.py` exactly.

### Non-Blocking Suggestions (If Expanding Vectors or Promoting the Rust Parser)
1. **Additional cross-language vectors (extending the PR description's list):** Adding reject vectors for `-9007199254740992` (`-2^53`), `Infinity`/`-Infinity`, lone high & low surrogates (`\ud800`, `\udc00`), escaped duplicate keys (`{"a":1,"\u0061":2}`), and leading zeros (`01`, `-00`), plus an accept vector exercising `\b`, `\f`, `\r`, `\t`, and lowercase hex `a`–`f` escapes (`\u000b`, `\u001f`), would pin every boundary directly in `zone-canon-v0.json` for downstream layers (`warp`, `exo`).
2. **Production hardening note for `tests/zone_canon_vectors.rs`:** Fine as a test-only vector runner, but if this custom parser/encoder is later adapted into `src/zone_manifest.rs`, add an explicit nesting-depth cap to recursive `P::val()` (`L71-134`) and `enc()` (`L261-296`) to prevent call-stack overflow on deeply nested untrusted input, and replace the $O(n^2)$ duplicate scan `m.iter().any(...)` (`L91`) with a `HashSet`/`BTreeMap`.
3. **Python library nit (`vectors/run_vectors.py:50-67`):** `canon(None)` raises uncaught `TypeError` instead of `Reject` (only relevant if imported programmatically).

Clean, minimal, well-scoped proposal for `#7` — ready to approve once undrafted (with `cargo test --test zone_canon_vectors` confirmed on a Rust host/CI).
```

---

### 3.4 `siliconcordat/warp#14` (`REQUEST_CHANGES` — High-Severity Fail-Open Type-Coercion Bug)

```markdown
Clean-room audit of `ef7c292d7beb` (`+118/-10` across 7 files, 0 workflow changes).

### Verified Locally
- **Hygiene & static scan (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** `PASS` on all 7 PR-touched files (0 bare `assert`s, 0 CRLF, 0 safety findings).
- **`unittest` (`PYTHONPATH=src python3 <flags> -m unittest discover -s tests`):** `Ran 61 tests — OK (skipped=1)` across all 3 modes (`-B`, `-O -B`, `-B -W error`).
- **Isolated `pytest` (`-o pythonpath=src -q --ignore=tests/test_live_llama_smoke.py`):** `57 passed, 30 subtests passed` across all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`; expected `PytestConfigWarning` under `-O`).
- **Stage-1 gate placement:** Confirmed `verifier.py:402-405` fails closed before any `POST` reaches `llama-server` and records a signed ledger rejection receipt (`test_end_to_end_daemon.py:299`), while scoping `#11` (binding hashed path to server-loaded path) cleanly out of this PR.

### Blocking Issue (Must Fix Before Undrafting)
1. **[HIGH] Fail-open truthiness coercion on `require_adapter_file` (`src/warp_modeld/cli.py:67` & `src/warp_modeld/verifier.py:85-87`):**
   - `src/warp_modeld/cli.py:67`:
     ```python
     require_adapter_file=bool(cfg.get("require_adapter_file", True)),
     ```
   - `src/warp_modeld/verifier.py:85-87`:
     ```python
     require_adapter_file: bool = True,
     ...
     self.require_adapter_file = require_adapter_file
     ```
   - **Reproduced live against `MockLlamaServer`:** Any falsy non-boolean JSON value in the daemon config (`"require_adapter_file": null`, `0`, `""`, `[]`, `{}`) — or passing `None`, `0`, `""`, `[]`, `{}` directly to `WarpModeld(...)` — coerces to `False` and **silently disables Stage-1 adapter byte hashing**, mounting an unhashed bundle (`adapter_path=None`, `adapter_file_verified=False`)! Conversely, malformed strings `"false"` or `"0"` silently coerce to `True` instead of failing closed on invalid configuration. (This is the exact `bool-as-int` / `bool-as-string` / `null` R3 type-confusion class highlighted in `loom#9`.)
   - **Required fix:** Enforce strict boolean typing (`type(val) is bool`) in **both** `_cmd_serve` (`src/warp_modeld/cli.py:67`) and `WarpModeld.__init__` (`src/warp_modeld/verifier.py:87`), raising `ValueError("require_adapter_file must be a bool")` on any non-bool value (`None`, `0`, `1`, `""`, `"false"`, `[]`, `{}`), with unit tests covering those negative inputs in `tests/test_adapter_file_required.py`.
   - *(Adjacent note: pre-existing `cli.py:48` `require_localhost=bool(cfg.get("require_localhost", True))` shares the same `bool(None) == False` pattern and is worth tightening too.)*

### Non-Blocking Suggestion
2. **Make opt-out state observable (`src/warp_modeld/verifier.py:131-169`):** Neither `WarpModeld.status()` (`L147-169`) nor `identify_checkpoint()` (`L131-145`) currently reports `require_adapter_file`. Exposing `"require_adapter_file": self.require_adapter_file` in `status()` (and/or `identify_checkpoint()`) ensures an auditor querying `wmcp_slot_status` can tell whether a running daemon opted out of Stage-1 byte hashing.
```

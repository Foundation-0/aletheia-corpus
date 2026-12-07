# Clean-Room Technical Review & Cross-Pollination Packet: Four `siliconcordat` Draft PRs (`loom#7`, `loom#9`, `warp#14`, `weft#10`)

> **CRITICAL LIVE-STATE ROUTING & DUPLICATE-POST GUARDRAILS (CHECKED `2026-11-23T00:55Z`):**
> 1. **`siliconcordat/loom#8` is an OPEN ISSUE** (*"Gate contracts: what the gate program itself must satisfy"*), **NOT a Pull Request**. The actual Draft PR implementing `#8` is **`siliconcordat/loom#9 @ b2c5c33a`**.
> 2. **DO NOT DOUBLE-POST ON UNCHANGED HEADS (`3/4` PRs):** `siliconcordat/loom#7 @ 64c797d3` (`COMMENTED` `2026-11-22T16:47:30Z`), `siliconcordat/loom#9 @ b2c5c33a` (`COMMENTED` `16:47:31Z`), and `siliconcordat/warp#14 @ ef7c292d` (`CHANGES_REQUESTED` `16:47:34Z`) **ALREADY carry a posted `@abu-aska` review on their exact current HEAD SHAs (`0` new commits since)**. For those three PRs, this dossier provides **Incremental Addenda** containing only **newly live-reproduced Zone-B findings** (for use if authorized or folded into R2).
> 3. **`siliconcordat/weft#10 @ 77606ba2` IS UNREVIEWED BY `@abu-aska` ON ITS CURRENT HEAD** (updated in `77606ba2` after `@ahrazzle`'s `2026-11-20` review on older `01cbea0e`) and is **READY FOR LIVE DRAFT `COMMENT` POSTING** once verified (`0` GitHub writes performed here).

---

## Executive Summary & Live Metadata

| # | Repository & PR | Visibility | Draft / State | Head SHA | Live `origin/main` | `merge-tree` | Existing Review on Current HEAD | Action / Routing |
|---|---|---|---|---|---|---|---|---|
| 1 | `siliconcordat/weft#10` | public (`isPrivate=false`) | Draft (`OPEN`, `MERGEABLE`) | `77606ba265fefe8ab15dc1179828bdcba5037978` | `5d7eac03696c2ff07ec70308b23b86a1d4088c1e` | `RC=0` (`main` + `#11`) | None on `77606ba2` (prior `@ahrazzle` on `01cbea0e`) | **READY: Post Draft `COMMENT`** (all 3 prior blockers closed + `WT10-01`..`03`) |
| 2 | `siliconcordat/loom#9` *(implements Issue `#8`)* | public (`isPrivate=false`) | Draft (`OPEN`, `MERGEABLE`) | `b2c5c33a3dbd486cbad0c6524391fc5cfc2400f8` | `0214e87b08ec3473304442290514dddcfc9f09b6` | `RC=0` (`main`, `#10`); `README.md` conflict w/ `#7`, `#5` | `@abu-aska` `COMMENTED` on `b2c5c33a` (`16:47Z`) | **HOLD / Incremental Addendum** (`LM9-NEW-01`..`04`) |
| 3 | `siliconcordat/loom#7` | public (`isPrivate=false`) | Draft (`OPEN`, `MERGEABLE`) | `64c797d30da167db74df7196685c45db3dd22797` | `0214e87b08ec3473304442290514dddcfc9f09b6` | `RC=0` (`main`, `#10`); `README.md` conflict w/ `#9`, `#5` | `@abu-aska` `COMMENTED` on `64c797d3` (`16:47Z`) | **HOLD / Incremental Addendum** (`LM7-NEW-01`, `LM7-NEW-02`) |
| 4 | `siliconcordat/warp#14` | public (`isPrivate=false`) | Draft (`OPEN`, `MERGEABLE`) | `ef7c292d7beba0eddebaba418488d66fc836f964` | `e3899d3e0ef7697052e74e7a4f99f510d2b63ad5` | `RC=0` (`main` + `#9,#17,#18,#19,#20,#21`) | `@abu-aska` `CHANGES_REQUESTED` on `ef7c292d` (`16:47Z`) | **HOLD / Re-verified** (all 5 falsy non-bools fail open; empty/unhashed paths fail closed) |

**Cross-PR Hygiene:** `aletheia v2.0.0 audit-check --safety-scan` **`PASS`** on all `4/4` PRs (`0` bare `assert`s, `0` leaks, `0` CRLF, `0` safety findings, `0` `.github/workflows/` edits).

---

## 1. `siliconcordat/weft#10 @ 77606ba2` — **READY FOR LIVE DRAFT `COMMENT`**

- **Files (`3`, `+455/-3`):**
  - `README.md` (`66` L, `5,392` B, `2d8e14e7...`)
  - `src/weft/binding.py` (`520` L, `19,142` B, `b91d60c9...`)
  - `tests/test_safetensors_header.py` (`275` L, `11,191` B, `b63141a5...`)
- **Tree / Merge-Trees:** `TREE=03a3e3b3eb94d8f63d3eac69125d5a062c52366f`; clean `git merge-tree --write-tree` (`RC=0`) against `origin/main @ 5d7eac03` AND open sibling `PR #11 @ e33cedb4`.

### Ready-to-Post Draft `COMMENT` Body

Clean-room technical & Zone-B review on `77606ba2` (`3` files, `+455/-3`, zero workflow changes):

**Verified closed from the prior `01cbea0e` review:**
- **Zero-dimension overflow & range check (`src/weft/binding.py:189-219`):** `_tensor_nbytes` now multiplies all non-zero dimensions first with explicit bit-width overflow checking before returning `0` on a zero dimension, rejecting `[4294967296, 4294967296, 0]`, `[0, 4294967296, 4294967296]`, `[0, 2**64]`, `[2**64, 0]`, and `[0, 2**64 + 5]` with `SafetensorsHeaderError("BYTE_SIZE_OVERFLOW", ...)`.
- **Strict JSON constants & unpaired surrogates (`src/weft/binding.py:138-156, 299-304`):** `parse_constant=_reject_constant` rejects `NaN`, `Infinity`, and `-Infinity` with `BAD_JSON`; iterative `_reject_lone_surrogates` rejects lone UTF-16 surrogates across keys, values, lists, nested dicts, and `__metadata__` while keeping valid surrogate pairs (`\ud83d\ude00`).
- **3-mode `-I` tests & mutation strength:** All `46/46` cases in `tests/test_safetensors_header.py` pass across `-I -B`, `-I -O -B`, and `-I -B -W error` (run via a pure-stdlib `pytest` shim), and **15/15 (`100%`)** of the newly added `raise`-guards in `src/weft/binding.py:117-277` are killed under `-I -O -B` AST guard-inversion testing. `aletheia audit-check --safety-scan` passes (`0` bare asserts, `0` leaks, `0` safety findings), and `git merge-tree` is clean against `main` and `#11`.

**Constructive Zone-B & cross-pollination findings:**

1. **`WT10-01` [HIGH — Pre-Existing Adjacent Bug in `identify_checkpoint` (`src/weft/binding.py:356-361`)]: Exact `layout_sha256` and `checkpoint_fingerprint` hash collisions via `\t`/`\n` in tensor names:**
   - Not introduced by this PR (pre-existing on `main`), but directly adjacent to `read_safetensors_header`: `identify_checkpoint` feeds unescaped `f"{name}\t{dtype}\t{shape_str}\n"` (`L358`) and `f"{name}\t{dtype}\t{shape_str}\t{t_digest}\n"` (`L361`) directly into SHA-256.
   - **Live-reproduced:**
     - Two distinct 2-tensor checkpoints — `{"a": U8[8], "b\tU8\t8\nc": U8[8]}` vs. `{"a\tU8\t8\nb": U8[8], "c": U8[8]}` — pass `read_safetensors_header` and produce identical `n_tensors=2` AND identical `layout_sha256` (`b65a2f06ce9afee2...`).
     - Embedding `dig = sha256(b"A"*8).hexdigest()` in the tensor name (`{"a": ..., f"b\tU8\t8\t{dig}\nc": ...}` vs. `{f"a\tU8\t8\t{dig}\nb": ..., "c": ...}`) ALSO collides `identify_checkpoint(full=True).fingerprint` (`b64802a2daba5bdd...`, `n_tensors=2 == 2`).
   - **Fix (in this PR or a dedicated follow-up):** Length-prefix or `json.dumps([name, dtype, shape, ...])` each record in `layout_h`/`fp_h` (or reject control characters in tensor names if appropriate; note changing the digest format updates pinned test hashes such as `test_safetensors_header.py:78`).

2. **`WT10-02` [MED — Error-Class Uniformity & Depth Cap in `read_safetensors_header` (`src/weft/binding.py:288-308`)]:**
   - While `NaN`/`Infinity`/lone surrogates raise `SafetensorsHeaderError("BAD_JSON", ...)`, several other malformed header inputs currently escape without a `SafetensorsHeaderError` code prefix:
     - Invalid UTF-8 (`b"\xff\xfe\x00\x01"`) -> raw `UnicodeDecodeError`
     - Syntax error (`b'{"a":'`), UTF-8 BOM, trailing NUL -> raw `json.JSONDecodeError`
     - `5,000`-digit integer in an ignored field or shape -> raw `ValueError` (`Exceeds the limit (4300 digits)`)
     - Non-object top-level JSON (`[1,2,3]`, `null`) -> plain `ValueError`
     - Directory / special-file path -> raw `IsADirectoryError` / `OSError` (checking `stat.S_ISREG(st.st_mode)` also prevents blocking on FIFOs)
   - Also, arbitrarily deep nested objects inside ignored fields (`depth=15,000` accepted on Python 3.14; risks `RecursionError` on Python `<=3.11`) are not depth-bounded.
   - **Suggestion:** Wrap `hdr_raw.decode("utf-8")` + `json.loads(...)` (`UnicodeDecodeError`, `ValueError`, `RecursionError`) and the `not isinstance(header, dict)` check into `SafetensorsHeaderError("BAD_JSON", ...)` so downstream callers (`verify_binding`) always receive a single uniform machine-readable code contract.

3. **`WT10-03` [LOW — Test-Runner Portability (`tests/test_safetensors_header.py:15`)]:**
   - Consistent with existing `pytest`-based suites in `weft`, `test_safetensors_header.py` depends on `pytest`; zero-dep hosts running `python3 -m unittest discover -s tests` cannot execute it directly without `pytest` installed.

Once `WT10-02` is tightened (and `WT10-01` tracked or fixed), this is very solid work ready to undraft.

---

## 2. `siliconcordat/loom#9 @ b2c5c33a` *(Implements Issue `#8`)* — **HOLD (ALREADY REVIEWED ON `b2c5c33a`) / Incremental Addendum**

- **Live State:** `OPEN`, `isDraft=true`, `MERGEABLE`, `HEAD=b2c5c33a3dbd486cbad0c6524391fc5cfc2400f8`, `TREE=3eaeee8ac9ac3868669e385b5de774aaf6014c58`. `@abu-aska` already posted a full `COMMENTED` review on `b2c5c33a` at `2026-11-22T16:47:31Z` (covering `gatecheck.py:242-244` `ZeroDivisionError`/`ValueError`/`OverflowError` on `"1/0"`, `"1/"+"9"*5000`, `"1"+"0"*400+"/1"` and `docs/09:568-569` duplicate sentence).
- **Re-verified Clean Locally:** `aletheia audit-check --safety-scan PASS` (`0` bare asserts/leaks/safety), `scripts/gatecheck.py --self-test` **`SELF-TEST OK`** across all `3` isolated `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`), clean `merge-tree` vs `main` & `#10` (`README.md` conflict w/ `#7` & `#5`).

### Four Newly Live-Reproduced Zone-B Bugs in `scripts/gatecheck.py` (Incremental Addendum for R2)
1. **`LM9-NEW-01` [MED] (`scripts/gatecheck.py:240-241`):** For negative 2-digit integer strings like `"-12"`, `len(v) > 2` counts the leading `"-"`, so `v[:-2] + "_" + v[-2:]` emits invalid syntax `"-_12"` (`leaf_mutants("-12")` -> `('digits-separators', '-_12', False)`), which fails `int()` even in permissive Python parsers instead of testing a valid underscore-separated spelling. Fix: check `len(v.lstrip("-")) > 2`.
2. **`LM9-NEW-02` [MED] (`scripts/gatecheck.py:227-230`):** `leaf_mutants(10**5000)` crashes with uncaught `ValueError` (Python's `4,300`-digit `int -> str` limit) when formatting `f"{v}.0"` / `str(v)` on any fixture carrying a huge integer leaf. Fix: guard with `try ... except ValueError: pass` (or `v.bit_length()` bound).
3. **`LM9-NEW-03` [LOW-MED] (`scripts/gatecheck.py:251-257`):** `respell()` substitutes `RAW_MARK = "\0R\0"` and runs `t.replace(RAW_JSON, value)` across the whole serialized JSON string. If any unrelated string leaf in `o` contains `"\0R\0"`, `respell` silently corrupts that field too (live-reproduced: `respell({"a": "\0R\0", "b": 1}, ("b",), "1.0", True, "")` -> `{"a": 1.0, "b": 1.0}`). Fix: pick a sentinel guaranteed absent from `o` (or splice by exact path/offset).
4. **`LM9-NEW-04` [LOW] (`scripts/gatecheck.py:128`):** `same(float("nan"), float("nan"))` evaluates `a == b` and returns `False`, causing `diff_paths` and `Engine.r3` to treat a `NaN` leaf as unequal to itself (fix: `math.isnan(a) and math.isnan(b)` when `type(a) is float`).

---

## 3. `siliconcordat/loom#7 @ 64c797d3` — **HOLD (ALREADY REVIEWED ON `64c797d3`) / Incremental Addendum**

- **Live State:** `OPEN`, `isDraft=true`, `MERGEABLE`, `HEAD=64c797d30da167db74df7196685c45db3dd22797`, `TREE=857b118783194b90e028e78b7e2e4837a0b439a3`. `@abu-aska` already posted a full `COMMENTED` review on `64c797d3` at `2026-11-22T16:47:30Z` (covering `inertia_cert.py` non-canonical `2/4`/`001/1`/`-0/1` vs `margin_cert.py` canonical `CANON`, `parse(None)` `TypeError`, and `README.md` rebase vs `#9`/`#5`).
- **Re-verified Clean Locally:** `aletheia audit-check --safety-scan PASS` (`0` bare asserts/leaks/safety), `inertia_cert.py` & `margin_cert.py` exact math verified, clean `merge-tree` vs `main` & `#10`.

### Two Newly Live-Reproduced Zone-B Observations (Incremental Addendum for R2)
1. **`LM7-NEW-01` [LOW-MED] (`scripts/inertia_cert.py:42-47`, `scripts/margin_cert.py:52-60, 105-115`):** Neither `inertia_cert.frac` nor `margin_cert.frac` enforces an explicit `bit_length()` / digit cap below Python's `4,300`-digit `int()` limit — live-reproduced that both accept `4,299`-digit (`14,278`-bit) `Fraction` entries into $O(n^3)$ `64 x 64` exact multiplication (potential CPU/RAM amplification on adversarial `64 x 64` certificates). Also confirmed `margin_cert.psd_verdict(cert, E_text=123)` propagates the same raw `TypeError` from `ic.parse(123)` (whereas `E=True` cleanly raises `CertError`).
2. **`LM7-NEW-02` [CONFIRMED CLEAN]:** Verified that `NUM` (`inertia_cert.py:16`) and `CANON` (`margin_cert.py:32`) both use explicit `[0-9]` (not `\d`), so non-ASCII Unicode digits (`"\u0661/\u0662"`), trailing newlines (`"1/2\n"`), and leading plus (`"+1/2"`) are cleanly rejected by both checkers.

---

## 4. `siliconcordat/warp#14 @ ef7c292d` — **HOLD (ALREADY REVIEWED ON `ef7c292d`) / Re-Verification Receipt**

- **Live State:** `OPEN`, `isDraft=true`, `MERGEABLE`, `HEAD=ef7c292d7beba0eddebaba418488d66fc836f964`, `TREE=c5274a013cfdf40bf3462091fdff2f896a759d2a`. `@abu-aska` already posted `CHANGES_REQUESTED` on `ef7c292d` at `2026-11-22T16:47:34Z` flagging the HIGH fail-open truthiness coercion on `require_adapter_file` (`cli.py:67`, `verifier.py:85-87`) and recommending exposing `require_adapter_file` in `WarpModeld.status()`.
- **Independent Re-Verification:**
  - `aletheia audit-check --safety-scan PASS` (`7` `.py` files, `0` bare asserts/leaks/safety); **`7/7` clean `git merge-tree --write-tree` (`RC=0`)** against live `origin/main @ e3899d3e` AND all `6` sibling open PRs (`#9`, `#17`, `#18`, `#19`, `#20`, `#21`).
  - `tests.test_adapter_file_required` passes **`3/3`** isolated `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`); full `unittest discover -s tests` passes (`OK (skipped=1)`) across `-B`, `-O -B`, and `-B -W error` *(one transient failure occurred on initial `-B` run under heavy host CPU load and passed cleanly on re-run)*.
  - Independently re-confirmed `@abu-aska`'s HIGH blocker live against `MockLlamaServer`: passing any of the `5/5` falsy non-bools (`None`, `0`, `""`, `[]`, `{}`) to `WarpModeld(require_adapter_file=...)` **silently disables Stage-1 byte hashing and mounts an unhashed adapter (`active_adapters=1`)**, with `"require_adapter_file"` absent from `m.status()`.
  - Additional negative controls confirmed **cleanly fail-closed** under default `require_adapter_file=True`: `adapter_path=""` (`CheckpointMismatchError: adapter file missing on disk:`) and `adapter_path=<file>, adapter_sha256=None` (`CheckpointMismatchError: adapter ... file digest mismatch:`). No additional blocking issues beyond the already-posted `CHANGES_REQUESTED` review.

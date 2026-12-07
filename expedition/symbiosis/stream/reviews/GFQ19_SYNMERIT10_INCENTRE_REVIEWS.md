# Collaborator PR Reviews: `gfq-codes#19`, `synmerit#10`, `incentre-lattices#105` & `#109`

> Read-only clean-room collaborator audits across 4 open PRs (`0` GitHub writes or repository mutations performed).
> Audited with `aletheia v2.0.0` (`audit-check --strict-ancestors --safety-scan`) and offline self-contained test replays across isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) plus Node `v26.13.1` (`node --test`, `npm run conformance`).

## 1. Summary Matrix

| PR | Head SHA (pinned) | Author / State / Merge | Diffstat / GHA | Aletheia v2.0.0 (`--strict-ancestors --safety-scan`) | Offline Verification | Recommended Action |
| --- | --- | --- | --- | --- | --- | --- |
| `Foundation-0/gfq-codes#19` | `7310a39ef5b010e0834999dd68049fe4e2099214` | `@zero-aska` / `OPEN` non-draft / `MERGEABLE` | `+41,684/-0` (`33` files) / `0` GHA | `README.md` **`PASS`**; `results/gf789-delsarte-table-scan/` **`FAIL`** solely on `crlf_count: 3` (`3` CSVs) + `1` global-RNG warning (`spot_check_live.py:22`); `0` bare asserts/leaks/safety | `tools/SHA256SUMS` `2/2 OK`; `unittest` `22/22 OK` (3 modes); `verify.py` (all 5 checkers on `1,519` certs), `verify_cells.py`, `test_corrupt.py` (`6/6 OK`) across 3 `-I` modes; independent generating-function proof of **`122/122`** base certs `PASS` | **`COMMENT`** (approval-grade exact math; fix `PROOF.md:76` GF(9) `Gap before` label `13,213` vs `13,284`, convert 3 CSVs to LF, and close `open()` handles) |
| `Moissanite-Labs/synmerit#10` | `317684ccde3d23edac388918a331497e3416395d` | `@abu-aska` / `OPEN` Draft / `MERGEABLE` (`clean`) | `+104/-1` (`4` files) / `0` GHA | **`PASS`** across all `4/4` PR files (`0` findings) | Node `v26.13.1`: `node --test` **`30/30 pass`**, `npm run conformance` **`PASSED`**; exact twisted-Edwards group law verifies all `8` torsion points | **`COMMENT`** (while Draft — already has `@ahrazzle` `APPROVED` without local run; 1-line hardening recommended to reject non-canonical `y >= p` for non-torsion keys too!) |
| `Foundation-0/incentre-lattices#105` | `31f3c565c7465500ac2dd5c8c75f7e1aa55ddc1f` | `@orda-aska` / `OPEN` Draft / `MERGEABLE` | `+1,657/-0` (`6` files) / `0` GHA | **`PASS`** (`6` files, `3` `.py`, `1` `.json`, `0` findings) | `SHA256SUMS` `5/5 OK`; `tools/test_build_certificates.py` `22/22 OK`; `rigidity_exact.py --check` (`29` controls) & `modp_check.py` (`27` controls) & `--corrupt` (`RC=1`) across all 3 `-I` modes; `test_rigidity_exact.py` `22/22 OK` under `-I -B` (`-I -O -B` hit `timeout=600` under shared load, exposing bare-`Popen` leak!) | **`COMMENT`** (approval-grade exact math; fix `Popen` orphan/FD leak on timeout at `test_rigidity_exact.py:134-139` before undrafting) |
| `Foundation-0/incentre-lattices#109` | `97f5252c4e152ef54ea915115ccf21a5c30d5588` | `@orda-aska` / `OPEN` Draft / `MERGEABLE` | `+940/-0` (`5` files) / `0` GHA | **`PASS`** (`5` files, `2` `.py`, `0` findings) | `SHA256SUMS` `4/4 OK`; `universal_rigidity_check.py` bit-identical SHA-256 `909d305555f66b6f...`, `test_universal_rigidity.py` `15/15 OK`, & `--corrupt` `RC=1` across all 3 `-I` modes; Propositions 1–6 verified algebraically | **`COMMENT`** (approval-grade once undrafted; resolve undefined symbol `T` in `README.md:39,41` vs `PROOF.md`) |

---

## 2. Pinned File SHA-256 Receipts

- **`Foundation-0/gfq-codes#19 @ 7310a39ef5b0` (key files):**
  - `README.md`: `e67d9471342047c0e765b69bc74c89109b27e5439b09aa8bebac395809fe49c9`
  - `results/gf789-delsarte-table-scan/PROOF.md`: `deb85a27fe85f13875cdecfc7406a264cb1e811b65372c419b6d855667613fa4`
  - `results/gf789-delsarte-table-scan/certificate.json`: `8c43aac3039176e5ac201caa772ef8a4e3487b18a8ff52a5e32b5f818e1dad8b`
  - `results/gf789-delsarte-table-scan/summary.json`: `db2ba52e22a5ba34f6b10049ac1c699e4ea1646de45986fb09589520f7f806de`
  - `results/gf789-delsarte-table-scan/base_cells.csv`: `cc759a7a36076996325b1dd4504aed43009cb7850cb2fc4badc53bcdd67f67e8`
  - `results/gf789-delsarte-table-scan/improved_cells.csv`: `f498c608a7ee0ec142542144c2180ff7e8d0ff71bdb62d66691f7412877907a9`
  - `results/gf789-delsarte-table-scan/settled_cells.csv`: `99bd690f4bc1a1bc0c3d9fefeaef3fdfcfe8a7d76473edcf473881d06460e87f`
  - `results/gf789-delsarte-table-scan/verify.py`: `ea8f9ab964f4887f623fa524a75520eb488b275a6686bced3ddd1e19d4cd32b7`
  - `results/gf789-delsarte-table-scan/verify_certs.py`: `5869f8d3162d0117c6f96805ca935a6e46262fc5daffc909805b00cab467da44`
  - `results/gf789-delsarte-table-scan/verify_binomial.py`: `3e27bffd5c49656fa13592ace23f9123eb6b8c6f8d85e71d5228b26a3b05edb1`
  - `results/gf789-delsarte-table-scan/verify_cells.py`: `fa95124c27597e559fd9354a256573b2bfedf2159f76a9f6440743006e463861`
  - `results/gf789-delsarte-table-scan/delsarte_independent.py`: `ea5b047d351f24332483cb2181cb8e120581bac68ef3881889d48547addc752a`
  - `results/gf789-delsarte-table-scan/test_corrupt.py`: `8ecef27a2225744ae6bf1990ef0de6265350c194aa5f23c56e7fc0fd51f05cee`
  - `results/gf789-delsarte-table-scan/codes_stats.py`: `0d34307004b8a0fc9b61315da7c0f89538d839552857133bcbef3decaf227231`
  - `results/gf789-delsarte-table-scan/spot_check_live.py`: `b5534c348bb62210ebeaab2a5427788e9c9a99ba40ea02e469d278940f126b14`
- **`Moissanite-Labs/synmerit#10 @ 317684ccde3d`:**
  - `docs/protocol.md`: `a9f81df7a3759cb0c9034555a20d86f856cbdbb00d44e779ff6e07f229990193`
  - `src/protocol.mjs`: `4ed11f236b4abb1c6b55158d87a90fed5b37e74d6a010b28a48359df8acf8353`
  - `test/protocol.test.mjs`: `98a41a87b6f9154c4f15fab6f950dcc3c7bd98c56e41c5874e88cba528d9b584`
  - `web/verify.mjs`: `7671faed06ae83a585ebfe8f3fc8c53005342bf689c612cd2ce8175e0658fe2b`
- **`Foundation-0/incentre-lattices#105 @ 31f3c565c746`:**
  - `results/rigidity-exact-replay/README.md`: `8bbac014a94515b7480cec57e8133816be8a95b7ec92c22d6f6abde8f40ca805`
  - `results/rigidity-exact-replay/SHA256SUMS`: `0fea0f2e0b446d5099a4f7f3f3c5f719cf88a5e098c1cd62f4642af981039cc1`
  - `results/rigidity-exact-replay/exact_counts.json`: `179c0d623282e0613ecd1649daa20ba963cf21f04389ffe71824b2fcf60860eb`
  - `results/rigidity-exact-replay/modp_check.py`: `2eecb730260793f696af07122e5890bd17409114cef22b5b19376ce894f8d813`
  - `results/rigidity-exact-replay/rigidity_exact.py`: `5084811a896dc5ae2c084bc2b1cabde3ca3bc686ebb22b524294f53913312d4b`
  - `results/rigidity-exact-replay/test_rigidity_exact.py`: `da2bf5c4e11d28a891fa7173a5df29eacbe1ffd2b08f1d6bc146b96b135448c8`
- **`Foundation-0/incentre-lattices#109 @ 97f5252c4e15`:**
  - `results/rigidity-universal/PROOF.md`: `076bab5aee63549247c826059df0e86aabebcd45aa80de0aac4d5b78b78659b4`
  - `results/rigidity-universal/README.md`: `57ad12a356f13b5c1b7639359a01ecd38afda844adc9ba8087d76ed0ad9fa70`
  - `results/rigidity-universal/SHA256SUMS`: `e133ca7aab3b04af3a412de3db961e36a88f50963cd294101fde20f809343b92`
  - `results/rigidity-universal/test_universal_rigidity.py`: `a5dc93d2767eeef09a7a9f779e21a2155b5b0ccdaad97c629e4676e695d4f3fb`
  - `results/rigidity-universal/universal_rigidity_check.py`: `ff1c7700059e23669bba31a36aa06fb73ee5546a4d448e7c7d36f997475b9645`

---

## 3. Ready-to-Post Collaborator Reviews

### 3.1 `Foundation-0/gfq-codes#19` (`COMMENT` — Approval-Grade Exact Math; 1-Line `PROOF.md` Wording Fix + Minor Hygiene Polish)

```markdown
Clean-room audit of `7310a39ef5b0` (`+41,684/-0` across 33 files, 0 workflow changes, locked checkers untouched).

### Verified Locally
- **Locked checkers:** `sha256sum -c tools/SHA256SUMS` passed (`2/2 OK`: `check_bound.py`, `check_bound_independent.py`).
- **Repository test suite (`unittest discover -s tests`):** `Ran 22 tests — OK` across all 3 modes (`-B`, `-O -B`, `-B -W error`).
- **All 1,519 certificates across all 5 exact checkers (`verify.py`):** Passed (`RC=0`) across `-I -B`, `-I -O -B`, and `-I -B -W error` (all 5 checkers report `1519` pass + `bookkeeping passes`).
- **Bookkeeping & corruption controls:** `verify_cells.py` (`GF(7): 94/94/12`, `GF(8): 1408/1408/62`, `GF(9): 1377/916/48`, `[56,12,39]` & `[57,12,40]` present, `18` prior statements verified) and `test_corrupt.py` (`Ran 6 tests — OK`) both pass across all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
- **Independent zero-shared-code check (all 122 base certificates):** Independently verified every certificate listed in `base_cells.csv` (`122/122`) using exact integer polynomial multiplication for the Krawtchouk generating function $(1 + (q-1)z)^{n-x}(1 - z)^x$: all `122/122` have exact `int` coefficients with `a_0 > 0`, `a_j >= 0`, `f(0)/a_0 == size_bound < q^k`, and `f(x) <= 0` for every integer `d <= x <= n`.
- **Static hygiene (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** `0` bare `assert`s, `0` leaks, `0` syntax/JSON errors, `0` safety findings across all 33 PR files (see minor CRLF & RNG notes below).

### Small Items Worth Tightening Before Merge
1. **GF(9) `Gap before` prose label mismatch (`results/gf789-delsarte-table-scan/PROOF.md:74,76`):**
   - `PROOF.md:76` states *"The gap is the displayed upper bound minus the displayed lower bound, summed over those entries"*, while `codes_stats.py:27` actually sums `table_self_closure_upper - lower` (`13,213 -> 12,209`, `7.6%`).
   - Because 70 of the 916 GF(9) entries have `table_upper > table_self_closure_upper` (`PROOF.md:56`), summing the raw displayed bound `table_upper - lower` gives `13,284 -> 12,209` (`8.1%`) rather than `13,213` (`GF(7)` `950 -> 856` and `GF(8)` `23,857 -> 22,177` are unchanged since both have `0` stale rows).
   - `table_self_closure_upper - lower` is the cleaner metric (it does not credit LP for pre-existing table inconsistency), so updating `PROOF.md:76` to say *"the self-consistent table upper bound (`table_self_closure_upper`) minus the displayed lower bound"* makes the prose match `codes_stats.py:27` exactly.
2. **CRLF line endings in the 3 CSV files:** `base_cells.csv`, `improved_cells.csv`, and `settled_cells.csv` have `\r\n` endings (from Python `csv.writer` default `lineterminator="\r\n"` in `codes_stats.py:29` and `scan/analyze.py:52`). Switching to `lineterminator="\n"` keeps the directory uniformly LF.
3. **Unclosed `open(...)` handles under `-W error` & minor script hygiene:**
   - `verify_certs.py:37`, `verify_binomial.py:10`, `delsarte_independent.py:45`, and `codes_stats.py:4,29` use bare `open(...)` without `with`, emitting `ResourceWarning: unclosed file` on stderr under `python3 -I -O -B -W error`.
   - `verify.py:29` launches child checkers with `[sys.executable, str(program), ...]` without forwarding `-I`/`-O`/`-B`/`-W` flags.
   - `codes_stats.py:29` overwrites `settled_cells.csv` in the current working directory as a side effect of printing stats.
   - `spot_check_live.py:20,22` uses module-global `random.seed(20261115)` / `random.sample(...)` rather than a local `random.Random(20261115)`.
   - `verify_binomial.py:12-16` omits `len(a) <= n + 1` and `1 <= d <= n` bounds checks (already guarded by the other 4 checkers).

The mathematics, certificate integrity, honest scoping of `DRAFT-note-to-maintainer-NOT-SENT.md`, and five-checker replay are all rock-solid — ready to approve once the `PROOF.md:76` wording (and optionally the LF/handle nits) are cleaned up.
```

---

### 3.2 `Moissanite-Labs/synmerit#10` (`COMMENT` while Draft — 1-Line Hardening Strongly Recommended Before Undrafting)

```markdown
Clean-room audit of `317684ccde3d` (`+104/-1` across 4 files, 0 workflow changes, `mergeable: clean` against `main @ 4b1a9e1c`).

### Verified Locally
- **Hygiene & static scan (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** `PASS` across all 4 PR files (`docs/protocol.md`, `src/protocol.mjs`, `test/protocol.test.mjs`, `web/verify.mjs`), `0` findings.
- **Test suite & conformance (Node `v26.13.1`):** `node --test` passed `30/30` (`0` failures), and `npm run conformance` passed (`8` independent checks, `6` rejection checks).
- **Exact Ed25519 torsion verification:** Independently verified via exact affine twisted-Edwards arithmetic ($-x^2 + y^2 \equiv 1 + d x^2 y^2 \pmod p$, $p = 2^{255} - 19$) that `{0, 1, p - 1, ORDER8_Y, p - ORDER8_Y}` accounts for all `8` torsion points (1 of order 1, 1 of order 2, 2 of order 4, 4 of order 8), confirming `ORDER8_Y` and `SMALL_ORDER_Y` are algebraically complete.

### Concrete Hardening Catch (1-Line Fix Recommended Before Undrafting)
1. **Non-canonical `y >= p` encodings for non-torsion points still pass `publicKey()` / `weakKey()` (`src/protocol.mjs:108-119`, `web/verify.mjs:55-60`):**
   - `docs/protocol.md:11` states *"Noncanonical encodings fail. Keys that encode one of the eight small-order Ed25519 points also fail, in any encoding..."*
   - Both `smallOrder(raw)` (`src/protocol.mjs:108-113`) and `weakKey(raw)` (`web/verify.mjs:55-60`) already decode `y` (sign bit cleared) into a `BigInt`, but then test only `SMALL_ORDER_Y.has(y % FIELD)` instead of also rejecting `y >= FIELD`.
   - **Reproduced live on Node `v26.13.1`:** For a non-torsion curve point with `2 <= y <= 18` (e.g. `y = 3`, where `p + 3 < 2^255`), the non-canonical 32-byte encoding `encodeY(p + 3, 0)` passes `smallOrder(raw)`, `createPublicKey()`, `crypto.subtle.importKey()`, AND **`createRecord()`** — allowing a non-canonical participant key `koinos:ed25519:...` (`y = p + 3`) to be registered inside a signed `project.created` record!
   - **Minimal 1-line fix:** Reject `y >= FIELD` right where `y` is already decoded in both `src/protocol.mjs:112` (`if (y >= FIELD || SMALL_ORDER_Y.has(y))` or a separate `Noncanonical actor key` error) and `web/verify.mjs:59` (`y >= p || weakY.includes(y)`), plus add a `y = p + 3` test case to `test/protocol.test.mjs`. That closes all 19 non-canonical `y >= p` encodings consistently across every OpenSSL / WebCrypto build while still blocking every non-canonical torsion encoding (`p`, `p + 1`).

Great fix for `#9` and clean independence between `src/protocol.mjs` and `web/verify.mjs`.
```

---

### 3.3 `Foundation-0/incentre-lattices#105` (`COMMENT` while Draft — Approval-Grade Exact Math; Fix `Popen` Leak in Test Harness Before Undrafting)

```markdown
Clean-room audit of `31f3c565c746` (`+1,657/-0` across 6 files in `results/rigidity-exact-replay/`, 0 existing files or workflows touched).

### Verified Locally
- **Hygiene & static scan (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** `PASS` (`6` files, `3` Python files, `1` JSON file, `0` bare `assert`s, `0` CRLF, `0` leaks, `0` safety findings).
- **Checksums & repo build tests:** `python3 -I -B tools/sha256check.py results/rigidity-exact-replay/SHA256SUMS` passed (`5 checksums OK`); `python3 -B tools/test_build_certificates.py` passed (`Ran 22 tests — OK`).
- **Exact `Q(i)` replay (`rigidity_exact.py --check`):** Passed identically across all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`): `rigidity-exact-replay: stored file matches (n = 2..8; 29 controls rejected)`.
- **Independent mod-`p` replay (`modp_check.py`):** Passed across all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`): `modp_check: OK (n = 2..8; primes 1000000009, 998244353, 2013265921; 27 controls rejected)`.
- **Corrupt controls:** Both `modp_check.py --corrupt` and `rigidity_exact.py --corrupt --nmax 4` exited `1` across all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
- **Unit tests (`test_rigidity_exact.py`):** Passed `Ran 22 tests — OK` under `-I -B` (see timeout/subprocess-leak catch below under shared CPU load).

### Concrete Test-Harness Bug to Fix Before Undrafting
1. **Orphan subprocess & pipe-FD leak on timeout (`results/rigidity-exact-replay/test_rigidity_exact.py:134-139`):**
   ```python
   cmd = [sys.executable, "-I", "-B"]
   good = subprocess.Popen(cmd + [str(HERE / "rigidity_exact.py"), "--check"], ...)
   bad = subprocess.Popen(cmd + [str(copy / "rigidity_exact.py"), "--check"], ...)
   good_out, bad_out = good.communicate(timeout=600), bad.communicate(timeout=600)
   ```
   - **Reproduced live under `-I -O -B` on a shared-CPU host:** Launching two simultaneous full `n = 2..8` `Q(i)` `Fraction` recomputations caused `good.communicate(timeout=600)` to raise `subprocess.TimeoutExpired`. Because `good` and `bad` are created without a `with` block or `kill()`/`wait()` handler, **both child processes were leaked still running** (`ResourceWarning: subprocess ... is still running`), 4 pipe file descriptors remained unclosed (`ResourceWarning: unclosed file`), and `TemporaryDirectory` deleted `copy` while `bad` was still executing inside it.
   - **Suggested fix:** Use `subprocess.run(...)` (which kills and reaps automatically on timeout and closes pipes) or wrap both `Popen` handles in `with` + `try/except subprocess.TimeoutExpired` killing and waiting on both. Even cleaner: `bad` does not need a second full `n = 8` recomputation if the `--check` comparison helper is tested directly, or running `good` and `bad` sequentially via `subprocess.run` avoids doubling peak CPU contention.

### Minor Non-Blocking Polish
2. **Interpreter flags not forwarded in `test_rigidity_exact.py:42,134`:** Child processes are invoked with hardcoded `["-I", "-B"]`, so running the test file under `-O` or `-W error` does not pass those flags through to the spawned `rigidity_exact.py` / `modp_check.py` subprocesses.
3. **Minor nits:** `modp_check.py:138` computes `ii = sqrt_mod(p - 1, p)` and checks `ii*ii % p == p - 1`, then never uses `ii` (`L145` uses random elements of `GF(p)`); `rigidity_exact.py:342,345` calls `read_text()`/`write_text()` without explicit `encoding="utf-8"`.

The exact `Q(i)` and mod-`p` mathematics, honest limit scoping, and 29+27 must-fail controls are solid — ready to approve once the `Popen` cleanup at `test_rigidity_exact.py:134-139` is fixed and the PR is undrafted.
```

---

### 3.4 `Foundation-0/incentre-lattices#109` (`COMMENT` while Draft — Approval-Grade; 1-Line Doc Fix)

```markdown
Clean-room audit of `97f5252c4e15` (`+940/-0` across 5 files in `results/rigidity-universal/`, 0 existing files or workflows touched).

### Verified Locally
- **Hygiene & static scan (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** `PASS` (`5` files, `2` Python files, `0` bare `assert`s, `0` CRLF, `0` leaks, `0` safety findings).
- **Checksums:** `python3 -I -B tools/sha256check.py results/rigidity-universal/SHA256SUMS` passed (`4 checksums OK`).
- **Exact checker (`universal_rigidity_check.py`):** Exited `0` with **bit-identical stdout** (`sha256: 909d305555f66b6fc46a0cb72c9559ee5f3505200ed2640b84693a79193c9e0f`) across all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
- **Unit tests & corrupt control:** `test_universal_rigidity.py` passed `Ran 15 tests — OK` and `universal_rigidity_check.py --corrupt` exited `1` across all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
- **Proof & algorithm audit (`PROOF.md` & `universal_rigidity_check.py`):**
  - Propositions 1–6 read cleanly and verify by hand (including the fixed-lattice sum-of-squares form in Prop. 5, the direct energy argument in Prop. 6, and the free-lattice stress tensor `S = diag(4 c r_i)` in §6: $4 c^2 r_i + 4 c(1 - c) r_i = 4 c r_i$).
  - Exact diagonal-pivot PSD test `psd_rank()` (`universal_rigidity_check.py:78-99`) is sound for symmetric rational matrices (zero diagonal pivot must have an all-zero row/column by Cauchy-Schwarz; nonzero off-diagonal implies a negative $2 \times 2$ principal minor).

### Minor Doc Catch to Fix Before Undrafting
1. **Undefined symbol `T` referenced in `results/rigidity-universal/README.md:39,41`:**
   - `README.md:39` lists `S = T` in the Part D summary table, and `README.md:41` states *"The symbols S, T, W and Omega(0) are defined in PROOF.md."*
   - However, `T` (computed as $\sum_e \omega_e l_e \otimes L_e$ in `universal_rigidity_check.py:359,366`) never appears anywhere in `PROOF.md` (which defines `S = sum_e omega_e l_e kron l_e` and `S = diag(4 c r_i)` at `L96-98`).
   - Either add a one-line definition of `T` in `PROOF.md` §6, or change `S = T` in `README.md:39,41` to `S = diag(4 c r_i)` and remove `T` from L41.

Clean, self-contained, honestly scoped proofs and exact checks — ready to approve once `README.md:39,41` is reconciled and the PR is undrafted.
```

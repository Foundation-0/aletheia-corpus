# External & Deterministic Delta-2 Audit Report — `AUDIT-QUOTIENT-LP-S154-DELTA2`

- **Audit ID / Queue Item:** `AUDIT-QUOTIENT-LP-S154-DELTA2` (Queue `#8`, `#3983`)
- **Repository / Branch / Commit:** `publish/quotient-lp-bounds-exact-farkas-delsarte` (`feat/exact-farkas-delsarte-certificate-bench`, `HEAD = ff7ef14a7466fec15cac452a9ba53a8b8fe3afd5`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T17:56:00Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via **`muse 1.4.25` (`muse-wonder-full-1.0`, `--reasoning-effort high`)** (`10,065 B`), with every finding cross-checked against `verify_exact_farkas_delsarte.py`, `REPORT.md`, `tests/test_exact_farkas_delsarte_bench.py`, and `.github/workflows/verify.yml`, plus live deterministic, mutation (`268/268`), AST `BoolOp` (`61/61`), AST-bypass, energy-regex, ReDoS, and symlink tamper probes in an isolated `/dev/shm` clone (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`7` Files)

| File | SHA-256 |
|---|---|
| `studies/exact_farkas_delsarte_bench/README.md` | `93c6d1b7633f64c2b20b9af005d71c728340c72185fd2fc3dc369cc43a74fe17` |
| `studies/exact_farkas_delsarte_bench/REPORT.md` | `5ef58a5aca04f2595ac50377504cf2792bcacca67fdf83a826bae7af99ff79f7` |
| `studies/exact_farkas_delsarte_bench/exact_farkas_delsarte_certificate.json` | `29d44be839d5df2f392805133265e8c07799c217a43cdd665bc8f97dc433dca5` |
| `studies/exact_farkas_delsarte_bench/test_exact_farkas_delsarte_r5.py` | `a71742e39cac9cfb1a6a3d1da31defb97d6d4fa0e00c9fc50c85742482fbac28` |
| `studies/exact_farkas_delsarte_bench/verify_exact_farkas_delsarte.py` | `8e183e5d15473b4ca7b16fea30626ae71ca9886f6cc5a00e29d6b1b0741ab09b` |
| `studies/exact_farkas_delsarte_bench/wallclock_benchmark_receipt.json` | `0b82f05db8ab0d68d61ef2d7e66efeaa0639cde85b9edac572699290afc6324f` |
| `tests/test_exact_farkas_delsarte_bench.py` | `9eac753be76eaa5c7f7027f60fb7c685a033454e031fd4af83c717dbc88f3ada` |

---

## 2. Deterministic & Mutation Gate Results

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `--check exact_farkas_delsarte_certificate.json --require-pinned` produced bit-identical output (`SHA-256 = a4e10a0204d4e85ca532f72a8558afc01e47974e77153ae699f050e6f007cab1`).
- **Tests:** `Ran 7 tests in 2.468s — OK`.
- **Hygiene & Safety Scan (`aletheia audit-check`):** `PASS` (`leak_count = 0`, `safety_findings_count = 0`).
- **Mutation Testing:**
  - `aletheia mutate`: **`268 / 268` killed** (`0` survived).
  - Whole-file AST `BoolOp` sweep: **`61 / 61` killed**.
- **Large-Int JSON Tamper (`4400`-digit integer):** Exited `RC=2` (`JSON_PARSE_ERROR`).
- **Report Numeric Parity (`REPORT.md` vs JSON Receipts):** All recomputed certificate, benchmark, nanosecond sum (`497,382,822 + 64,974,476 = 562,357,298`), Delsarte dual, `535/4` quotient LP, `-32/113` Farkas ray, and `53-TET` comma figures match verbatim (one table detail: `Exact Delsarte Bound` columns list `dual_obj + 1` without noting the `+1` step in the table header).

---

## 3. Blocking Findings (External Audit + Live Reproductions)

### Finding 1 (HIGH): Symlinked Certificate Exits `RC=0` (`PASS_CERT`) & Zero `O_NOFOLLOW` / `S_ISREG` / Size Caps
- **Locations:** `studies/exact_farkas_delsarte_bench/verify_exact_farkas_delsarte.py:429-456` (`load_strict_json`), `:1133` (`Path(__file__).read_text`), `:1494`, `:1504` (`write_bytes`)
- **Live Reproduction & Mechanics:**
  1. Replacing `exact_farkas_delsarte_certificate.json` with a symlink and running `verify_exact_farkas_delsarte.py --check <sym_cert>` exited **`RC=0` (`PASS_CERT`)**.
  2. `load_strict_json` checks only `path.is_file()` (`:437`, which follows symlinks) followed by unbounded `path.read_bytes()` (`:439`) with zero `is_symlink()`, `O_NOFOLLOW`, `S_ISREG`, or size-cap checks; `--write` (`:1494`) and `--benchmark` (`:1504`) call `.write_bytes(...)`, following symlinks and overwriting targets. Self-audit `Path(__file__).read_text()` (`:1133`) also follows symlinks without `O_NOFOLLOW`.
  3. Additionally, `json.loads(...)` (`:444`) parses arbitrarily deep JSON trees before `check_json_tree_clean(data)` (`:396`, `:455`) enforces `MAX_JSON_DEPTH = 32`.

### Finding 2 (HIGH): Multiple `verify_ast_purity` Escapes (All Live-Confirmed `ALLOWED=True`)
- **Locations:** `studies/exact_farkas_delsarte_bench/verify_exact_farkas_delsarte.py:97-109`, `:318-388`
- **Live Reproductions (`verify_ast_purity(src + "\n" + snippet)`):** Every probe below passed with zero AST errors:
  1. `x = 1 // 2` (`ast.FloorDiv` unchecked; only `ast.Div` is blocked at `:320`).
  2. `x = "%f" % 1` (`ast.Mod` unchecked) and `x = f"{1:.3f}"` (f-string `format_spec` uninspected; only `JoinedStr` inside `Fraction(...)` args is blocked at `:375`).
  3. `x = format(1, ".2f")` (`format`, `divmod`, `round`, `open`, `type` missing from `FORBIDDEN_NAMES` at `:97-100`).
  4. `x = (1).real` and `x = ().__class__.__base__.__subclasses__()` (`.real`, `.imag`, `.conjugate`, `__class__`, `__base__`, `__subclasses__`, `__globals__`, `__format__`, `__floordiv__` absent from `FORBIDDEN_ATTR_NAMES` at `:101-109`).
  5. `from json import loads as l; x = l("1.5")` and `import random; x = random.random()` (`import random/json/os/ast/datetime` allowed, `from`-imports outside `math/fractions/sys/time` ignore `asname` and `*` at `:352-353`, and attribute checks at `:355-360` only match bare `Name` `math`/`sys`/`time`).

### Finding 3 (MED): Energy-Metric Regex Backtracking, Bypasses, & False Positives
- **Locations:** `studies/exact_farkas_delsarte_bench/verify_exact_farkas_delsarte.py:115-137`, `:269`, `:403`
- **Live Reproductions:**
  1. **ReDoS Tail:** `_SEP = r"[^a-z0-9]*"` in `_ENERGY_VALUE_RE` exhibits non-linear backtracking on unmatched delimiter chains: `'1' + '.'*4000` took `0.4373s` and `'1,'*2500` took `0.7078s` (`'watt' + '-'*4000` returned `True` in `0.0014s`).
  2. **Bypasses:** `is_forbidden_energy_value` returns **`False`** on `'energy: 12'` (key `True`), `'power = 45'` (key `True`), and `'rapluj'` (`key = False` too).
  3. **False Positives:** `is_forbidden_energy_value` returns **`True`** on benign notes `'j = 3'` (bare single-letter `j`) and `'3 w/o pinning'` (`(?!/\s)` excludes `w/ `, not `w/o`).

### Finding 4 (MED): `REPORT.md` Scope Overstatements Relative to Code
- **Locations:** `studies/exact_farkas_delsarte_bench/REPORT.md:4, :14-15, :47`; `verify_exact_farkas_delsarte.py:16-28, :429-456, :1283-1307`
- **Details:**
  1. `REPORT.md:4` states `` `int`, `fractions.Fraction`, `math.gcd`, `math.isqrt` only `` while `verify_exact_farkas_delsarte.py:16-28` imports `argparse`, `ast`, `hashlib`, `json`, `re`, `unicodedata`, etc.
  2. `REPORT.md:14` claims hardened AST purity beyond what `verify_ast_purity` enforces (Finding 2), and `:15` credits `load_strict_json` (`:429-456`) with key allowlists that actually live in the callers (`:1159`, `:1401`, etc.).
  3. `REPORT.md:47` states `"1 untimed warm-up per section"`, whereas in the `N=48` Quotient-LP section (`:1283-1307`) only `verify_quotient_lp_sparse_q` and `verify_lp_primal_dual_q` are warmed at `:1284-1285`, not the `fangcheng_solve_z` / `naive_dense_fraction_solve_q` solvers.

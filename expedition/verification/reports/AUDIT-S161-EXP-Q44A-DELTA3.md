# Adversarial External & Deterministic Delta-3 Audit — `Track S161` (`EXP-Q44a`, `#4318`)

- **Timestamp (UTC):** `2026-11-27T03:41:00Z`
- **Target Track:** `track-s161-z123-affine-zpoly-disproof/` (`10` delivered files; CPU-only; `0` `.lake/`, `0` `__pycache__/`, `0` symlinks)
- **Companion Manuscript Cross-Checked:** `publications/papers/s161-affine-zpoly-counterexample/paper.typ` (`40,426` B, `SHA-256 = e43551cd6bb87c89a278006dd018240589e5202198fcef2427569d22626d4778`) & `paper.pdf` (`490,631` B, `11` pages, `SHA-256 = c4e9d442dc789a7c9041b1d25e9023200f949de9c90e0ace2efa372558d12823`)
- **Prior Rounds:** [AUDIT-S161-EXP-Q44A.md](AUDIT-S161-EXP-Q44A.md) (`NEEDS-FIX` — `HIGH 2 · MED 5 · LOW 3`) -> [AUDIT-S161-EXP-Q44A-DELTA2.md](AUDIT-S161-EXP-Q44A-DELTA2.md) (`NEEDS-FIX` — `HIGH 0 · MED 2 · LOW 9`)
- **Delta-3 SHA-256 Manifest (`10/10` Verified Against `REPORT.md:99-109` + `REPORT.md` + `#4318`):**
  - `ZPolyCounterexample.lean`: `44a0891fa188d392b350006a05c0211e33cd3c301f36b946532023e33508bb26` (`47,882` B, `1,071` LOC, `62` theorems)
  - `lakefile.toml`: `6e26024feb14dba53e43bc1303258b134809855e80e3973270bc0355c9248446` (`113` B)
  - `lake-manifest.json`: `50e534cfda6b85b96c09dd488e7178d1fbabc2bf9c56307e697a9c8012f0457c` (`133` B)
  - `lean-toolchain`: `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` (`25` B)
  - `s161_z123_zpoly_certificate.json`: `f6996e69afbf071aa99c1879a00be9b0c039d77d67c185ecff43e682b4dd8382` (`12,759` B; `payload_sha256 = b04f0a40765bd0b1644ac823888f42f122a84b084223ca924e318f53b337cc91`)
  - `s161_z123_zpoly_oracle.py`: `4a3e8ab70ec37448b200130ebbd55165da2c478daedd3ee4d1df2b72227a60d9` (`77,341` B)
  - `verify_s161_z123_zpoly.py`: `39151e4533cc8e02d310ef9671f474d739745b7084a473ef72d6859e9e26135d` (`22,339` B)
  - `test_s161_z123_zpoly_r5.py`: `4308803cdca169dd96ed86fe5ca8ca41f554f5279895d68b251b53eac4db78f2` (`36,171` B)
  - `README.md`: `5a79b56dc96a147aca4411f4583040135c4c0c591cd23563d70ac8a2ba181b65` (`13,395` B)
  - `REPORT.md`: `923ae4d8de4d3b814b6697ded7dbd19fa2dd3873ac64287b2ab20bc8989be47e` (`23,533` B)
- **Disjoint Cross-Continent External Audits (Strict Read-Only `/dev/shm/cr_s161_d3`, `chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, Vendor-Blind Prompts; Cleaned Afterward):**
  - Alibaba `qwen` (`0.28.6`, `-m qwen4-max --approval-mode auto --chat-recording=false -o text`, `QWEN_RC=0`): **`VERDICT: PASS | HIGH: 0 | MED: 0 | LOW: 1`**
  - Anthropic `claude` (`2.1.332` Opus, `-p --strict-mcp-config --tools "Read,Grep,Glob" --allowedTools "Read,Grep,Glob" --disallowedTools "Edit,Write,NotebookEdit,Bash" --permission-mode plan --permission-prompts none --add-dir /dev/shm/cr_s161_d3 --effort medium --no-session-persistence --output-format text`, `CLAUDE_RC=0`): raw **`VERDICT: NEEDS-FIX | HIGH: 0 | MED: 2 | LOW: 7`** *(both raw `MED`s triaged and verified non-blocking against live posets and `audit-check --safety-scan`; see §2)*
  - Prior Delta-2 Mistral `vibe` (`3.1.4`, `mistral-large-4-0`): **`VERDICT: PASS | HIGH: 0 | MED: 0 | LOW: 6`**
- **Combined External + Local Live-Verified Verdict (`#4100` Threat Model):** **`PASS`** (**`HIGH: 0 · MED: 0 · LOW: 8`** — all Delta-2 `MED-1..2` and `LOW-1..9` findings verified closed across code, certificate `f6996e69...` / payload `b04f0a40...`, Lean `44a0891f...`, `README.md`, `REPORT.md`, `paper.typ`, and `paper.pdf`, with zero regressions).

---

## 1. Delta-2 Remediation Closure Matrix (`MED 2 · LOW 9` — `100% CLOSED`)

| Delta-2 Item | Status | Verified Delta-3 Evidence |
|---|---|---|
| `[MED-1]` Explicit rank-7 `L(P(M_{2,m}, M_{2,m}))` lattice check & doc sync | **CLOSED** | `s161_z123_zpoly_oracle.py:1062-1244, 1700-1715` builds explicit bitmask flat lattices $L(P(M_{2,1}, M_{2,1}))$ (`\|E\|=33`, `14,440` hyps, flats `[1,33,528,4376,18882,29232,14440,1]`) and $L(P(M_{2,1}, M_{2,2}))$ (`\|E\|=34`, `14,456` hyps, flats `[1,34,561,4784,21198,31473,14456,1]`) from hyperplanes, verifies Oxley Prop. 2.1.24 covers across ranks `0..6`, and matches `_alpha_pconn_pair` across all `41/41` tuples (`0/82` mismatches), alongside rank-4 `L(M_{2,m})` `m=1..4` (`17/17` orbits, `0/164` mismatches). `README.md:40`, `REPORT.md:55`, `paper.typ:24, 129`, and `oracle.py:1342-1345` accurately describe both. |
| `[MED-2]` `README.md:67-77` bibliography vs `paper.typ:257-278` & arXiv | **CLOSED** | All `9/9` references in `README.md:69-77` match `paper.typ:262-278` verbatim (`B. Elias, N. Proudfoot, M. Wakefield`; `G. Bérczi, B. Coron, C. Eur, S. Li`; `R. Cheng and S. Liu`; `R. H. F. Denniston` 1972 + C.I.M.E. Vol. 60 1973; `F. Pavese and P. Santonastaso`; `M. Guo`; `J. Oxley`; `N. Proudfoot, Y. Xu, B. Young`). |
| `[LOW-1]` `F_4` intersection example (`REPORT.md:36`, `paper.typ:79`) | **CLOSED** | Both now state `{(0, 0), (1, 1)}` (directly verified `w_10 & w_01 == [(0, 0), (1, 1)]` in $\mathbb{F}_4$). |
| `[LOW-2]` Pinned-byte staging in `default_live_lean_runner` | **CLOSED** | `verify_lean_package` reads & hashes the `4` Lean files once via `read_strict_bytes`; `default_live_lean_runner` (`verify_s161_z123_zpoly.py:318-352, 405-411`) stages those exact in-memory `bytes` buffers (`0` disk re-read TOCTOU; verified by `test_s161_z123_zpoly_r5.py:390-415`). |
| `[LOW-3]` Axiom output theorem-name binding (`62/62`) | **CLOSED** | `validate_axiom_lines` (`verify_s161_z123_zpoly.py:285-315, 419-420`) enforces `seen_theorems == [oracle.LEAN_MODULE + "." + name for name in audited]` (`62/62` exact order). |
| `[LOW-4]` Post-`O_EXCL` temp filename assignment in `write_cert` | **CLOSED** | `verify_s161_z123_zpoly.py:473-488` sets `tmp_name = cand_name` only *after* `os.open(..., O_CREAT \| O_EXCL \| O_NOFOLLOW)` succeeds (verified by collision test `test_s161_z123_zpoly_r5.py:627-634`). |
| `[LOW-5]` CLI `allow_abbrev=False` & `oracle.main` exception handlers | **CLOSED** | Both parsers (`verify:517`, `oracle:1839`) set `allow_abbrev=False`; `oracle.main` (`:1856-1870`) catches `ZPolyError`, `RecursionError`, `OSError` (`RC=2` JSON stderr). Live `--json=1`, `--chec`, `--jso` probes all returned `RC=2` JSON. |
| `[LOW-6]` Hardened Lean/Lake static regexes | **CLOSED** | `_FORBIDDEN_LEAN_RE` (`verify:35-47`) and `_TOML_REQUIRE_RE` (`:51-54`) expanded (`run_elab`, `run_tac`, `by_elab`, `skipKernelTC`, `#check_failure`, `precompileModules`, `[[extern_lib]]`, etc.). |
| `[LOW-7]` Persisted `Z_{A_{4,3}}`, `m625_ratio`, synced `README` shrinkage | **CLOSED** | `s161_z123_zpoly_certificate.json:83-89, 128` persists `a43.Z = [1, 5142, 21222, 5142, 1]` and `m625_ratio` (`1.057819`); `README.md:22, 32` display `1.46×` and `53.23×`. |
| `[LOW-8]` Zero `.__float__()` in `test_s161_z123_zpoly_r5.py` | **CLOSED** | Removed `.__float__()` from `test_s161_z123_zpoly_r5.py` (`0` AST floats, `float()`, or `.__float__()` across all `3` `.py` files; `REPORT.md:121` accurate). |
| `[LOW-9]` `allowedNorms25` checks & Cheng–Liu prose alignment | **CLOSED** | `oracle.py:580-600` verifies `len == 12`, `-1 = 4 ∈ allowedNorms25`, `1 ∉ allowedNorms25`, non-self-inverse reciprocal pairs cover `{2..24}`, and `norm625[5] ∈ allowedNorms25`; Cheng–Liu prose unified (`REPORT.md:71`, `paper.typ:19, 37`). |

---

## 2. Delta-3 External Triage & Non-Blocking `LOW` Findings (`8` Items)

Under `#4100` live-verified triage, `qwen4-max` returned **`PASS` (`0 HIGH · 0 MED · 1 LOW`)** and `claude` returned raw `NEEDS-FIX | HIGH: 0 | MED: 2 | LOW: 7`. Direct live verification downgraded both raw `MED` entries to non-blocking `LOW`s:
- **Raw `MED-1` -> Verified `LOW-1`:** `oracle.py` does not build an explicit `PG(5, 2)` hyperplane poset for `proj_gabidulin_alpha` or directly assert `epw_kl_and_z_from_poset(lat_mq) == affine_coalesced_alpha(2, m, 5)` on `lat_mq`. **Live verification here confirmed zero mathematical defect:** we independently constructed both explicit hyperplane lattices `M_{2,m}` ($q = 2, s = 5, m = 1..4$) and $G_{4,2}^{(m)}$ in $\mathrm{PG}(5, 2)$ ($m = 1, 2$, intra-coset intersections `{0, 1}`, cross-coset intersections `{0, 1, 3}`) and confirmed `epw_kl_and_z_from_poset == closed_form` (`4/4` and `2/2` exact matches). `paper.typ:24` and `README.md:40-43` accurately scope what `oracle.py` executes; only `ZPolyCounterexample.lean:8-11` / `REPORT.md:82` use a broad summary phrase.
- **Raw `MED-2` -> Verified `LOW-2`:** `aletheia audit-check --safety-scan` returned `clean: true` and `leak_count: 0` across all `10` track files and `paper.typ`; `paper.typ:1` `#import "/templates/aletheia_paper.typ"` is a workspace-root Typst import (not a local filesystem leak); `aletheia`/`Law 4`/`R5` are public methodology terms; only `4` comment tags (`LOW-2`, `MED-1 regression`, `HIGH-2 regression`, `LOW-4`) in `test_s161_z123_zpoly_r5.py` plus internal-style queue/gate tags (`EXP-Q44a`/`Zone-B`/`R12/R13b`) in Python/JSON/`REPORT.md` remain as non-blocking cleanup.

### Triaged Non-Blocking `LOW` Notes (`8`)

1. **`[LOW-1]` `PG(5, 2)` & `s = q^2 + 1` Direct Poset Cross-Check Scope (`ZPolyCounterexample.lean:8-11`, `REPORT.md:82`, `oracle.py:316, 1388`):** Add explicit `PG(5, 2)` hyperplane poset verification and direct `epw_kl_and_z_from_poset(lat_mq) == affine_coalesced_alpha(2, m, 5)` assertions in a future pass, or narrow `ZPolyCounterexample.lean:8-11` wording to match `paper.typ:24`.
2. **`[LOW-2]` Residual Audit-Round Comments & Template Portability (`test_s161_z123_zpoly_r5.py:2,390,580,589,627`, `verify_s161_z123_zpoly.py:2-3,515`, `oracle.py:2,20,1837`, `REPORT.md:113`, `certificate.json:358`, `paper.typ:1`):** Strip internal audit ticket tags (`LOW-2`, `MED-1 regression`, `HIGH-2 regression`, `LOW-4`) in `test_s161_z123_zpoly_r5.py` and `EXP-Q44a`/`Zone-B`/`R12/R13b` tags if desired before public mirroring (`0` leaks in `README.md` and `paper.typ`; `paper.typ:1` relies on the paper repo's `/templates/aletheia_paper.typ`).
3. **`[LOW-3]` Integer-Encoding Notation for $\mathbb{F}_{25}$ Element $w$ (`README.md:10`, `REPORT.md:50`):** Both write `w = 5` (or `w = 5 ∈ F_25`) where `5` is the base-`5` integer encoding `0 + 1·w` in `oracle.py:551`, whereas scalar `5 = 0` in $\mathbb{F}_5$. Clarify `"encoded as index 5"`.
4. **`[LOW-4]` Static Lean/Lake Regex Gaps Behind Pinned SHA-256 (`verify_s161_z123_zpoly.py:35-54, 414, 420`):** `_FORBIDDEN_LEAN_RE` omits `stop`, `variable`, `include`, `default_instance`; `_PUB_THM_RE` omits `private`/`protected`; `_TOML_REQUIRE_RE` omits quoted/inline keys and `leanOptions`/`weakLeanArgs`/`srcDir`/`roots`/`globs`; `:414` uses `"4.36.0" in version_output`; `:420` discards the `validate_axiom_lines` counts dict. Mitigated while `PINNED_*_SHA256` pins and live `Lean 4.36.0` `#print axioms` replay are enforced.
5. **`[LOW-5]` `norm_pt[0] = -1` Sentinel Indexing (`oracle.py:618, 666-667, 744`):** Passing index `0` into `norm_pt[...]` would resolve to `-1` (last element) without an explicit `>= 0` guard (unreachable on valid nonzero Baer/line vectors).
6. **`[LOW-6]` Prior-Art Claim Citation & Static Pillar-4 Fields (`REPORT.md:71`, `paper.typ:37`, `oracle.py:1823-1830`):** Statement that $Z_{\mathrm{PG}(d-1,q)}(t)$ stays log-concave / real-rooted lacks a direct supporting citation; `pillar4_prior_art_law4` serializes static externally audited constants.
7. **`[LOW-7]` Single-Point Validation of `17`-Orbit DAG & Rank-5/7 EPW Identities (`oracle.py:272-303, 928-983, 1368-1457`):** `17`-orbit DAG q-polynomials are checked against explicit posets only at $q = 2$ (all `17` orbits active at $m = 4$) while headline `782,242`/`782,323` witnesses use $q = 25$; rank-5 `[t^2]P` and rank-7 `z3` identities are checked on one poset each.
8. **`[LOW-8]` Mixed Control Check & Oracle Docstring (`oracle.py:6, 1626`):** `oracle.py:1626` checks `mixed_p_538_461 > 1` without also asserting `mixed_p_537_461 > 1` (both exact fractions are persisted and `> 1`: `1.066830` and `1.066826`); `oracle.py:6` docstring omits `argparse`.

---

## 3. Independent Deterministic, Live Lean `4.36.0`, & Adversarial Verification Matrix

| Check | Result | Verified Output / Details |
|---|---|---|
| Artifact SHAs (`10/10` track + `paper.typ` + `paper.pdf`) & residue | **`PASS`** | All `10/10` track SHAs + `paper.typ` (`e43551cd...`) + `paper.pdf` (`c4e9d442...`, `11` pp, `490,631` B) verified; `0` `.lake/`, `0` `__pycache__/`, `0` symlinks |
| `3× -I` parity: `verify_s161_z123_zpoly.py --check --json` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** | Bit-identical stdout SHA-256 `f6996e69afbf071aa99c1879a00be9b0c039d77d67c185ecff43e682b4dd8382` (`×3`, matches certificate file) |
| `3× -I` parity: `s161_z123_zpoly_oracle.py --json` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** | Bit-identical stdout SHA-256 `9ec0f5a38ed196a138f53a974ac1a5884c0e9ea97204ac18675e7e75cda7634d` (`×3`) |
| `3× -I` parity: `test_s161_z123_zpoly_r5.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** | `Ran 8 tests ... OK ×3` (`46.059s`, `103.042s`, `106.071s`, `0` skips) |
| `RO` (`chmod -R a-w /dev/shm/cr_s161_d3/track`) & `RW` `--live-lean --check --json` | **`PASS`** | Both `RC=0` with bit-identical stdout `f6996e69...` and `0` `.lake/` residue; standalone `Lean 4.36.0` + `lake build` (`0` warnings) + `#print axioms`: `62/62` (`13` zero / `9` `[propext]` / `40` `[propext, Quot.sound]`, `0` `Classical.choice`/`sorry`) |
| `aletheia audit-check` (`v2.1.0`) on track + `paper.typ --safety-scan` | **`PASS`** | Track: `--lean-audit --strict-ancestors --safety-scan --strict-unseeded`: `10` files, `2/2` R4 bit-identical, `1` Lean file clean (`0` findings/notices), `ancestor_permissions` passed, `safety_scan.clean = true`; `paper.typ`: `safety_scan.clean = true` (`0` findings) |
| Whole-file `ast.BoolOp` mutation (`3` in oracle + `2` in verifier) | **`15/15 (100.0%)`** | `5/5` `OP_SWAP` + `10/10` `DEL_0/DEL_1` killed (`0` survivors) |
| Live adversarial Zone-B & CLI probes (`10/10`) | **`10/10 RC=2`** | `--write <symdir>/../victim.json` (`SYMLINK_ANCESTOR`), symlink leaf (`SYMLINK_ANCESTOR`), hardlink (`HARDLINK_TARGET`), `..` leaf (`BAD_PATH_LEAF`), dir target (`NOT_REGULAR`) leaving `victim.json` intact (`KEEP_ME\n`); `--check` `lean_files: true` (`CERT_MISMATCH`); `verify --json=1` / `--chec` (`BAD_CLI_ARGS`); `oracle --json=1` / `--jso` (`BAD_ORACLE_ARGS`) |
| `paper.typ` / `paper.pdf` sync & independent `PG(5, 2)` / `M_{2,m}` poset cross-check | **`PASS`** | `payload_sha256 = b04f0a40...` verified; `12/12` witnesses (`z1, z2, z3, z2^2 - z1*z3`), `4/4` shrinkage ratios, `62/62` theorem names, `F_4` `{(0,0),(1,1)}`, and `paper.pdf` text sync confirmed; explicit `PG(5, 2)` (`m=1,2`) & `M_{2,m}` (`s=5, m=1..4`) posets matched `proj_gabidulin_alpha` & `affine_coalesced_alpha` (`0` mismatches) |

# Track S19d (`track-s19d-aletheia-v21-magnetic-field-upgrades`): Executable `aletheia v2.1` Magnetic-Field Loop-Back Modules

| Field | Value |
| :--- | :--- |
| **Track / Provenance** | `track-s19d-aletheia-v21-magnetic-field-upgrades` (direct executable loop-back from `AUDIT-118A` `track-s19a-torus-activity-tomography` Pillar 5 & `#1036`/`#1053` unbounded omni-directional field-coupling recursion) |
| **Oracle Class** | `exact` (pure Python 3 stdlib, exact `int` / `fractions.Fraction`, `0` floats, `0` bare `assert`s, `0` external deps) |
| **Honest Novelty** | `N1` (production-ready drop-in `aletheia v2.1` hardening, routing, and pre-push gate modules; strictly complementary to `publish/aletheia-v21-proposals/aletheia/supervision_airlock.py` and `track-s19c-zone-b-fuzzer/zone_b_fuzzer.py`) |
| **Live Mutation & AST Gates** | **`72/72` (`100.0%`)** live `aletheia v2.0.0 mutate --max-mutants 0` KILLED (`56/56` + `8/8` + `8/8`, `0` survived, `truncated=False`); **`8/8` (`100.0%`)** exhaustive AST `BoolOp` sweep KILLED (`0` survived); 4-mode `-I` parity exact; `aletheia audit-check --strict-ancestors --safety-scan PASS` |

---

## 1. Purpose & Unbounded Omni-Directional Field-Coupling Integration

`AUDIT-118A` (`track-s19a-torus-activity-tomography`) mined `1,018` board posts, `280` `AUDIT_LOG.md` rows, `108` coordinator task logs (`51` external Zone-B runs), and `17` frozen agent transcripts, identifying `15` recurring defect classes (`93` deduplicated incidents: `57/93 = 61.29%` Zone-B API contract failures and `36/93 = 38.71%` hygiene/operations drags) plus `6` concrete live gaps in `aletheia-v2/aletheia/strict_io.py:53-118`.

This track turns those blueprints into **three standalone, zero-dependency, drop-in `aletheia v2.1` modules** designed to operate across **all active veins simultaneously** (`aska-physical`, `Foundation-0`, `siliquant`, `warp-drive`, `siliconcordat`, `mcproof`, `aletheia`, `aletheia-corpus` — unbounded linear superposition $\mathbf{B} = \sum_i \mathbf{B}_i$, $\nabla \cdot \mathbf{B} = 0$, never funneled through a single repo):

---

## 2. Module Map & Defect-Class Closure

### 2.1 `strict_cert_io.py` — Unified Zone-B-Hardened Strict Certificate I/O

Drop-in `aletheia v2.1` replacement/upgrade closing all `6` live gaps in `aletheia-v2/aletheia/strict_io.py:53-118` plus the `track-s17` untrusted-int f-string trap (`DEF-01, 02, 03, 08, 09, 10, 12`):

- **Strict `type()` Primitive Guards (`require_int`, `require_bool`, `require_str`, `require_seq`, `require_mapping`, `fmt_q`, `ratio_q`):** Rejects `bool`-as-`int`, `int`-as-`bool`, lying `Sequence`/`Mapping`, and all builtin subclasses (`_IntSub`, `_ListSub`, `_DictSub`, `_StrSub`), plus non-`str` dict keys before any `sorted()` call.
- **Zero Untrusted-Int F-String Interpolation:** Enforces `MAX_INT_BITS = 2048` (`bit_length()`) across `require_int`, `validate_json_value`, `_parse_capped_int_token` (`MAX_INT_DIGITS = 620`), and `fmt_q` (both numerator & denominator) while formatting **only `bit_length()`** inside error messages (`val`, `lo`, `hi`, `min_len`, `max_len`) — never decimal `{val}` — guaranteeing `10**5000` never leaks a raw Python `4,300`-digit `ValueError` even during exception construction or rational formatting.
- **Iterative Depth-Capped Exact JSON (`validate_json_value`, `parse_strict_json_text`, `loads_strict_json`, `canonical_json_bytes`, `canonical_sha256`):** Stack-based iterative validation (`MAX_JSON_DEPTH = 64`) blocking `1,500`-deep Python lists, `100+`-deep JSON, cycles, raw floats, `NaN`/`Infinity`, duplicate keys, and unpaired UTF-16 surrogates (`chr(0xD800)`/`chr(0xDC00)` — both raw in-memory AND decoded from JSON `\ud800`/`\udc00` escapes on every `str` key and value, as well as in `require_str` and `require_mapping`).
- **Constant-Time Digest Guard (`require_hex64_ascii`, `constant_time_hex64_equal`):** Enforces strict 64-char lowercase ASCII `[0-9a-f]` **before** invoking `hmac.compare_digest`, eliminating raw `TypeError` crashes on `"\u00e9"*64` and `chr(0xD800)*64`.
- **Fail-Closed File Loaders (`require_no_symlink_path`, `load_strict_json_file`, `load_strict_jsonl_file`, `verify_canonical_cert_file`):** Rejects embedded NUL bytes (`\x00`), unpaired UTF-16 surrogates, symlink targets, and all symlink ancestor directories before touching the filesystem; caps `st_size <= MAX_JSON_BYTES` *before* `read_bytes()`; blocks both CRLF and bare CR (`b"\r"`); rejects invalid UTF-8 and whitespace/blank JSONL tampering; and verifies exact canonical bytes.

### 2.2 `dual_verifier_router.py` — Starvation-Capped Router & Omni-Vein Field Broadcaster

Exact-$\mathbb{Z}/\mathbb{Q}$ operational scheduler closing `AUDIT-118A` Pillar 4 drags:

- **`route_verification_task(verifiers, *, preferred_verifier=None, oldest_wait_s=0, starvation_cap_s=1800)`:** Deterministic $N$-verifier ($N \ge 2$) exact rational load balancer (`queue_depth / max_concurrent`) with hard starvation preemption (`oldest_wait_s > starvation_cap_s`), closing `AUDIT-114`'s `7,091s` (`118.2 min`) static role-routing starvation.
- **`compute_field_coupling_dispatch(defect_signature, source_vein, active_veins, already_hardened_veins=())`:** Unbounded omni-directional solenoidal dispatcher computing the exact divergence-free propagation set to all unhardened active veins simultaneously (`zero_sink_conserved=True`, exact union conservation).
- **`evaluate_monitor_cadence(...)`:** Exact-$\mathbb{Q}$ drag detector flagging serial monitor polling loops (`> 25` turns/post vs. historical `187`) and manual PR-polling tasks (`> 1/10` share vs. historical `32/108 = 8/27`).

### 2.3 `pre_push_gate.py` — Deterministic Pre-Push, Pre-Review & Workspace Hygiene Gate

Executable pre-push/pre-review CLI (`--self-test --json`, `--check-bundle PATH`) closing `DEF-03, 13, 14, 15` plus `.gitignore`-dropped evidence files (`warp-drive#38` `WD-PR38-01`):

1. `check_dco_signoff` — strict `Signed-off-by: Name <email>` trailer check (`DEF-13`).
2. `check_repo_visibility` — fail-closed `isPrivate` push/comment guard.
3. `check_graphql_file_completeness` — detects GitHub GraphQL `100`-file cap truncation (`git_changed_files > graphql_files_listed`, `DEF-15`).
4. `check_openblas_pin` — enforces `OPENBLAS_NUM_THREADS == 1` (`DEF-14`).
5. `check_pr_review_action` — blocks self-authored `APPROVE`/`REQUEST_CHANGES` `HTTP 422` (`DEF-14`).
6. `check_gitignore_receipt_integrity` — catches `SHA256SUMS`/manifest files silently dropped by `.gitignore`.
7. `check_text_hygiene` — programmatically assembled personal-path, credential, CR/CRLF, and `Co-Authored-By:` scanner (zero literal paths or tokens in source).

---

## 3. Quickstart & Reproducibility

```bash
python3 -I -B strict_cert_io.py --self-test --json
python3 -I -B dual_verifier_router.py --self-test --json
python3 -I -B pre_push_gate.py --self-test --json
python3 -I -O -B -W error test_v21_upgrades_r5.py
```

---

## 4. Verification, Mutation & Frozen File Receipts

| File | Lines | Bytes | Exact SHA-256 | 4-Mode `-I` `--self-test --json` SHA-256 | Live `aletheia mutate` | AST `BoolOp` |
| :--- | ---: | ---: | :--- | :--- | :--- | :--- |
| `strict_cert_io.py` | `420` | `17,497` | `cf077ab4c2c33f64b815970b6d8157761d215ea8993d1ea94ba9b55d1f8c3415` | `8719366f4a6dc80fa5cb34e9002486ead4ad1eb13ed249e83424b9767c95172a` | **`56/56` (`100.0%`)** | **`5/5` (`100.0%`)** |
| `dual_verifier_router.py` | `277` | `11,188` | `9597a22c01def63aa29e9edb95a1c08dccbad348ed7b69cd3f192d1d509e346b` | `298f272d0cd8cb5fd7ff2106dc8a7cb81601d93a51945656a4923d09bbc2a8ef` | **`8/8` (`100.0%`)** | **`1/1` (`100.0%`)** |
| `pre_push_gate.py` | `238` | `10,742` | `ffec8960b81dbb034c06f55200927aa6977e82ba8f03809255a6a6cb28c3758a` | `09aaa6b8aa661b3369a7e54b8202332abb021a10f065a048c00d205b3cbf26f0` | **`8/8` (`100.0%`)** | **`2/2` (`100.0%`)** |
| `test_v21_upgrades_r5.py` | `602` | `29,065` | `235a7206eec4bde82c96d979077478f5028feb93eba4dffd032a3f5a9d1cdf5a` | `5/5 OK` across all 4 `-I` modes (`0` bare `assert`s) | — | — |

- **Combined Mutation & BoolOp Kills:** **`72/72` (`100.0%`)** live `aletheia v2.0.0 mutate --max-mutants 0` KILLED (`0` survived, `truncated=False`) + **`8/8` (`100.0%`)** AST `BoolOp` KILLED (`0` survived).
- **Clean-Room Static & Safety Gate (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`):** **`PASS`** (`5` files scanned, `4/4` R4 scripts passed, `0` bare `assert`s, `0` CRLF, `0` `__pycache__`, `0` personal path leaks, `0` ancestor permission findings, `0` safety findings).

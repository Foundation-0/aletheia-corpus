# External & Deterministic Delta Audit — `silikernels` `S156b` Monarch-2 FWHT Head (`#3978`, Queue `#11`)

- **Queue ID / Board Ref:** `#3978` (Queue `#11`, `AUDIT-SILIKERNELS-S156B-DELTA`)
- **Commit / Branch:** `publish/silikernels-s156b-monarch2-fwht-head` (`fdc4faff9828ff8551efcb727e2ce03cc610fb8a`, clean merge-tree with `origin/main`, `SK156B MERGE_RC=0`)
- **External Reviewer:** `grok 1.0.92` (`grok-4.7-build-fast`, low reasoning, read-only `read_file,grep,list_dir`)
- **Verdict:** **`NEEDS-FIX`**

---

## 1. Audited Artifact SHA-256 Inventory (`10` Files)

| File | SHA-256 |
|---|---|
| `.github/workflows/verify-monarch2-fwht-head.yml` | `dea2585b96e5b697d93c7c5664158d8a6f407bddf6483f3225d524800f6f9cfc` |
| `cuda/sm86/README_MONARCH2_FWHT_HEAD.md` | `7b558f270badee9bfb33d12d783ae282f66b692a613e98b479a1c1f8706da710` |
| `cuda/sm86/holosphere_monarch2_fwht_head.mk` | `f256a3115478e94a21ce51a2b0ad24818d1ed36ddbc8b10ce682ce9b704c7861` |
| `cuda/sm86/holosphere_monarch2_fwht_head_bench.cu` | `80a0bcdc0f43106282cff33ce77af9feb84470d93805277100c40645ec0c8d8e` |
| `cuda/sm86/holosphere_monarch2_fwht_head_sm86.cu` | `eb8a6e5a7ca5f4e5974b27a094a296b894ffc4718084a1d62bb9766a0a10ebc6` |
| `cuda/sm86/monarch2_fwht_head_bpb_study.py` | `1d1d662099a0cc48229c21d6d532c7fbfe62a28b96ff1e508cda20cb3e921341` |
| `receipts/monarch2_fwht_head_ptxas_receipt.json` | `1311ffcfacd97ab6b0d06a0a8ff2691a8d099afff8bc1054f811177d3eaaa3e7` |
| `receipts/monarch2_fwht_head_results.json` | `20c77e8ef8502818e2eb0cab099890c887a9bc667ff1a9d64f019d08ad892fea` |
| `verify/test_monarch2_fwht_head_r5.py` | `3a7c85214ae6e8c1ab773d4ba10a59fcd11ec3373ae54098086d85a97215bf3d` |
| `verify/verify_monarch2_fwht_head.py` | `6afe909c0d674ee2c044c2219640165bd9a44489e9bc0c9ab11e3295af3be76a` |

---

## 2. Deterministic & Mutation Verification Executed

| Check | Result | Evidence |
|---|---|---|
| `git merge-tree --write-tree origin/main HEAD` | **PASS** | `SK156B MERGE_RC=0` |
| `aletheia audit-check . --safety-scan --json` | **PASS** | `passed=true`, `status="PASS"`, `leak_count=0`, `safety_findings_count=0` |
| `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check --json` | **PASS** | Identical stdout SHA-256 `f29ef9282551e964c02ff22295c7b8809838d36bc78dcc7febe22572d2f88720` |
| `verify/test_monarch2_fwht_head_r5.py` | **PASS** | `Ran 5 tests in 4.280s OK` |
| `aletheia mutate verify/verify_monarch2_fwht_head.py` | **PASS** | `168/168` killed (`100.0%`, `0` survived, `null_mutant: passed`, `truncated: false`) |
| Whole-file AST `BoolOp` flip sweep | **PASS** | `55/55` killed (`100.0%`, `0` survived) |
| Live adversarial probes (ReDoS / energy regex / symlink) | **FAIL** | See blocking findings below |

---

## 3. Blocking Findings (Live-Reproduced & External Verified)

1. **[HIGH] Quadratic ReDoS on Long Unmatched Digit Strings (`verify/verify_monarch2_fwht_head.py:214-220`):**
   - Live repro: running the energy filter on `"1" * 8000` took **`16.6667s`**.
2. **[HIGH] False Positives (`j = 3`, `3 w/o pinning`) (`verify/verify_monarch2_fwht_head.py:218-219, :437-439`):**
   - Live repro: `'j = 3'` -> **`True`**, `'3 w/o pinning'` -> **`True`** (`(?!/\s)` rejects `/` followed by space, allowing `/o`). Both shapes are omitted from `good_values` (`verify/test_monarch2_fwht_head_r5.py:149-165`).
3. **[HIGH] Symlinks Dereferenced & TOCTOU Across All Verified Inputs (`verify/verify_monarch2_fwht_head.py:273-276, :379-382, :876, :883-892`):**
   - `Path.is_file`, `read_bytes`, `open("rb")`, and `read_text` follow symlinks (`verify_pure_q_ast` at `:876` calls `.resolve()`), and hashing + reading occur in separate opens.
   - Live repro: replacing a receipt with a symlink returned **`SK156B sym RC=0`**.
4. **[HIGH] `ptxas` SM86 Receipt Not Bound to Compiled PTX/CUBIN (`:594-648, :672-681, :851-855` — via `grok 1.0.92`):**
   - Checks internal fields (`arch == "sm_86"`, compile flags, zero spill counters, `nvcc_version` non-empty) without binding a compiled PTX/cubin SHA or disassembler output, and kernel scale checks (`:528-535`) use raw substring checks (`"0.0625f" in src`).
5. **[MED] Energy Regex Misses (`forty-five watts`, `energy: 12`) (`:216-229`):**
   - Live repro: `'forty-five watts'` -> **`False`**, `'energy: 12'` -> **`False`** (`'nvml_power'` -> `True`). Both are absent from `bad_values` (`:132-148`).
6. **[MED] `verify_pure_q_ast` Escape Gaps & Unchecked Corpus / Other-Arm Latency (`:187-195, :293-364, :707-713, :730-731, :851-855` — via `grok 1.0.92`):**
   - Attribute denylist omits `__getattribute__`, `__getattr__`, `__class__`, `real`, and `imag` (`(1).__getattribute__("__truediv__")(2)`, `(1).real`); `Fraction(a, b)` does not enforce integer literals; BPB study script is not AST-audited; corpus hashes check 64-hex syntax only; `G2` caps only `us_map[best_arm]` `<= 3/1`.

---

## 4. Required Fixes Before Ready

- Harden all file opens (`.cu`, BPB study script, `ptxas` & results JSONs, and `--check` script/paths) with ancestor-symlink refusal, `O_NOFOLLOW | O_NONBLOCK`, `fstat` `S_ISREG`, and single-fd read-once hashing (fixing `sym RC=0` -> `RC=2`).
- Replace the ReDoS-vulnerable energy regex with linear-time matching (`"1" * 8000` `< 5ms`), eliminate `'j = 3'` / `'3 w/o pinning'` false positives, catch `'forty-five watts'` & `'energy: 12'`, tighten `verify_pure_q_ast` (`__getattribute__`/`real`/`imag`/alias/int-arg checks), and address the `grok` AST/scale-token/negative-test findings.

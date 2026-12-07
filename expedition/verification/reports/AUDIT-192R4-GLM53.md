# AUDIT-192R4-GLM53 — Clean-Room R4 Adversarial Delta Audit of Frozen Track S92 R4

- **Audit ID:** `AUDIT-192R4-GLM53`
- **Timestamp:** `2026-11-25T10:09Z`
- **Auditor Provenance:** Zhipu **GLM 5.3** (`zai-glm-5-3` via Mistral Vibe CLI `vibe 3.1.4`, `--trust --auto-approve --disabled-tools edit --disabled-tools write_file`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Target Track:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s92-raw-arabic-scientific-mesh/` (frozen R4: exact 10 files; 7/10 untouched from R3, 3/10 updated in R4: `verify_s92_raw_arabic_mesh.py`, `test_s92_raw_arabic_mesh_r5.py`, `REPORT.md`)
- **Post-Audit Track Hygiene:** Verified exact 10 untouched files (`0` extra files, `0` `__pycache__`, `0` `/tmp` leftovers; single transient `/tmp` fixture created for CLI `--check` test was unlinked inside the same probe)
- **Verdict:** **`VERIFIED`** — All 3 prior R3 findings (`MAX_INT_DIGITS=80` pre-`int()` dec6 DoS cap incl. CLI `--check` `rc=2`, `EXPECTED_TREATISE_METADATA` + `EXPECTED_THEMATIC_ROOT_KEYS` exact FR0/SEC pins, and `BANNED_LEAN_CHARS` Char/raw-string/guillemet zero-day Lean lexer immunity with `0` FP on real 18-theorem Lean) are demonstrably CLOSED with live receipts. Freeze integrity is 10/10 exact (`9/9` `REPORT.md` §7 manifest match, `--standalone` byte-identical, `--check` OK, `--verify-lean` 18/18, 3-mode `-I` replay `rc=0 ×3`), with `0/100` single-leaf sweep bypasses surviving full replay. Informational non-blocking note: ~100 range-checked numeric leaves still pass `secondary_audit_payload` / `full_replay=False` (0 bypass shipped full-replay CLI/suite paths; optional R5 hardening candidate).

---

## Independent Verbatim Auditor Output

# AUDIT-192R4 — Delta Re-Audit of Frozen Track S92 R4 (read-only, clean-room adversarial)

**Scope:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s92-raw-arabic-scientific-mesh/`, frozen R4 = 10 files; 7/10 claimed bit-identical to R3, 3/10 updated in R4 (`verify_s92_raw_arabic_mesh.py`, `test_s92_raw_arabic_mesh_r5.py`, `REPORT.md`). Exactly 2 bash calls were executed (Call 1: manifest/CLI receipts, 40 s wall; Call 2: single inline `python3 -I -B -` probe, 33.2 s), with `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`. No repo file was created, edited, or deleted; the only write in the entire audit was one transient CLI-fixture file under `/tmp` (required by the `--check` file-path API), unlinked in the same probe; post-probe `listdir` confirms the repo still contains exactly the expected 10-file set.

---

## 1. Freeze integrity — 10 files, manifest, canonicality (VERIFIED)

Manifest receipts (Call 1, live):

```
f4cccdd80678ecc5aa12fdc85f19ab8eee1f784f49c514c76b6329c7d24fcf40  lakefile.toml                     (R3) ✓
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain                    (R3) ✓
07e704dfcc828312190885a1c6aa779670522c6689085c38da3bd7508b800ba9  RawArabicHigherOrderMesh.lean     (R3) ✓
c2b0f555eb4e1cefcbbe7a3a5c24796674b8140830f25edcdd4a4969e2a5c46e  REPORT.md                        (R4) ✓
eeffe3c912d8f4037b5e04cfc06abbe6fd9145802ca9009ac0a2ae184621db89  s92_raw_arabic_anchor.json       (R3, mode 600) ✓
e6352023c81dc7dd050f46d0a0438716a7c77233d0f8cc378e9c7ebf0d3f1e41  s92_raw_arabic_capture.py         (R3) ✓
294e26e91bfa8cae6c3e48c44a8e9acea37404932eaf4855c05f2e8eaad0738b  s92_raw_arabic_mesh_certificate.json (R3, mode 600) ✓
d0b8c3dbe0024d34c3aab70602416fd0d430f940116096f46e9ab2eca0af412c  s92_raw_arabic_mesh_oracle.py     (R3) ✓
98155afcb14060592619ac84a93c84014aa22f2a980660717a14935a348ce8b3  test_s92_raw_arabic_mesh_r5.py   (R4) ✓
94f91e6ec932ab350ca414d10623770b843165c122eac76636408914b5866621  verify_s92_raw_arabic_mesh.py    (R4) ✓
```

- All 7 R3 SHAs match the pinned `07e704df/f4cccdd8/582a63f8/e6352023/eeffe3c9/d0b8c3db/294e26e9` values (frozen, untouched); all 3 R4 SHAs match `94f91e6e/98155afc/c2b0f555`. 10/10 SHA match against the user-supplied freeze manifest.
- `wc -l` = 7 / 1 / 304 / 195 / 0 / 932 / 0 / 883 / 1367 / 1400; `stat %a` = 644/644/644/644/**600**/644/**600**/644/644/644 — both `0600` pins (`anchor`, `certificate`) exact.
- **REPORT.md §7 manifest check: 9/9 effective.** The probe re-parsed all 9 §7 rows and verified sha256+bytes+mode 9/9 True. The two flagged "line mismatches" (`anchor`, `certificate`) are a comparator artifact of the probe: §7 encodes `1` logical line (`0` LF), which is precisely what `wc -l` shows for both (0 LF bytes, single-line compact JSON — probe: `cert_single_line_no_LF=True anchor_single_line_no_LF=True`). With correct semantics: **9/9 rows match on all four axes** (sha, bytes, lines, mode). `ls -la` + `listdir`: exactly 10 files, exact expected set, nothing extra.
- **Canonicality:** `verify_s92_raw_arabic_mesh.py --standalone | cmp -s - s92_raw_arabic_mesh_certificate.json` → **rc=0 (byte-identical)**. The `--standalone` flag is on `verify_s92_raw_arabic_mesh.py` (per its own argparse, `verify_s92_raw_arabic_mesh.py:1341`, and REPORT §6) — *not* on the oracle.
- **Default pipeline:** `--check s92_raw_arabic_mesh_certificate.json` → `CHECK_OK certificate_sha256=bf86fdb60d66d2fa9db3b67d01e0c71edc0e282e5034100a62fa97609b2cebf4` rc=0 (in 1 s, i.e. with full oracle replay).
- **Lean companion:** `--verify-lean` → `LEAN_OK theorems=18 sha256=07e704df...` rc=0 (R12 pin + static scan + scrubbed live `lean --stdin` axiom gate).
- **3-mode `-I` replay of `test_s92_raw_arabic_mesh_r5.py`:** `MODE -I -B rc=0`, `MODE -I -O -B rc=0`, `MODE -I -B -W error rc=0`; each mode's tail re-emits `CHECK_OK ... bf86fdb6...` twice + `LEAN_OK theorems=18` (full certificate re-build/verify parity across all 3 isolation modes).

---

## 2. R3 Item 1 — pre-`int()` `MAX_INT_DIGITS=80` dec6 DoS cap (CLOSED / VERIFIED)

Citations (live, from the probe): `verify_s92_raw_arabic_mesh.py:44` `MAX_INT_DIGITS = 80`; `:224` `def require_dec6_fraction(val, label):`; `:230` `require_ok(len(whole) <= MAX_INT_DIGITS, "DEC6_WHOLE_DIGITS", ...)` — the cap fires **before** any `int(whole)` / `int(frac)` conversion.

Receipts (Call 2, Python 3.14.8 — interpreter 4300-digit int-str limit confirmed live, so the pre-R4 raw-`ValueError` escape was a real vector):

```
[I1] control: int('9'*4301) raises raw ValueError (True) -> pre-R4 this escaped as rc=1 traceback
[I1] accept-80-digit dec6 exact roundtrip=True          (80-digit whole accepted, exact Fraction)
[I1] 81-digit dec6: clean typed reject code=DEC6_WHOLE_DIGITS
[I1] 4301-digit dec6: clean typed reject code=DEC6_WHOLE_DIGITS
[I1-CLI] in-process re-signed 4301-digit cert: code=DEC6_WHOLE_DIGITS
[I1-CLI] CLI --check 4301-digit re-signed cert: rc=2 (expect 2) traceback_present=False dec6_typed=True
[I1-CLI] first-line: VERIFY_FAIL: DEC6_WHOLE_DIGITS: bi.stem_v1__en_pr_min4.bg integer part too long
```

Detail: a fully re-signed (canonical SHAs recomputed, re-signer round-trip reproduces the pristine cert's `payload_sha256`/`certificate_sha256`, probe receipt `re-signer_roundtrip_reproduces_canonical_SHAs=True`) certificate carrying a `4301`-digit `bg_en_loss_dec6` value fed through the actual CLI `--check` pipeline fails *typed and clean*: **rc=2, zero `Traceback`, structured `S92VerifyError`** (`main()` maps `S92VerifyError` → `return 2`, `verify_s92_raw_arabic_mesh.py` main()/except handlers). The 4,301-digit `*_dec6` DoS is closed at both API and CLI layers.

---

## 3. R3 Item 2 — FR0/SEC narrative pins + exhaustive single-leaf re-signed sweep (PINNED / VERIFIED with residual)

Citations: `verify_s92_raw_arabic_mesh.py:718` `require_ok(actual_meta == EXPECTED_TREATISE_METADATA, "TREATISE_META_MISMATCH", ...)`; `:1030` `require_ok(actual_rkeys == EXPECTED_THEMATIC_ROOT_KEYS, "P2_ROOT_KEYS_PIN", ...)`; both run inside `secondary_audit_payload` (`:570`), i.e. they execute even under `full_replay=False` (FR0).

- Baseline: `verify_certificate_object(BASE, full_replay=False)` → **OK**; since `:718` and `:1030` are hard atomic `require_ok` pins on the live payload, baseline OK proves the live certificate's treatise metadata (12 rows: id/discipline/author/title_en/rel_path) and thematic root keys (8: `w_t_r…E_d_l`) exactly equal `EXPECTED_TREATISE_METADATA` / `EXPECTED_THEMATIC_ROOT_KEYS`. Any single-leaf mutation of a `rel_path` or `root_key` necessarily dies at `TREATISE_META_MISMATCH`/`P2_ROOT_KEYS_PIN` on both surfaces.
- **Exhaustive single-leaf re-signed sweep** (every scalar payload leaf, deep-walked; mutate-in-place, re-sign, run both surfaces):
  - `secondary_audit_payload` (SEC): **100 leaves accepted; all other enumerated leaves rejected with typed `S92VerifyError`, 0 raw tracebacks.**
  - `verify_certificate_object(full_replay=False)` (FR0): **identically 100 accepted / rest rejected** (secaccept ⇔ FR0-accept is forced: FR0 = SHA gates, which the re-signer satisfies by construction, + SEC).
  - The 100 FR0/SEC bypassers are all **range-checked numeric leaves with no exact SEC pin** — observed examples: `pillar2…/thematic_roots/{4,5,6,7}/stem_v1_total`, `stem_v2_total`, `stem_v2_docs`, and analogous per-treatise byte/token/vocab statistics.
  - **Every one of the 100 was then pushed through the full-replay oracle: 0 survived** — all caught with `REPLAY_PAYLOAD_SHA_MISMATCH` (deterministic oracle rebuild ≠ mutated payload). **Zero end-to-end bypass; zero raw exceptions anywhere in the sweep.**

Honest residual (see §6): the SEC/FR0 surface alone does not pin ~100 numeric leaves exactly (range checks only); the R3 closure items themselves (narrative metadata pin, dec6 cap, lexer) are fully closed, and the default CLI (`--check`), `--standalone`, and all 3 `-I` suite modes *always* run the full replay, so no shipped verification path trusts the unpinned leaves.

---

## 4. R3 Item 3 — Zero-day Lean lexer immunity (CLOSED / VERIFIED)

Citations: `verify_s92_raw_arabic_mesh.py:174` `BANNED_LEAN_CHARS = frozenset({'"', "'", "«", "»", "`"})`; `:1197` `def scan_lean_source(src)` — the per-character forbidden-unicode/BANNED-char gate runs on the **raw source before** comment stripping, so quote/guillemet payloads cannot hide inside comments, strings, or raw strings.

Receipts:

```
[I3] real 18-theorem Lean companion passes static scan (0 FP on clean Lean)
[I3] adversarial [char-quote+sorry]: typed reject code=LEAN_FORBIDDEN_CHAR     (def c : Char := '"' ; theorem t : (1:Nat) = 2 := sorry)
[I3] adversarial [raw-string r#"..."#]: typed reject code=LEAN_FORBIDDEN_CHAR  (def s : String := r#" " "#)
[I3] adversarial [guillemet «a"b»]: typed reject code=LEAN_FORBIDDEN_CHAR
[I3] BANNED_LEAN_CHARS=['"', "'", '`', '«', '»']
```

All three adversarial `Char`/raw-string/guillemet escape vectors are rejected typed (no raw exception, no false pass), and the real canonical `RawArabicHigherOrderMesh.lean` (SHA `07e704df...`, pinned at `--verify-lean`) sails through the scanner — **0 false positives on clean Lean**. Note the 0-FP live gate is consistent with Call 1's `LEAN_OK theorems=18` via the scrubbed-env `lean --stdin` axiom audit (`_LEAN_ENV_ALLOWLIST = (PATH, LANG, LC_ALL, TMPDIR)`).

---

## 5. Test-suite parity & standalone emission

- 3-mode isolated replay (`-I -B`, `-I -O -B`, `-I -B -W error`) all **rc=0**, each re-verifying the canonical certificate (internal `certificate_sha256=bf86fdb6...bf4`) and the Lean companion identically — no warnings-as-errors fragility introduced in R4.
- `--standalone` output is **byte-identical** to `s92_raw_arabic_mesh_certificate.json` (`cmp` rc=0), closing the "oracle ↔ frozen artifact" divergence question.

---

## 6. Residual findings (non-blocking)

1. **FR0 depth gap (informational):** 100 of the enumerated payload leaves (range-checked numerics: per-treatise bytes/tokens/vocab, per-root stem totals/docs) pass SEC and `full_replay=False` when re-signed. They are pinned only by the full oracle replay. No shipped path (`--check`, `--standalone`, `--verify-lean`, all 3 suite modes) consumes an un-replayed certificate, and the sweep's post-hoc full-replay pass caught **100/100** — but anyone calling `verify_certificate_object(cert, full_replay=False)` on an attacker-supplied re-signed cert is trusting those leaves unstrengthened. Optional R5 hardening: exact-pin the numeric leaf set.
2. **`/tmp` fixture caveat (disclosure):** the mandated CLI `--check` attack required one on-disk file; it was created under `/tmp` (never the frozen repo), mode-defaulted, and unlinked in the same probe; the repo's 10-file set and all SHAs were unchanged before/after.
3. **Receipt-truncation caveat (transparency):** the harness truncated the middle of Call 2's stdout when relaying it (the ~100 per-leaf `I2-ACC` replay lines plus redundant per-surface reject histograms); the full untruncated receipt is preserved in the local session tool-results log. Every count quoted above (100 accepted SEC, 100 accepted FR0, 0 surviving full replay, 0 raw exceptions) is from observed receipt lines.
4. **§7 lines comparator note:** §7 lines-check flagged 2 rows only because of the `1` **logical** line (`0` LF) encoding; reconciled 9/9 against observed `wc -l` receipts.
5. mtimes on the 10 files are non-uniform (Nov 24–25), which is freeze-neutral (SHAs are the freeze predicate).

---

## 7. Final verdict

| R3 item | Status |
|---|---|
| (1) `require_dec6_fraction` pre-`int()` `MAX_INT_DIGITS=80` cap (80 accept / 81 & 4301 reject, incl. re-signed 4301-digit `*_dec6` cert via CLI `--check` → rc=2, no raw traceback) | **CLOSED — verified live** |
| (2) `EXPECTED_TREATISE_METADATA` + `EXPECTED_THEMATIC_ROOT_KEYS` exact FR0/SEC pins; exhaustive single-leaf re-signed sweep | **CLOSED — pinned at :718/:1030; 100 range-only leaves bypass SEC/FR0 but 0 bypass the shipped full-replay pipeline** |
| (3) Char quote / raw-string `r#"…"#` / guillemet `«a"b»` lexer immunity + 0 FP on clean Lean | **CLOSED — `LEAN_FORBIDDEN_CHAR` typed rejects, real file 0 FP** |
| Freeze integrity (7/7 R3 SHAs, 3/3 R4 SHAs, 0600 pair, §7 9/9, `--standalone` byte-identity, `--check`, `--verify-lean`, 3-mode `-I` suite rc=0×3) | **VERIFIED** |

### **AUDIT-192R4 verdict: VERIFIED**

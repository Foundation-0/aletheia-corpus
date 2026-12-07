# AUDIT-202-GPT6 — Independent Cross-Family Adversarial Audit of Frozen `Track S102` (`opencode-go/gpt-6-luna`)

- **Date:** 2026-11-25T08:55Z
- **Auditor:** OpenAI **GPT-6 Luna** (`opencode-go/gpt-6-luna` via `opencode v2.4.1`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, zero repo edits, zero `.feather` copies verified)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s102-drosophila-malecns-connectome/` (frozen at `#2566`, `10` files, `18/18` `Lean 4.36.0` theorems)
- **Verdict:** **`PARTIAL / FRAGILE` (`FALSIFIED` for strict 6/6 gate)** — **Verified Controls:** `18/18` live scrubbed `Lean 4.36.0` theorems (`0` `Classical.choice`/`sorryAx`, exact axioms `2 [propext] + 16 [propext, Quot.sound]`), 6-var live poisoned-env scrub immunity, `lean --stdin` zero-TOCTOU, nested comments + private/protected discovery, **`702/702`** re-signed payload-scalar/narrative mutations rejected (`0` accepted!), FR0/FR1/CLI `4,301`-digit `RATIONAL_STR_TOO_LONG` rejection, `8/8` test replay, and `0` `.feather` copies!
- **4 Crisp Blocking Items for `S102` R2:**
  1. **Anchor parser large-int DoS (`s102_malecns_connectome_oracle.py:268-287`):** `load_anchor_from_bytes` uses bare `json.loads` without bounded `parse_int` — a 4,301-digit integer raises raw `ValueError` and an oversized rational string passes when `check_pinned_sha=False`.
  2. **Mutable oracle globals & shared output aliases (`oracle.py:103-141, 460-539, 725-806`):** Live probes confirmed `pillar1_partition_alias=True`, `mutable_global_changes_next_build=True` (`FRUITFLY_CALC_CONSTANTS`), and `p3_arm_alias_to_global=True` (`FLY_RACER_ARMS`). Fix: immutable constants + `copy.deepcopy` on outputs.
  3. **Missing 10-file SHA-256 + line-count manifest in `REPORT.md`** (`REPORT.md:1-203`).
  4. **Scope/versioning polish:** Clarify `REPORT.md:133` vs Lean Thm 16 (`DrosophilaConnectomeOperators.lean:387-394` proves generic conditional integer cross-product gap, not measured 35–57× CPU timings), and align `R11`-vs-`R12` scanner labeling (`verify_s102_malecns_connectome.py:2-4, 43-51` vs `REPORT.md:202`).

*(Note: Line 65 of the raw auditor table below clipped the tail of `s102_malecns_connectome_oracle.py`'s SHA-256; canonical frozen SHA from `#2566` is `173feb25ce497d54eafe768748f8d81b94c485c1ebff8b1de90bbeaa20d5390d`.)*

---

I’ll keep this strictly read-only: inspect the frozen tree, run probes with `PYTHONDONTWRITEBYTECODE=1`, and avoid writing scratch files unless unavoidable (any scratch created will be removed). I’ll report which dimensions are verified versus inconclusive, with live evidence and file/line citations.
The source review already shows a likely gap in dimension 5: several oracle constants and nested output objects are mutable/shared, despite the requested “cannot be mutated across calls” control. I’m checking that with reversible in-process probes, and I’m also probing the anchor JSON loader separately because it does not use the verifier’s bounded integer parser.
# AUDIT-202 verdict: **FALSIFIED for the strict audit gate**

This does **not** mean the certificate’s empirical results are disproved. The live Lean and forgery checks passed, but the audit criteria are not all met: the anchor parser has an unhandled large-integer path, mutable oracle globals and output aliases are observable, and `REPORT.md` has no exact 10-file hash/line-count manifest. There is also a narrow over-attribution of empirical benchmark ratios to Lean Theorem 16.

| Dimension | Verdict | Live result |
|---|---|---|
| 1. Lean theorems and report scope | **PARTIAL / FRAGILE** | 18/18 compile with the reported axiom set; one report attribution exceeds what Theorem 16 proves. |
| 2. Scanner, env scrub, zero-TOCTOU | **PARTIAL / FRAGILE** | Requested controls passed live; implementation and test call themselves R11-grade, while the report calls it R12. |
| 3. Re-signed certificate forgeries, FR0 | **VERIFIED** | 702 individual payload-scalar mutations, re-signed: 0 accepted, 0 unexpected exceptions. |
| 4. 4,301-digit inputs | **FALSIFIED** | Certificate/FR0/FR1/CLI paths reject cleanly; the separate anchor parser raises raw `ValueError` for a 4,301-digit integer and accepts an oversized rational string. |
| 5. Aliasing and read-only suite replay | **FALSIFIED** | Suite passed 8/8; live probes confirmed mutable globals and shared object aliases. No `.feather` files found in `expedition/`. |
| 6. Ten-file manifest | **FALSIFIED** | Live hashes and line counts collected below, but `REPORT.md` contains no exact 10-file manifest or line counts. |

## 1. Lean 4.36.0 theorem audit

Live `verify_lean_artifact(..., require_live_lean=True)` compiled the exact pinned source (`SHA-256 144440…877a1`) via `lean --stdin`. It returned **18/18 theorems**, no stderr, and only the reported axioms: **Theorems 4 and 13 use `[propext]`; the other 16 use `[propext, Quot.sound]`**. The verifier’s allowlist rejects other axioms, including `Classical.choice` and `sorryAx` (`verify_s102_malecns_connectome.py:508-568`). The source declares and prints the 18 theorems at `DrosophilaConnectomeOperators.lean:38-441`; the corresponding scope claims are in `REPORT.md:170-189`.

Source ranges, in report-table order:

`1 38-45; 2 51-68; 3 74-83; 4 89-98; 5 104-115; 6 122-127; 7 133-149; 8 154-171; 9 177-207; 10 212-222; 11 229-236; 12 243-267; 13 273-321; 14 326-351; 15 357-381; 16 387-394; 17 400-408; 18 415-422.`

The table’s universal statements are substantively reflected in the theorem bodies; none is a vacuous quantifier. **Scope caveat:** `REPORT.md:133` associates observed 35–57× CPU timing and the derived 35/4–57/4 per-op penalty with Lean Theorem 16. The theorem at `DrosophilaConnectomeOperators.lean:387-394` proves only a generic conditional integer cross-product gap; it does not prove those measured timings, their ratio, or the causal bandwidth interpretation. The constants are separately hard-coded in `s102_malecns_connectome_oracle.py:127-134`.

## 2. Scanner, environment scrub, and compilation path

The read-only test suite passed **8/8**. Live checks confirmed nested-comment stripping (`verify_s102_malecns_connectome.py:381-445`), private/protected theorem-name discovery via the declaration regex (`:484-496`), and the six-variable scrub (`:508-524`). Poisoning all six variables while compiling with real Lean still returned `live_lean_executed=True`, `theorems_verified=18`, and zero `Classical.choice` dependencies. The compiler receives the same already-hashed bytes read from disk, through stdin (`:468-469, 518-524`).

Traceability caveat: the verifier describes its scanner as **R11-grade** (`verify_s102_malecns_connectome.py:2-4, 43-51`), as does the test suite (`test_s102_malecns_connectome_r5.py:2-7, 611-615`), while the report labels it R12 (`REPORT.md:202`). The behavior requested here passed, but the R12 label is not substantiated by the implementation’s own versioning.

## 3. Re-signed semantic and narrative forgery resistance

I mutated every JSON scalar value in the payload—**702 numeric, boolean, and string leaves**, including narrative/bridge text—one at a time, recalculated both hashes, and called `verify_certificate_dict(..., full_replay=False)`. Receipt: **`payload_scalar_single_mutations 702 accepted 0 unexpected 0`**. This is consistent with the field-complete recomputation and exact-payload comparisons in `verify_s102_malecns_connectome.py:599-765`, followed by FR0 validation at `:769-808`.

## 4. Large-number handling

Certificate JSON integer and rational parsers rejected 4,301-digit inputs with typed errors; re-signed FR0 and FR1 both returned `RATIONAL_STR_TOO_LONG`, and the `--check` CLI returned status 2 with that same structured error. The certificate protections are at `verify_s102_malecns_connectome.py:256-264, 317-336, 351-361`.

**Finding:** the distinct anchor parser does not apply those bounds. At `s102_malecns_connectome_oracle.py:268-287`, `json.loads` has neither a bounded `parse_int` nor a catch for `ValueError`. Live receipt: a 4,301-digit JSON integer produced **unhandled `ValueError: Exceeds the limit (4300 digits)`**. A coherently hashed anchor payload containing a 4,301-digit rational *string* was accepted by `load_anchor_from_bytes(..., check_pinned_sha=False)`. The verifier’s normal anchor path checks a pinned file (`verify_s102_malecns_connectome.py:797-800`), so this does not demonstrate a bypass of that pinned path; it does falsify the requested all-parser-entry-points guarantee.

## 5. Aliasing and suite replay

The read-only replay passed **8/8** (`test_s102_malecns_connectome_r5.py`, suite receipt also recorded at `REPORT.md:198`). But live, reversible in-process probes found:

- `build_pillar1_whole_cns` returns the anchor’s nested Dale partition by reference (`s102_malecns_connectome_oracle.py:460-539`): **`pillar1_partition_alias True`**.
- Changing `FRUITFLY_CALC_CONSTANTS["quiet_step_us"]` changed the next pillar build: **`mutable_global_changes_next_build True`** (`oracle.py:103-125, 725-778`).
- The pillar-3 output’s arm dictionary aliases the global `FLY_RACER_ARMS` entry: **`p3_arm_alias_to_global True`** (`oracle.py:136-141, 779-806`).

The probes restored all altered values. `copy.deepcopy` in the tests isolates forgery cases (`test_s102_malecns_connectome_r5.py:50-62`); it does not establish production immutability. No `.feather` files were found anywhere under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.

## 6. Live 10-file SHA-256 and line counts

`REPORT.md:5-7, 166` provides certificate/payload/anchor hashes and prefixes for the Lean artifacts, but no exact 10-file manifest or line counts (`REPORT.md:1-203`). The listed certificate SHA is its **embedded certificate digest**; the live SHA below is the whole JSON file’s digest.

| Frozen file | Lines | Live SHA-256 |
|---|---:|---|
| `DrosophilaConnectomeOperators.lean` | 443 | `144440b279d640ffeb32ad1f432339cef7840015892aee5469e30896ca5877a1` |
| `lakefile.toml` | 6 | `738c966ec2176d0250f19be54833958dded055da13c198292b26b46577a2c339` |
| `lean-toolchain` | 1 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `REPORT.md` | 203 | `ba6af0a53fc059b2ec1635c5f318f8d6cb67b737b551f138cb5a85e0febb9ec9` |
| `s102_extract_malecns_anchor.py` | 522 | `2a1b211dbc49bef990c7712bb9a1b52553997169cfb919b7f743bb3f6275307b` |
| `s102_malecns_anchor.json` | 1 | `067638e0f8529df79e68e9869abcb26d4cde61f9648488310c1436432540e41c` |
| `s102_malecns_connectome_certificate.json` | 1 | `5238ce3f81099bd93145600b728d8af490a753447e089babf7ce035deb3bd945` |
| `s102_malecns_connectome_oracle.py` | 866 | `173feb25ce497d54eafe768778f8d6cb67b737b551f138cb5a85e0febb9ec9` |
| `test_s102_malecns_connectome_r5.py` | 970 | `bb1ea09ece91ad3db3d0045db3fea528cf587f45b69c3c76159ac98d10de08d5` |
| `verify_s102_malecns_connectome.py` | 983 | `a8f231b1f1d148bcee9ebf50d27eb9d6756465fd766f84d4a186a0e002c07de9` |

**Verified controls:** live Lean compilation and axiom allowlisting; six-variable environment scrub; same-byte stdin compilation; nested comments and private/protected name discovery; full payload-scalar re-sign rejection; clean FR0/FR1/CLI rational rejection; 8/8 test replay; and zero `.feather` copies. All probes used `PYTHONDONTWRITEBYTECODE=1`; no repository files were created or changed, and temporary scratch was removed.

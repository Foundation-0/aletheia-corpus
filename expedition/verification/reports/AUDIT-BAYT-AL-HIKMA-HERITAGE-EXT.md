# Cross-Architecture External Audit Report — `AUDIT-BAYT-AL-HIKMA-HERITAGE-EXT` (`Foundation-0/bayt-al-hikma`, `feat/capture-s89-s90-s92-heritage-and-close-8-9 @ c03fd317`)

- **Audit ID / Queue Item:** `AUDIT-BAYT-AL-HIKMA-HERITAGE-EXT` (`#3689` / `#3690`)
- **Repository / Commit:** `Foundation-0/bayt-al-hikma` (`isPrivate == false` verified), `c03fd317a1657816f47ba669ec9780f13447889e` (one DCO commit on `origin/main @ 2f68f45a54c4`; `30` files, `+13,700/-29`; `DIRTY=0`, `PYC=0`)
- **Timestamp (UTC):** `2026-11-26T12:00:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model mistral-large-4-0 --thinking medium`) -> **`PASS`** (2 advisories; verifier full-replay, Lean purity, numbers, standalone runner all confirmed)
  2. `grok 1.0.92` (`-m grok-4.7-build-fast`, resumed session after `max turns`) -> **`NEEDS_FIX`** (4 blockers)
  3. **Direct Router Verification:** gates below plus direct reproduction of every blocker.

---

## 1. Overall Verdict: **NEEDS_FIX** (`4` blockers; the science, Lean, and replay verifiers are sound)

What holds (confirmed by both reviewers and directly): default `--check` / `full_replay=True` recomputes the payload from the oracle and rejects re-hashed tampered certificates (S89 `REPLAY_MISMATCH`); malformed inputs give structured errors, no tracebacks; the three Lean files have `0` `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`/`Classical.choice`/`opaque`; oracle theorem lists match (`17`, `20`, `18` headline); every headline figure matches pinned data (`1.876457`/`1.876153`/`0.000304`, W=20 ladder, `1,500,610` tokens, `91.76%`, `24.3%–64.0%`, `+0.0412`…`+0.3624`); issues `#8`/`#9` wording is accurate.

### Blockers

1. **`B1` — Internal track codenames in public files.** `git diff origin/main..HEAD` adds **`98`** lines containing `Track S…` (e.g. `README.md:52,66,160,162`, `heritage-exact-operators/REPORT.md`, `heritage-corpus-atlas/s89_heritage_atlas_oracle.py:689,727`, `s90_heritage_operators_oracle.py:19,161`); `origin/main` contains **`0`** such references. (The `AUDIT-0xx` IDs are fine — they are this repo's own public ledger, present in `25` files on `origin/main`.) Replace with neutral study names; keep certificate field names stable or regenerate certificates consistently.
2. **`B2` — Novelty-grade contradiction.** The public ledger labels S89 and S92 **`N0`** (`README.md:52,66,160,162`; `PREREGISTERED_HYPOTHESES.md:52,54`), but the certificates their verifiers lock say **`N1`**: `heritage-corpus-atlas/s89_heritage_atlas_oracle.py:965` (`"max_novelty_class": "N1"`, enforced at `verify_s89_heritage_atlas.py:1259`) and `raw-arabic-scientific-mesh/s92_raw_arabic_mesh_oracle.py:794` (`"track_s92_max_novelty": "N1"`). Pick one grade and make docs and certificates agree.
3. **`B3` — Non-replay validation surface accepts re-hashed tampering.** Directly reproduced: replacing S89 `payload.pillar1_corpus_audit.inventory_sha256` with `"ab"*32` and recomputing `payload_sha256`/`certificate_sha256` -> `verify_certificate_dict(t, full_replay=False)` **ACCEPTS**, `full_replay=True` rejects (`REPLAY_MISMATCH`). The reviewer reports the same for S92 `verify_certificate_object(..., full_replay=False)` (`verify_s92_raw_arabic_mesh.py:706-719`) on treatise-hash and token-count bumps; S90 rejects on both surfaces. Either pin the leaves in the non-replay path, or make `full_replay=False` unavailable / clearly labelled as a structural-only check.
4. **`B4` — Overstated offline Lean gating (reviewer-reported, consistent with code).** `README.md:118` describes the offline pass as gating the Lean sources, but `verify_all_standalone.py` runs each study with `--standalone` only (`:188`, `:229`, `:268`), S89 `build_payload` embeds the constant `LEAN_FILE_SHA256` (`s89_heritage_atlas_oracle.py:961`) without reading the `.lean` file, and Lean scanning happens only under `--verify-lean`. Either hash/scan the `.lean` files in the standalone path or reword the README.

### Advisories

- `A1` "55 kernel-checked theorems" counts headline theorems only; `RawArabicHigherOrderMesh.lean` has `21` `theorem` declarations (3 helper lemmas, disclosed in `REPORT.md:146`). Say "55 headline theorems (58 total)".
- `A2` S89 Lean hard-rule list (`verify_s89_heritage_atlas.py:413-427`) omits `bv_decide` / `Classical.choice` (S90/S92 ban both); current file is clean.
- `A3` `+0.0412` comes from the min-length-3, no-stoplist, no-suffix row; under the strict min-length ≥ 4 rules the Saheeh gap range is `+0.1802`…`+0.3624`. The "every rule set" sentence is accurate for the six-row table; consider stating both.
- `A4` The upstream public dataset ID `hozifa1/islamic-scientific-heritage` appears in code (provenance of the audited dataset, not a leak).
- `A5` S89/S92 full replay rebuilds from oracle tables and the SHA-256 anchor, not from upstream texts — consistent with the no-raw-corpus claim, but not a live recount.

---

## 2. Re-Executed Gates (Direct)

| Gate | Result |
|---|---|
| Merge-tree | `origin/main` `6f7259d7…`, `origin/pr-10` `ba94b24a…`: **`2/2 RC=0`** |
| `verify_all_standalone.py` | `-I -B`, `-I -O -B`, `-I -B -W error`: RC=0, identical stdout SHA `516e11a83babb9bb…`, `0` skips; `env -i` (no `lean` on `PATH`): RC=0, same SHA |
| R5 suites | `test_s89_heritage_atlas_r5.py` `8/8` (0 skips); `test_s90_heritage_operators_r5.py` OK; `test_s92_raw_arabic_mesh_r5.py` OK (`LEAN_OK theorems=18`) |
| Lean shortcut grep | `0` hits in code (only a doc-comment at `RawArabicHigherOrderMesh.lean:8`) |
| Static audit | `aletheia audit-check . --lean-audit --strict-ancestors --strict-unseeded`: **PASS** (`109` files, `34` `.py`, `8` `.json`, `0` leaks/pycache/bare asserts, `0` Lean findings) |
| Home paths in diff | `0` |

The `860/860` mutation figure reported by the author was not re-run in this pass (not required for the verdict).

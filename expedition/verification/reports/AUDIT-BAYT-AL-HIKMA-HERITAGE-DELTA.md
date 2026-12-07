# Cross-Architecture External Delta Audit Report — `AUDIT-BAYT-AL-HIKMA-HERITAGE-DELTA` (`Foundation-0/bayt-al-hikma @ d1c6c42f`)

- **Audit ID / Queue Item:** `AUDIT-BAYT-AL-HIKMA-HERITAGE-DELTA` (`#3721` / `#3724`; closes `#3694` `B1–B4` + `A1–A3`)
- **Repository / Commit:** `Foundation-0/bayt-al-hikma` (`isPrivate == false` verified), `d1c6c42ffd6a70782d1b7d1b355979d40da130eb` (`+1` amended DCO commit on `origin/main @ 2f68f45a54c4`; `DIRTY=0`, `PYC=0`, `REMOTE_REF=0`)
- **Timestamp (UTC):** `2026-11-26T12:38:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model zai-glm-5-3`) -> **`NEEDS_FIX`** (single R12 parity gap: missing `Classical`/`Classical.choice` in `heritage-exact-operators/verify_s90_heritage_operators.py:41-64` vs `verify_s89_heritage_atlas.py:420` & `verify_s92_raw_arabic_mesh.py:171`; all other audited items pass)
  2. `grok 1.0.92` (`-m grok-4.7-build-fast`) -> timed out (`exit 124`, partial notes only)
  3. `qwen` (`-m qwen4-max`) -> timed out (`300s` wall-clock budget)
  4. **Direct Router Verification:** reproduced both `S90` `--standalone`/R12 parity defects and verified all `B1–B4`/`A1–A3` closures, 6-mode `verify_all_standalone.py`, 7 R5 test suites, live `Lean 4.36.0` compilation, `aletheia v1.4.0 audit-check`, live `merge-tree`, and SHA-256 manifest.

---

## 1. Overall Verdict: **NEEDS_FIX (minor, S90 parity)** — `B1`, `B2`, `B3`, `A1`, `A3`, and `S89`/`S92` `B4`+`A2` pass; `verify_s90_heritage_operators.py` `--standalone`/R12 gate needs `2`-line parity fix

### Closed (directly verified + external confirmation)
- **`B1` (Internal Codenames / Home Paths):** `0` hits for `Track S*`, `CS-08`, `WSP-Gym`, or home-dir paths across all 30 diff files, docs, reports, and certificates.
- **`B2` (Novelty Consistency):** `README.md`, `PREREGISTERED_HYPOTHESES.md`, all `REPORT.md`s, oracles, verifiers, and certs agree: prior art & initial 4 studies = `N0`, 3 captured studies = `N1`, `0` inconsistent `N2` claims.
- **`B3` (`full_replay=False` Leaf Pinning):** Re-hashed tampered certs rejected under **BOTH** `full_replay=False` and `full_replay=True`:
  - `S89`: mutated `inventory_sha256` -> `BAD_INV_SHA`; mutated `repo_commit_sha` -> `BAD_P1_COMMIT_SHA`.
  - `S92`: mutated `anchor_pin` keys/sha -> `ANCHOR_PIN_KEYS` (also pinned `EXPECTED_ANCHOR_INTERNAL_SHA256`); mutated `token_count` -> `INT_TOO_SMALL`; mutated treatise `sha256` -> `TREATISE_PIN_MISMATCH`. *(Note: S89 & S92 `--check` / full replay pass `PASS`.)*
- **`S89` & `S92` `B4` + `A2`:** Under offline `env -i PATH=/usr/bin:/bin HOME=/nonexistent`, both `verify_s89_heritage_atlas.py --standalone` and `verify_s92_raw_arabic_mesh.py --standalone` reject tampered `.lean` files (`sorry`, `bv_decide`, `Classical.choice`) with `LEAN_SHA_MISMATCH` (`RC=2`), and `README.md:118` accurately distinguishes offline SHA/static gates from live `Lean 4.36.0` compilation.
- **`A1` & `A3`:** Consistently state `55` headline (`58` total) pure-`Init` theorems (`17 + 20 + 18` headline; `21` declarations in `RawArabicHigherOrderMesh.lean`) and distinguish strict min-len `>= 4` Saheeh cross-lemma gap (`+0.1802..+0.3624`) from full 6-row table floor (`+0.0412..+0.3624`).

### Open (`S90` `--standalone` / R12 Static-Gate Parity Gap — directly reproduced)
1. **`heritage-exact-operators/verify_s90_heritage_operators.py:41-64` & `:1139-1148`:**
   - **Defect (reported by `zai-glm-5-3` & reproduced):** `_LEAN4_BANNED_RE` (`:41-64`) omits `Classical` and `Classical.choice`, whereas `verify_s89_heritage_atlas.py:420` enforces `LEAN4_CLASSICAL_CHOICE` (`\bClassical\.choice\b`) and `verify_s92_raw_arabic_mesh.py:171` bans bare `Classical`.
   - **Offline `--standalone` Parity Gap (directly reproduced):** `mode == "standalone"` (`verify_s90_heritage_operators.py:1139-1148`) runs `_load_track_artifacts(root, live_lean=False)` and rebuilds the certificate without verifying `l_sha == PINNED_LEAN_SOURCE_SHA256` (whereas S89 `:1344` & S92 `:1389` both enforce their pinned `.lean` SHA-256 in `--standalone`). Consequently, appending `open Classical in theorem evil_cl : True := by trivial` or `@Classical.choice True ⟨trivial⟩` to `HeritageExactOperators.lean` causes `verify_s90_heritage_operators.py --standalone` (explicitly listed in `README.md:146`) to exit **`RC=0`** emitting a modified certificate! *(While `verify_all_standalone.py` & `--check` catch the digest mismatch afterwards, `verify_s90_heritage_operators.py --standalone` itself should fail closed on tampered `.lean` sources just like S89 and S92.)*
   - **Minimal 1-step Fix:** Add `\bClassical(?:\.[A-Za-z0-9_]+)?\b` to `_LEAN4_BANNED_RE`, check `(l_sha, tc_sha, lk_sha) == (PINNED_LEAN_SOURCE_SHA256, PINNED_LEAN_TOOLCHAIN_SHA256, PINNED_LAKEFILE_SHA256)` in `mode == "standalone"`, update `verify_s90_heritage_operators.py`'s expected SHA-256 in `verify_all_standalone.py` (`HeritageExactOperators.lean` and `s90_heritage_operators_certificate.json` stay untouched).

---

## 2. Re-Executed Gates (Direct)

| Gate | Result |
|---|---|
| Live upstream `merge-tree` (`/dev/shm` scratch clone) | `live/main` (`41d0beba...`), `live/pr-10` (`1ab43056...`): **`2/2 RC=0`** |
| `verify_all_standalone.py` (6 modes: `-I -B`, `-I -O -B`, `-I -B -W error` × Lean / `env -i PATH=/usr/bin:/bin HOME=/nonexistent`) | **`6/6` bit-identical**: stdout SHA `2aff6296c0cb65511f5d07e27eeaeb4b4868ddacca2ae37458a9b8622612bfc6`, `--json` SHA `c84d5f2cd7c05e3bc619b6950fd10eb0e7d4b00511334a86c3e2ac78f7049fa8` |
| Cold `Lean 4.36.0` & verifier `--check` | All 3 `.lean` files compile cleanly under `env -i HOME=/nonexistent` (`17/17` & `20/20` axiom prints `⊆ {propext, Quot.sound}`; `verify_s92 --verify-lean`: `LEAN_OK theorems=18`); `verify_s89 --check`, `verify_s90 --check`, `verify_s92 --check` all **`PASS`** |
| All 7 R5 test suites (`-I -B`) | `8/8`, `15/15`, `7/7`, `18`, `test_arabic_lexicon_r5`, `10/10`, `10/10`: **`7/7 PASS`** |
| Static audit (`aletheia v1.4.0 audit-check --lean-audit`) | **`PASS`** (`109` files, `34` `.py`, `8` `.json`, `3` `.lean`, `0` findings) |
| Key 13-file SHA-256 manifest | **`13/13` match author** |

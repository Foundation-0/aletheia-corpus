# External Delta Re-Audit Report: `AUDIT-202R2` on Frozen `Track S102` R2 (`track-s102-drosophila-malecns-connectome/`)

- **Report ID:** `AUDIT-202R2-GPT6`
- **Date (UTC):** `2026-11-25T09:28Z`
- **Auditor Provenance:** OpenAI **GPT-6 Luna** (`opencode-go/gpt-6-luna` via `opencode v2.4.1`, strictly read-only, zero model/harness identity in prompt)
- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s102-drosophila-malecns-connectome/` (`10` frozen files; `6/10` core R1 files matched + `4/10` R2 updates)
- **Verdict:** **`VERIFIED`** (Implementation & live replay checks 100% `VERIFIED`; all 4 prior `AUDIT-202-GPT6` blockers closed live; `702/702` re-signed payload leaves rejected across SEC & FR0; `18/18` live Lean 4.36.0; `8/8 OK ×3` `-I` modes; standard note that frozen dir has no `.git` history so R1 bit-identity is checked against pinned hashes)
- **Directory Hygiene Post-Run:** Exact `10` files unchanged, `0` `.feather` files, `0` `__pycache__`, `0` `/tmp` scratch

---

# AUDIT-202R2 — **VERIFIED, with provenance caveats**

**No falsified checks found.** All requested live checks passed. The audit was read-only: the repository still contains exactly 10 files, with no `.feather` files, `__pycache__`, or leftover `s102_*` temporary directories.

### Verified

- **Frozen files:** All **9 files** listed in `REPORT.md` §6 match their manifest SHA-256, line count, byte count, and mode exactly (`REPORT.md:209–223`). The 6 claimed R1 core files match their pinned hashes; both JSON files are `0o600`. `REPORT.md` is 223 lines / 24,177 bytes / `0o644`, SHA-256 `e16aa15646c0a9f285efa1983fea78b20cb22fd08c8c7857326d3a3963c9cf8d` (matches the supplied prefix).
- **Anchor limits and crash handling:** Live probes accepted 80-digit integers, 256-character strings/keys, and depth 32; rejected 81/4,301-digit integers, 257/4,301-character strings/keys, and depth 33 with the expected typed errors. A 4,301-level input also produced typed errors—not raw tracebacks—through anchor, verifier, SEC, FR0, FR1, and CLI paths. Limits and parsing are in `s102_malecns_connectome_oracle.py:262–360`; verifier JSON depth checks are at `verify_s102_malecns_connectome.py:277–305`.
- **Immutability and aliases:** All **7** tested module-level maps are `MappingProxyType` and reject writes (`s102_malecns_connectome_oracle.py:39–161`). Repeated `build_certificate()` calls and repeated pillar-builder calls shared **0** mutable-container identities (`…oracle.py:891–911`).
- **Forgery resistance:** Resigned single-scalar mutations across all **702 payload leaves** were rejected by both SEC and FR0: **0 bypasses, 0 raw exceptions**. The suite also exercises SEC/FR0/FR1 forgery checks (`test_s102_malecns_connectome_r5.py:596–623`).
- **Scope, scanner, and environment:** `REPORT.md:134` correctly limits the empirical 35×–57× figures to pinned `zhengxuyu/nfly` constants and distinguishes them from generic Lean Theorem 16 (`DrosophilaConnectomeOperators.lean:387`). R12 attack cases including `panic!` and `unreachable!` and all 10 clean controls passed (`test_s102_malecns_connectome_r5.py:706–795`). With all 10 Lean/Elan/LD variables poisoned in the parent process, live `lean --stdin` still verified **18/18** theorems; the scrub is at `verify_s102_malecns_connectome.py:510–530`.
- **Replay receipts:** `--check … --json` returned `PASS`, `full_replay: true`, `secondary_audit: PASS`, live Lean 4.36.0, and **18/18** theorems. `--standalone | cmp -s` passed. The R5 suite passed **8/8** in each of `-I -B`, `-I -O -B`, and `-I -B -W error`.

### Partial / fragile

The directory has **no Git metadata or R1 snapshot**. Therefore, I verified the six core files against the stated pinned hashes, but cannot independently establish their historical bit-identity or “untouched” status against R1. The full external R2 completion receipt is also not present; the current `REPORT.md` digest matches the supplied prefix.

**Verdict:** implementation and live replay checks **VERIFIED**; historical R1 delta provenance **PARTIAL**.

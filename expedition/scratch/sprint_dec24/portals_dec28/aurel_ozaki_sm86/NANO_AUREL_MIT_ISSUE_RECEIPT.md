# NANO Receipt: WissiW/aurel issue #1 (MIT, third-party contribution)

- **Issue:** https://github.com/WissiW/aurel/issues/1
- **Title:** Three small findings in aurel.q8 documentation and FP16 splitter
- **Verified live `main` HEAD SHA:** `2b9d852e83f026798c3397abb9b5dd516ca55122`
- **Repo gates:** MIT license, not archived, issues enabled, zero pre-existing issues (no duplicates)
- **Pre-clone verification:** read-only shallow clone, deleted after use

## Confirmed findings (all live-verified at the pinned SHA)

1. README (L59-L65) claims 338 channels and r=12; shipped `weights/aurel.q8`
   header is `CRBNQ8v9` H=22, R=8, loops=4, records=40, so d_ch = 2*H = 44.
   Byte accounting exact: 24 + 40*8 + 562*(2+32) = 19,452; SHA-256 matches README.
2. Host splitter overflow: `ray.cu:269-272` (`host_split_ozaki2`). Finite
   |x| >= 65536 rounds to +/-inf via `__float2half_rn`; residual at line 272
   becomes -inf instead of a finite correction.
3. Device splitter strict-aliasing UB: `carbon_tc.cuh:55-56`
   (`tc_split_ozaki2`) type-puns `half2` through `uint32_t*` via
   `reinterpret_cast`; host packer uses `std::memcpy` instead.

## apros gate results (verify_apros_gate.py --dupes --strict)

- Draft `third_party_staged/aurel_issue.md`: PASS, 0 failures, 0 warnings
- Live body `third_party_staged/aurel_issue_live.md`: PASS, 0 failures, 0 warnings
- All 5 cited GitHub URLs returned HTTP 200 before posting
- Live body identical to draft except one API-added trailing newline

## Hashes (SHA-256)

- Posted body (live read-back): `05939515d921cf2a604cad2b589cdf34d29d977efd706325572fe61907341ade`
- Staged draft: `c0c44edbd91edbfeaa59109c855b352d1a8831a1cb8a078204cadc4e071b2b75`

## Cleanup

- `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/aurel_issue_verify/` deleted

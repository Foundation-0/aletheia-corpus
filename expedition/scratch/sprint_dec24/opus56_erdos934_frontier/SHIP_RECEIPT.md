# SHIP RECEIPT: Erdős 934 N1 → math0
- **PR:** https://github.com/Foundation-0/math0/pull/362
- **Commit:** `fd903fdaa9e98c877d262b084dbe3b4e49670dfe`
- **Branch:** `feat/erdos934-local-bound-and-spectral-gap` off `origin/main` @ `f194310`
- **Dir:** `erdos_934_local_bound/`
## Gates
- **3x R4** (`-I -B`, `-I -O -B`, `-I -B -W error`): exit 0, zero stderr, stdout 3065 B
- **Stdout SHA-256 (identical x3):** `fb2c5dd14027f2555c5929b830ad8235bfd4ede9e2af077babf1f9c77a297b1d`
- **SHA256SUMS:** 3 files, `sha256sum -c` 100% OK
- **Zero floats, zero bare asserts** (AST-verified)
## Verifier
- **38 PASS, 0 FAIL**; **14 negative controls** (NC1–NC14)
- New: NC11/NC12 (INF sentinel), NC13 (local_ok admissibility + charges), NC14 (primality guard)
## Apros `--dupes --strict`
- README: **0/0 PASS** (3 A8 warn); proof doc: **0/0 PASS** (9 A8 warn)
- Staged PR body: **0/0 PASS** (2 A8 warn); live PR body: **0/0 PASS** (3 A8 warn), posting line x1
## Files
- `README.md` `c1b0b3ba...e642663`
- `ERDOS934_LOCAL_BOUND_AND_SPECTRAL_PROOF.md` `6af69cf3...ebf144d`
- `verify_erdos934.py` `73340c68...d16a03`
- `SHA256SUMS` (3 entries)

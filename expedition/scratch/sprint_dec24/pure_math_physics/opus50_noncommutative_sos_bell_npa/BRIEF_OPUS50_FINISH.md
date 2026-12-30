ALETHEIA-SCOPE: pure-lean
# Resume & Seal: Exact-Rational Noncommutative SOS Bell / NPA / DI-Randomness Certificates

## Context
Your prior run in this exact directory (`OUT=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus50_noncommutative_sos_bell_npa`) already built the 23 exact-rational certificates in `certificates/`, `generate_nc_sos_bell.py`, `verify_nc_sos_bell.py`, `independent_recheck.py`, `mutate_nc_sos_bell.py`, `nc_realize.py`, `nc_sdp_core.py`, `PRIOR_ART_NC_SOS_BELL.md`, and `run_r4.sh`, and timed out right while finishing the mutation harness / final report.

**DO NOT regenerate certificates from scratch unless one fails verification!** Pick up directly from the existing files on disk and cleanly seal the package.

Environment: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`.
Do NOT push to GitHub or any external service.

## Checklist to Finish & Seal
1. **Verify All Existing Certificates & Zero-Float Strictness:**
   - Run `python3 -I -B verify_nc_sos_bell.py` across all certificates in `certificates/` (inspect all 23 certificates; confirm whether any `C*` DI-randomness or `B03` cert was still pending — if all 23 pass cleanly, lock them; only add/fix if a certificate fails or was left half-written).
   - Ensure `verify_nc_sos_bell.py` enforces ALL strict zero-trust input checks learned across recent audits:
     - `re.fullmatch` (NEVER `re.match` with `$`!) on rational strings and IDs; reject `-0`, leading/trailing whitespace/newlines, malformed denominators
     - Strict JSON hooks rejecting duplicate keys, float literals (`parse_float` raises), `NaN`/`Infinity`, unpaired UTF-16 surrogates, booleans where ints are expected (`isinstance(x, bool)`)
     - Exact symmetric rational $LDL^\top$ PSD verification checking every pivot $\ge 0$ AND verifying every zero pivot has an identically zero remaining Schur row/column
     - Statement / inventory / manifest binding (cannot silently swap IDs or bounds)
     - ZERO bare `assert`s, ZERO `float`s anywhere in `verify_nc_sos_bell.py` or `independent_recheck.py`, clean `with open(...)` file closing (`0` `ResourceWarning`s under `-W error`!).
2. **Run Independent Recheck (`independent_recheck.py`):**
   - Confirm `independent_recheck.py` shares ZERO code with `verify_nc_sos_bell.py`, verifies ALL certificates completely (no skip cutoffs!), and passes under `-I -B`, `-I -O -B`, and `-I -B -W error` with `0` stderr. Save `independent_recheck_report.json`.
3. **Complete & Run Mutation Harness (`mutate_nc_sos_bell.py`):**
   - Finish `mutate_nc_sos_bell.py` (covering semantic SOS/NPA perturbations, PSD pivot/zero-pivot Schur tampering, noncommutative monomial commutator/relation tampering, exact witness violations, strict-parser attacks including `-0\n`, duplicate keys, bool-as-int, float literals, ID swaps, manifest tampering).
   - Achieve **`100%` kill rate (`0` survivors)** and save `mutation_report.json`.
4. **Run Full `3x R4` Parity (`run_r4.sh` -> `R4.json`):**
   - Execute `verify_nc_sos_bell.py`, `independent_recheck.py`, AND `mutate_nc_sos_bell.py` under `-I -B`, `-I -O -B`, and `-I -B -W error`.
   - Confirm exit `0`, `0` stderr bytes, and byte-identical stdout per script! Record exact digests in `R4.json`.
5. **Write Final Report & Seal `SHA256SUMS`:**
   - Write `OPUS50_NC_SOS_BELL_NPA_REPORT.md` with:
     - Full table of all certificates: ID, family (Bell / Contextuality / NPA Level / DI-Randomness), exact rational bound, quantum witness (if sharp) or gap, basis size & PSD block pivots (pos/zero/neg), novelty tag (`N0` / `N1_provisional` — honest Law 4, citing exact literature!), and verification status.
     - Exact summary of `independent_recheck_report.json`, `mutation_report.json` (`X/X` killed), `R4.json` (`3x R4` parity), and `0` runtime floats.
     - Clear verification of `PRIOR_ART_NC_SOS_BELL.md` (no overclaimed priority; separate exact rational SOS proofs from floating-point SDP bounds honestly).
   - Generate deterministic `LC_ALL=C` `SHA256SUMS` covering all release files (excluding `SHA256SUMS`, `BRIEF_*`, and `*.log`) and verify `sha256sum -c SHA256SUMS` exits `0`.

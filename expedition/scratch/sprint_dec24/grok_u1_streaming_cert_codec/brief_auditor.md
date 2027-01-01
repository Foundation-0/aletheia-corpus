# Brief: `u1-auditor-r4` — Swarm T Auditor (Independent R4 + Bit-Exact SHA-256 + Upstream Readiness)

## Mission
Adversarially verify EVERY artifact produced by `@hf-range-indexer`, `@lossless-shard-codec`, and `@mech-a-upstream-coder`, kill any unverified extrapolation, and assemble a shippable package summary.

## Verification Checklist
1. **R4 3-Mode Parity:** Run every `.py` script in `$WORKDIR/ns_cert_stream/` and `$WORKDIR/mech_a_pack/` under:
   - `python3 -I -B <script>`
   - `python3 -I -O -B <script>`
   - `python3 -I -B -W error <script>`
   Confirm 0 bare `assert`s (`ast` scan), exit code 0, deterministic outputs.
2. **Real HF Sample Audit:** Verify that `@hf-range-indexer` stayed strictly under the `60 MB` download cap, that real tar headers from `tristanbuckmaster/navier-stokes-certificate` parsed without error, and that `@lossless-shard-codec`'s roundtrip decode matches the exact original SHA-256 bit-for-bit on EVERY tested real sample!
3. **Honest Numbers Check:** Ensure Tier-2 lossless compression projections clearly separate REAL measured ratios (and state sample size/byte classes!) from Tier-3 Mechanism-A structural reduction (`75,799/80,670` port files).
4. **Hygiene Check:** Verify zero `/home/` paths, zero secrets, zero internal codenames in all deliverable code and markdown docs.
5. Write `$WORKDIR/U1_SHIP_AUDIT_REPORT.md` with exact SHA-256 checksums, R4 pass table, real measured compression table, and clear GO / HOLD verdict for:
   - (a) Publishing `ns_cert_stream` to `Foundation-0/navier-stokes-cert-lab` (or `Foundation-0/continuum`), and
   - (b) Opening an upstream issue/PR on `tristanbuckmaster/navier-stokes` / `navier-stokes-certificate-audit`.

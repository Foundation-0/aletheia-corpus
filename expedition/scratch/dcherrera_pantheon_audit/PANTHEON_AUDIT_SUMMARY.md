# Pantheon clean-room audit — dcherrera/Pantheon
Scope: read-only shallow clone, inspected then removed. No source copied.
Oracle: verify_pantheon_invariants.py (Fraction-exact, 0 bare assert).

## License and contribution terms
- LICENSE is GNU AGPL v3 text; NOTICE/SPDX state AGPL-3.0-or-later.
- CLA_REQUIRED=YES: CLA.md (ICLA v1.0) plus CLA-CORPORATE.md.
- .cla/signatures.md is the append-only roster (owner entry only at clone).
- DCO Signed-off-by required; CI checks DCO, CLA roster, SPDX headers.
- Siblings Foundry and tensorswarm show the same AGPL + CLA pattern.
- gh CLI needed auth (401); REST API showed 0 issues and 0 pull requests.

## Claim A: QWEN35_FUSE logit equivalence
- Mask: cached strtol(QWEN35_FUSE, base 0), default 0xFF. bit0 SSM proj4,
  bit1 SSM out+residual, bit2 attn qkv, bit3 attn norm+rope, bit4 MoE pre,
  bit5 MoE post, bit6 slots shexp gate/combine/residual, bit7 slots attn gate.
- Claim: each fused segment is bit-identical to its stand-alone kernels.
- Exception: bit3 qknorm+rope contracts by ~1 ulp, so the CPU bit-identical
  reference runs QWEN35_FUSE=0x37 (bit3 off) with FLASH off.
- Flash prefill is argmax-exact only (~1e-6 drift, different reduction order).
- Oracle: FMA (one rounding) <= half ulp of exact result; unfused mul-then-add
  <= two ulp of operand scale; a concrete f32 fused-vs-unfused diff was found.
- Bit identity needs exact representability or identical rounding points.
- f32 addition is non-associative (witness at 2^24); order changes sums.
- Sub-ulp logit margins can collapse to a tie; argmax then flips to tiebreak.
- Parse seams: garbage -> 0 (all off, silent), -1 -> all bits on, 010 -> octal 8,
  value cached once per process.

## Claim B: memory admission and scheduling
- Charged gate (lock-held check+charge): bytes <= MemAvailable - outstanding
  - reserve; outstanding = admitted minus anon-RSS growth since first admission.
- Boundary exact: equal admits, +1 byte refuses, avail <= reserve refuses all.
- Sequential charged admissions cannot oversubscribe a snapshot budget.
- Preflight pn_admit_request holds no reservation on a snapshot: two concurrent
  checks can pass the same budget (TOCTOU reproduced). Cross-process same.
- Fail-open: zero-byte passes; MemAvailable read as 0 admits; PN_HOST_ADMIT=0 off.
- Reserves: preflight max(1 GiB, 15% MemTotal) via double (inexact >2^53);
  charged gate default 1536 MiB. Meminfo/RssAnon KiB convert by exact 1024x.
- LUT truncation <1 byte vs exact; cost monotone; past 32k it extrapolates
  linearly and underprices any superlinear truth.
- Seam: die CAP window = die_free/per-token ignores the LUT/4 die-cost term,
  so the capped window can still exceed die free (oracle C08, concrete).
- Floored per-die KV shares sum below whole-model KV (undercharge, C07).
- fit_units/load sums are unchecked uint64 in C: oracle reproduces a wrap
  that passes a room test the exact sum fails (C09). Needs saturation.
- Stale anon baseline undercounts regrowth below it (A08); release floors at
  zero, masking double-release desync (A10). Ladder monotone (slots, window).

## Clean-room theorem seams
1. Saturating fit/load sums restore the admission inequality for all uint64.
2. CAP soundness needs die window solved vs full die cost (KV + LUT/4).
3. Charged invariant sum<=avail-reserve under one lock; snapshot preflight
   cannot offer it without a reservation protocol.
4. Fused/unfused identity iff no differing double-rounding (bounds in E03/E04).

## Verification
- 45/45 pass under python3 -I -B, -I -O -B, and -I -B -W error; outputs identical.
- Clone removed; audit directory holds zero AGPL files.

# BSD candidates feasibility verdict — read-only scout (2026-12-20)

Overlap check: 0 files under `RankCircuits/Cash/` (incl. `Cash/L/`) or `HeckeWeil/AR/`
appear in `bsd_verge_scan/merged_files.txt` (PR #4 253-file list + `7dea51c0..70a78b29` diff).
`Cash/Lemmas.lean` and `HeckeWeil/AR/WBT.lean` themselves are also absent from it.

## Candidate 1 — `OAI/NumberTheory/RankCircuits/Cash/Lemmas.lean` (261 lines)
**KERNEL_ONLY_SKIP.** The single accepted M3 motif (6 instances in `add_ok`/`mul_ok`)
is the kernel-level `field_simp` expansion
(`(↑a.p - ↑a.n) / (↑a.d + 1) = (...).eval`, 178 type + 630 value nodes).
Each proof contains exactly ONE `field_simp` source line, so the motif corresponds to
2 source lines total. Factoring it would need a lemma statement far larger than 2 lines.
The only real source duplication is the 6-line proof preamble shared by `add_ok`/`mul_ok`,
but the hypotheses differ (`okAdd` vs `okMul` unfolded), so a helper lemma costs ~5+
statement lines + 2 call sites: net ≈ 0 to +2 lines, far below the 15-line bar.

## Candidate 2 — `OAI/NumberTheory/HeckeWeil/AR/WBT.lean` (405 lines)
**KERNEL_ONLY_SKIP.** Both accepted motifs are `ring`/`linarith` normalization artifacts:
`dist x y ^ 2 = dist x y ^ Nat.rawCast 2 * Nat.rawCast 1 + 0` (12 instances) and
`1 * (1 * dist x w) ^ 2 = ...` (5 instances). They arise from the single `ring` line in
`chord_eqn` and `linarith` calls in `rectangle`, `chord_mono`, `cross_nonneg`,
`dist_sq_le_of_le`, `instIsModularLattice`. ~17 single tactic lines across 6 theorems;
the rawCast kernel statement is not naturally expressible in source, and a natural
restatement is trivially true. No net source saving possible.

## Sibling scan (zero-overlap)
- `Cash/L/*.lean` (9 files, 2084 lines): all imported and used — no dead modules.
- `Gap.lean`: apparent duplicate lemmas (`gap_sort`, `d1_sort`, ...) are a deliberate
  `Val`-namespace vs `ValLat` facade of one-line forwards to `(lenVal L).gap_*`;
  removing them changes statements/call sites — not a clean compression.
- `Cash/Lemmas.lean` `left0/left1/right0/right1`: near-identical 6-line blocks but
  statements differ in argument order; unifying saves ≤ ~10 net lines — below bar.
- No file in either directory offers ≥ 30 net lines or −1 module.

## Recommendation
**SKIP_NO_HIGH_VALUE_TARGET.** No LPI-196 Claim Issue: both verge candidates are
kernel-only `field_simp`/`ring`/`linarith` artifacts mapping to 1–2 source lines each,
and no zero-overlap sibling shows a guaranteed net-negative source/module compression.

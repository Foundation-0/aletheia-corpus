# B3 Kagome Cascade Receipt (ASTRA-7, -0.445942291)

Date: 2026-12-30 (UTC). CPU-only, CUDA_VISIBLE_DEVICES="", zero GPU, zero Lean builds,
no git push, no HF upload in this cascade step.

## Deliverables (all in ./b3_cascade/)

- FORENSIC_TIMELINE.md: internal-OK ledger, physics0#32 (-0.447865601, 14-site) ->
  jjoshua2 archived 16-site geometry (PR 359114 / commit d976b0a2, -0.445996; PR 382474,
  -0.446080) -> 68-iteration refinement + exact integer Cholesky certificate
  (-2923371010466575/6555491752645368, floored -445942291/10^9 = -0.445942291; 19,305
  positive pivots; 24/24 mutations rejected; 3x R4 byte-identical 892a0ff3704b...) ->
  live HF dataset ahrazzle/kagome-heisenberg-16site-exact-cert (81cc1f7c) and live
  Foundation-0/physics0#34 (c03ad439).
- PALOMAR_SPEC_SHEET.md: public-ready spec sheet (theorem, comparison table, jjoshua2
  provenance credit, 1-command reproduction).
- ALPHAXIV_DRAFT.md: public-ready research note (operator decomposition, exact rational
  rounding, 24/24 mutation suite, 12-site SOS handoff -1161131/2500000 = -0.4644524,
  scope boundary, reproduction links).
- NEIGHBOR_EXCAVATION_U1_U5.md: 5-lens map (18/20-site + triangular/pyrochlore/J1-J2;
  weak-monotonicity invariants; Cholesky-vs-sparse-SOS crossover; LOCK x KEY with cuprate
  t-t'-U Hubbard and math0 pure-Init Lean; Stage-1 kill gates past -0.4450, 3D pyrochlore).
- SHA256SUMS: covers the four files above; `sha256sum -c SHA256SUMS` RC=0, 4/4 OK.

## Verification (all executed, outputs read)

- apros gate `--dupes --strict` on PALOMAR_SPEC_SHEET.md and ALPHAXIV_DRAFT.md: PASS both,
  0 failure(s), 0 warning(s), RC=0. apros SKILL.md read before drafting.
- Forbidden grep `ASTRA|OPUS|VIBE|SOP-|LPI-|CS-|/home/|shahid` on both public files:
  0 matches. Extra sweep (B3, R4, Track, EXP-Q, @, em/en dash): 0 matches.
## Scope

Lower bound only; does not select gapless vs gapped spin liquid; no priority claim.
Sources read directly: ASTRA07 report, HF/physics0 ship receipt, R4.txt, MUTATIONS.txt;
reference structure from opus09 b3_cascade/.

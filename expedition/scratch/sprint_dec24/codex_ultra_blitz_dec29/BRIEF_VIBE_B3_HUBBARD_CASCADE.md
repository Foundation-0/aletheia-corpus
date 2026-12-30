# Mission: SOP-29 B3 Breakthrough Cascade Packaging for `Foundation-0/physics0#33` (Infinite 2D Doped Hubbard t=1, U=8, n=7/8 Exact Pure-Init Lean 4.37.1 Lower Bound)

Work strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero GPU, zero Lean builds. Do NOT push to GitHub or publish to Palomar/AlphaXiv/HF — produce a complete, publication-ready, `apros 0/0`-verified `B3` cascade bundle on disk.

## Required Protocol References (Read First)
1. `$HOME/.gemini/config/plugins/aletheia-research/references/BREAKTHROUGH_CASCADE_PROTOCOL.md`
2. `$HOME/.gemini/config/plugins/aletheia-research/references/NEIGHBOR_EXCAVATION_PROTOCOL.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`

## Primary T^0 Sources (Read Targeted Slices Only — NEVER Invent Numbers!)
All verified primary files live under `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867/`:
- `PHYSICS0_HUBBARD_PR_RECEIPT.md` (live PR `https://github.com/Foundation-0/physics0/pull/33`, commit `6b708ac5173b508921665cb25b9deaa5c5dec4d0`, 61 files, `studies/doped-2d-hubbard-u8-n78-exact-bound/`)
- Any `REPORT.md`, `README.md`, `R4.txt`, `SHA256SUMS`, and Lean theorem headers in that directory (inspect `ls` first!).
- Anchor facts (verify against the actual files on disk!):
  * Exact rational lower bound: $e \ge -4178090731359259806605745 / 2^{82} = -0.864008912616969980\ldots > -0.867$
  * Improvement: `+0.002991087383` over Han 2020 `K=7` (`arXiv:2006.06002`), `+0.019351087383` over `Foundation-0/physics0#31`
  * Formal proof: end-to-end pure-`Init` Lean 4.37.1 directly from CAR anticommutation relations (`lake build Hubbard` `62s`, 0 warnings; `lake env leanchecker --fresh Hubbard` `148s`, RC=0; standard axioms ONLY: `propext, Classical.choice, Quot.sound`; `6/6` Lean negative controls false)
  * Independent exact Python verifier: `3x R4` byte-identical (`2734cb4d067c9775...`, 0-byte stderr, `63/63` mutations + 4 corrupted inputs rejected), `SHA256SUMS` `60/60` OK on fresh clone.

## Deliverables (Write Under `./b3_cascade/`)
Create `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867/b3_cascade/` containing:

1. **`FORENSIC_TIMELINE.md`**: Exact chronological audit trail (from prior `physics0#31` bound `-0.883360...` to the exact rational `2^82` certificate and pure-`Init` Lean 4.37.1 proof in `physics0#33`), listing all exact commit SHAs, theorem names, file SHAs, build/checker timings, negative controls, and explicit note on the benign deflate-stream false-positive (`CS-` bytes inside `cert_main80.json.gz`, decompressed JSON clean).
2. **`PALOMAR_SPEC_SHEET.md`**: Ready-to-submit Palomar registry specification sheet (exact claim statement, exact rational bound, axioms/kernel verification recipe, negative controls, honest scope limits vs Han 2020 `K=7` and thermodynamic-limit caveats). MUST pass `apros --dupes --strict 0/0`!
3. **`ALPHAXIV_DRAFT.md`**: Publication-ready short research paper / AlphaXiv manuscript draft written in Raz's voice (`apros 0/0`):
   - Clear abstract, problem statement (infinite 2D square-lattice doped Hubbard model at $t=1, U=8, n=7/8$), exact operator-algebraic CAR lower-bound formulation (zero floating-point trust in the certificate), pure-`Init` Lean 4.37.1 architecture, independent exact Python verification & mutation suite, exact comparison with prior certified bounds (Han 2020 `arXiv:2006.06002`, `physics0#31`) and variational/DMRG benchmarks, and honest scope / limitations.
   - ZERO internal IDs (`OPUS-*`, `ASTRA-*`, `VIBE-*`, `SOP-*`, `LPI-*`, `CS-*`, `Track *`, `EXP-Q*`, `B3`, `Door *`), ZERO em dashes (`—` or `–` as prose dashes), ZERO `@`-mentions, ZERO `/home/<user>` paths, ZERO model/vendor/CLI names!
4. **`NEIGHBOR_EXCAVATION_U1_U5.md`**: Complete 5-Lens (`U-1..U-5`) Neighbor Excavation map following `NEIGHBOR_EXCAVATION_PROTOCOL.md`:
   - `U-1` (Composite / Parameter Sweep): exact extensions to $U \in \{4, 6, 12\}$, $t' \ne 0$ next-nearest-neighbor hopping (cuprate stripe regime), and $n = 15/16, 3/4$
   - `U-2` (Parameter-Free Invariant): the underlying pure-`Init` CAR sum-of-squares + rational `LDL^T` proof skeleton independent of lattice geometry
   - `U-3` (Cluster Crossover $N^*$): where the 2-body / 4-fermion SOS cluster hierarchy hits RAM/complexity walls vs symmetry-block reduction
   - `U-4` (Dual / Cross-Domain Transfer): direct typed operator map to infinite 2D Kagome spin-1/2 Heisenberg (`physics0#32`), 2D $t$-$J$ model, and ab initio quantum chemistry / molecular electronic-structure lower bounds
   - `U-5` (Depth-2 Falsifiable Stage-1 Proposals): 3 concrete follow-on experiments with sharp rational kill gates!
5. **`SHA256SUMS`**: SHA-256 checksums of all 4 files above (verified with `sha256sum -c SHA256SUMS`).

## Verification Gates
- Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on BOTH `PALOMAR_SPEC_SHEET.md` and `ALPHAXIV_DRAFT.md` — MUST achieve `0` failures and `0` warnings!
- Run a grep check across `PALOMAR_SPEC_SHEET.md` and `ALPHAXIV_DRAFT.md` confirming zero `/home/`, zero internal IDs (`OPUS-`, `ASTRA-`, `SOP-`, `LPI-`, `CS-`, `EXP-Q`), zero em dashes.
- Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867/B3_HUBBARD_CASCADE_RECEIPT.md` (`<= 35` lines) summarizing all 4 files, their SHA-256s, exact `apros 0/0` gate outputs, and the top 3 `U-5` depth-2 follow-ons.

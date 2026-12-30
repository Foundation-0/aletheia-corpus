# SOP-29 B3 Breakthrough Cascade Packet: Infinite 2D Kagome Spin-1/2 Heisenberg Exact World Record (`-0.445942291`)

Work strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero GPU, zero Lean builds, no git push or HF upload. Read `$HOME/.agents/skills/apros/SKILL.md` BEFORE drafting `PALOMAR_SPEC_SHEET.md` and `ALPHAXIV_DRAFT.md`.

## Primary T^0 Sources (Read Directly — Zero Fabrication!)
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra07_kagome_beat_446/ASTRA07_KAGOME_BEAT_446_REPORT.md`
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra07_kagome_beat_446/ASTRA07_HF_AND_PHYSICS0_SHIP_RECEIPT.md`
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra07_kagome_beat_446/R4.txt`
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra07_kagome_beat_446/MUTATIONS.txt`
- Reference structure from our prior B3 cascade: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus09_hubbard_beat_han_867/b3_cascade/`

## Deliverables (write inside `./b3_cascade/`)
Create `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra07_kagome_beat_446/b3_cascade/` containing:
1. **`FORENSIC_TIMELINE.md`**: Exact chronological audit trail (internal-OK ledger record) from `Foundation-0/physics0#32` (14-site `-0.447865601`) -> `jjoshua2`/collaborators archived 16-site geometry (`lefttosolve2/open-math-agents` PR 359114 / commit `d976b0a2`, `-0.445996`) and PR 382474 (`-0.446080`) -> 68-iteration refinement & independent exact integer Cholesky certificate (`-2923371010466575 / 6555491752645368`, rounded down `-445942291/10^9 = -0.445942291`, `19,305` positive integer pivots, `24/24` mutations rejected, `3x R4` byte-identical `892a0ff3704b...`) -> live HF dataset `https://huggingface.co/datasets/ahrazzle/kagome-heisenberg-16site-exact-cert` (`81cc1f7c`) and live `Foundation-0/physics0#34` (`c03ad439`).
2. **`PALOMAR_SPEC_SHEET.md`** (**PUBLIC-READY, MUST PASS `verify_apros_gate.py --dupes --strict` `0/0`!**):
   - Zero internal IDs (`ASTRA-*`, `OPUS-*`, `VIBE-*`, `SOP-*`, `LPI-*`, `CS-*`, `Track *`, `EXP-Q*`, `B3`, `R4` jargon), zero em dashes, zero `@`-mentions, zero `/home/<user>` paths, zero model/CLI names.
   - Exact theorem statement (`e0 >= -445942291/10^9 = -0.445942291` for the infinite 2D kagome spin-1/2 Heisenberg antiferromagnet and every periodic $L \times L$ rhombic torus $L \ge 6$), explicit comparison table (vs `#32`, PR 382474 `-0.446080`, PR 359114 `-0.445996`, Depenbrock–McCulloch–Schollwoeck DMRG `-0.4386(5)`, Yan–Huse–White `-0.4332`), explicit provenance credit to `jjoshua2` and collaborators, and exact 1-command reproduction via HF dataset + `Foundation-0/physics0#34`.
3. **`ALPHAXIV_DRAFT.md`** (**PUBLIC-READY, MUST PASS `verify_apros_gate.py --dupes --strict` `0/0`!**):
   - Concise, dense, publication-ready research note in Raz's voice covering operator decomposition (16-site cluster, half-turn entropy cut, mirror averaging, two overlapping consistency conditions, SU(2) + parity block reduction to 25 blocks / 19,305 integer Cholesky pivots), exact rational rounding, adversarial mutation suite (`24/24`), companion 12-site integer SOS handoff (`-1161131/2500000 = -0.4644524`), honest scope boundary (lower bound only, does not select gapless vs gapped spin liquid), and reproduction links (`physics0#34` + HF dataset).
4. **`NEIGHBOR_EXCAVATION_U1_U5.md`**: 5-lens neighbor excavation (`U-1` compositional multiply to 18/20-site kagome clusters & triangular/pyrochlore/J1-J2 lattices; `U-2` parameter-free invariants like weak-monotonicity cut geometry; `U-3` crossover break between integer Cholesky block size and sparse rational SOS; `U-4` dual `LOCK x KEY` with cuprate `t-t'-U` Hubbard and `Foundation-0/math0` pure-`Init` Lean; `U-5` depth-2 falsifiable Stage-1 kill gates for pushing past `-0.4450` or certifying 3D pyrochlore spin-1/2 Heisenberg!).
5. **`SHA256SUMS`**: Covering the four files above (`sha256sum -c SHA256SUMS` RC=0).

## Final Verification & Receipt
- Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on `b3_cascade/PALOMAR_SPEC_SHEET.md` AND `b3_cascade/ALPHAXIV_DRAFT.md` — BOTH must return `0 failure(s), 0 warning(s)`!
- Run `grep -nE "ASTRA|OPUS|VIBE|SOP-|LPI-|CS-|/home/|shahid" b3_cascade/PALOMAR_SPEC_SHEET.md b3_cascade/ALPHAXIV_DRAFT.md` — must return 0 matches!
- Write compact receipt (`<= 35 lines`) at `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra07_kagome_beat_446/B3_KAGOME_CASCADE_RECEIPT.md`.

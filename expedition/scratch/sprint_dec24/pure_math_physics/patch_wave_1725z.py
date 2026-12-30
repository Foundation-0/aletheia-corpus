import pathlib

root = pathlib.Path.home() / 'Projects/expedition'

# ---------- 1. EXPERIMENTATION_QUEUE.md ----------
q = root / 'cartography/EXPERIMENTATION_QUEUE.md'
lines = q.read_text(encoding='utf-8').splitlines(keepends=True)

blockquote = (
    "> Dec 30 17:25Z `SOP-7`/`SOP-8`/`SOP-12` Closed-Wave Ledger Sync `WAVE_SYNC_DEC30_1725Z` COMPLETED "
    "(2026-12-30T17:25Z, receipt-backed, CPU-only): `Moissanite-Labs/kernels#102` @ "
    "`0a2cc32b10804bd37a740a11b05b2189da7592cd` LIVE — `studies/pretrained-graph-epigate-256k/` (`52` files, "
    "`1.11 MiB < 2 MiB`, `WEIGHTS=0`, `352/352` mutations, `3x R4`, apros `0/0`, fresh-clone verified): frozen "
    "`SmolLM2-360M` rescues poisoned 256K `161/576 -> 533/576` (`0/4,520` decoys, `0.9700` OOD AUROC, `824.73 MiB` "
    "flat vs Full-KV OOM at `112,237` tok); `Qwen2.5-0.5B` `0.9427` OOD AUROC / `357/576` exact octets; learned "
    "pointer `256K` `15/72`. `OPUS-46` COMPLETE — `16/16` exact-rational plain Flag Algebra certs (`6` graph, `10` "
    "3-graph, `6` sharp incl. `pi(F5)=2/9` & `ind(K4-,K4-free)=16/27`, `16x N0`), `259/259` mutations killed, "
    "`R4_pass=True`, `SHA256SUMS` verified, zero-leak blinded snapshot `hypergraph_flags_blinded_r1` sealed (queued "
    "for `ASTRA-46-AUDIT`). `CLAUDE-OPUS-50` LAUNCHED (new `LPI-430` ALIVE, row 165 `QUEUED`) — exact-rational "
    "NC-SOS/NPA Bell + DIQRNG certificates. No open rows referenced kernels#102/OPUS-46 (worker-owned dirs, own "
    "receipts) — no closures required; row 165 added +1. Open WIP recount 22 -> **23** matching rows <= 25 (SOP-12 "
    "cap respected). `coordinator_crystal.md` trimmed < 24,000 B (lossless archive in scratch); `kaizen-core.md` "
    "28,672 B size warning noted, not truncated. Receipt: "
    "`scratch/sprint_dec24/pure_math_physics/WAVE_SYNC_DEC30_17Z_RECEIPT.md`.\n"
)
row165 = (
    "| 165 | **`EXP-Q-DEC30-OPUS50-NC-SOS-BELL-NPA`** (`CLAUDE-OPUS-50` / `LPI-430`, exact-rational zero-trust-surface "
    "NC-SOS/NPA certificates for Bell inequalities + DIQRNG min-entropy bounds) | `2026-12-30` | `TBD` | "
    "Noncommutative Sum-of-Squares (NPA) exact-rational certs: `I_{3322}`, `CGLMP_3/4`, `I_{4422}`, sharp Pythagorean "
    "Tilted-CHSH `20/7` & `52/17`, `Mermin-3`, `GYNI`, `Peres-Mermin`, `KCBS`, `Elegance`, `Hardy`, `BC_3/4`; sharp "
    "Pythagorean DIQRNG min-entropy bounds (`S in {46/17, 14/5, 82/29} => P_guess in {12/17, 3/5, 15/29}`). CPU-only "
    "exact-rational. Dir: `scratch/sprint_dec24/pure_math_physics/opus50_noncommutative_sos_bell_npa/`. "
    "| `@cpu-strike` (`$0`) | **`QUEUED`** |\n"
)

out = []
inserted_bq = inserted_row = False
for ln in lines:
    out.append(ln)
    if not inserted_bq and 'WAVE_SYNC_DEC30_17Z` COMPLETED' in ln:
        out.append(blockquote)
        inserted_bq = True
    if not inserted_row and ln.startswith('| 164 |'):
        out.append(row165)
        inserted_row = True
assert inserted_bq and inserted_row, (inserted_bq, inserted_row)
q.write_text(''.join(out), encoding='utf-8')

# ---------- 2. coordinator_crystal.md ----------
cry = root / 'cartography/crystals/coordinator_crystal.md'
cl = cry.read_text(encoding='utf-8').splitlines(keepends=True)

idx_door = next(i for i, l in enumerate(cl) if l.startswith('### Door 7'))
idx_c75 = next(i for i, l in enumerate(cl) if l.startswith('- C75;;'))
idx_slot3 = next(i for i, l in enumerate(cl) if l.startswith('## Slot 3'))
assert idx_c75 < idx_slot3 < idx_door

door = cl[idx_door:]
slot2_old = cl[idx_c75:idx_slot3]

arch = root / 'scratch/sprint_dec24/pure_math_physics/coordinator_crystal_trim_archive_dec30_1725Z.md'
arch.write_text(
    '# Coordinator crystal lossless trim archive (Dec 30 17:25Z wave sync, size-gate < 24,000 B)\n\n'
    '## Archived Slot 2 rows (old compacted counterexamples C33-C75)\n\n'
    + ''.join(slot2_old) +
    '\n## Archived Slot 5 Door-7 detail (P758 / LPI-425, 2026-12-29)\n\n'
    + ''.join(door),
    encoding='utf-8',
)

new = cl[:idx_c75]
new.append('- (Old compacted counterexample rows C33-C75 archived losslessly: '
           '`scratch/sprint_dec24/pure_math_physics/coordinator_crystal_trim_archive_dec30_1725Z.md` — Dec-30 17:25Z size-gate trim.)\n')
new += cl[idx_slot3:idx_door]
new.append('### Door 7 · P758/LPI-425 (2026-12-29) — detail archived losslessly to '
           '`scratch/sprint_dec24/pure_math_physics/coordinator_crystal_trim_archive_dec30_1725Z.md`; root '
           '`scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door7_cross_repo_convergence/`. '
           'Run `bash verify.sh` + `python -B validate.py` in Door 7 before action.\n')

text = ''.join(new)

slot4_anchor = '- **Dec 30 `WAVE_SYNC_DEC30_17Z`:**'
slot4_new = (
    '\n- **Dec 30 `17:25Z`:** kernels#102 `0a2cc32b` (pretrained epigate 256K LIVE: SmolLM2-360M '
    '161/576->533/576, 0.9700 OOD AUROC, 352/352 mut); OPUS-46 COMPLETE (16/16 flag certs, 259/259 mut, '
    'R4_pass=True, blinded r1 0-leak seal); LPI-430 NEW ALIVE (OPUS-50 NC-SOS/NPA Bell+DIQRNG). WIP `23/25`.\n'
)
i = text.index(slot4_anchor)
j = text.index('\n', i)
text = text[:j + 1] + slot4_new.lstrip('\n') + text[j + 1:]

old_slot5 = text[text.index('- **Dec 30 17Z:**'):]
old_slot5 = old_slot5[:old_slot5.index('\n') + 1]
new_slot5 = (
    '- **Dec 30 17:25Z:** OPUS-43 QEC SDP (row 164) + astra45 3D magnets LTI in flight; OPUS-46 COMPLETE '
    '(16/16 certs, R4_pass=True, blinded r1 sealed 0-leak, queued ASTRA-46-AUDIT); ASTRA-47 shipped as kernels#102 '
    '`0a2cc32b`; NEW row 165 OPUS-50 NC-SOS/NPA Bell+DIQRNG (LPI-430) QUEUED; HF spherical-codes cert publish '
    'pending. WIP `23/25`.\n'
)
assert old_slot5 in text
text = text.replace(old_slot5, new_slot5, 1)

cry.write_text(text, encoding='utf-8')
print('queue bytes:', q.stat().st_size)
print('crystal bytes:', cry.stat().st_size)
print('archive bytes:', arch.stat().st_size)

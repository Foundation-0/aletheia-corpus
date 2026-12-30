# SOP-7 / SOP-8 Closed-Wave Ledger & `Foundation-0/aletheia-corpus` Sync (`2026-12-30 ~10:25Z`)

## Role & Scope
CPU-only (`CUDA_VISIBLE_DEVICES=""`), ZERO Lean/GPU execution.
Sync our local disk ledgers in `$HOME/Projects/expedition/` and run the secret-scrubbed `Foundation-0/aletheia-corpus` sync for the just-closed Dec 30 shipping wave, then write a concise sync receipt (<= 60 lines) to:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/WAVE_SYNC_DEC30_1025Z_RECEIPT.md`

## Verified Closed-Wave Shipments to Record
1. **`Foundation-0/math0#502`** (`cf5c5997`, OPEN): Grothendieck $K_G(4..8)$ exact-rational world-record lower bounds (double-family audited, `11/11` `SHA256SUMS`, `3× R4`, `76/76` mutations, `apros 0/0`).
2. **`Foundation-0/math0#503`** (`de629e3a`, OPEN): `[[192, 12, 14]]` weight-6 non-Abelian 2BGA CSS quantum LDPC code over `SmallGroup(96, 17)` (13-module pure-`Init` Lean 4.37.1, `15.46 s` clean `lake build`, `13/13` `leanchecker --fresh` `rc=0`, max RSS `702.2 MiB`, `71/71` standard axioms only, `74/74` `SHA256SUMS`, `3× R4`, `apros 0/0`).
3. **`Foundation-0/quotient-lp-bounds#51`** (`2b01ed4c`, OPEN): GF(4) Hermitian rank-split bounds — 125 genuinely new `codetables.de` upper bounds (`118` unconditional + `7` table-dependent), `4/4` `leanchecker --fresh` `rc=0`, `150/150` `SHA256SUMS`, `3× R4`, `apros 0/0`.
4. **`Foundation-0/physics0#39`** (`ac741bd`, OPEN): 2D half-filled Hubbard Mott crossover curve ($U \in [0, 12]$, 14 independently audited exact certificates, `18/18` `SHA256SUMS`, `3× R4`, `apros 0/0`).
5. **`Foundation-0/continuum#106`** (`27788282`, OPEN) + peer ping-pong reply `#102#issuecomment-8216939044`: Kerr-Newman bounce-4 study (`228/228` mutations, `3× R4`, `apros 0/0`) + Monolithic Zoo Pre-Flight Audit Package (`zoo_preflight_continuum106/`, `apros 0/0`).
6. **`Moissanite-Labs/kernels#93`** (`bd513aba`, OPEN, clean scrubbed single commit): TwoSum-compensated `ComplexSpinor-1Step` Triton dilated scan (`15/15` WikiText-2 NLL wins over Flash SDPA, `764/768` vs `0/768` `mod-32` `8×` extrapolation, `98.1×` smaller cache at $T=1024$ decode, `370/370` mutations, `15/15` `SHA256SUMS`, `3× R4`, `0` `/home/` leaks, `apros 0/0`).
7. **In-Progress Frontier & Portals:**
   - `ASTRA-22` Complex & Real Grothendieck bounds ($K_G^{\mathbb{C}}(3..6)$ + radial ceilings within $3\times 10^{-7}$, $K_G^{\mathbb{R}}(9..10)$; `364/364` mutations, `3× R4`) currently under blinded cross-audit (`OPUS-24`).
   - `OPUS-23B` ($K_G(3)$ / 2-qubit Werner visibility $v_c > 0.69198527604950$ certification) running.
   - `ASTRA-24-GPU` ($T = 1024..8192$ long-context crossover scaling on RTX 3080) running.
   - Fresh upstream portals excavated (`PORTAL_EXCAVATION_DEC30_1015Z.md`): `1337isnot1337/solved-conjectures#3917` (symmetric projections rigidity + $j=2$ cubic perturbation $1 + \epsilon x_0 x_1 x_2$), `#3919` (sharp Kim–Lew tolerance-1 Leray bound), `constantterm/gln#176` (exact graph-height identities, noting `native_decide` on 2 checks), and `enuminous/Monolithic-Zoo-Lean4`.

## Required Steps
1. **Update `$HOME/Projects/expedition/cartography/frontier_portals.md`**: append concise Dec 30 10:25Z portal notes (`solved-conjectures#3917/#3919`, `gln#176`, `enuminous/Monolithic-Zoo-Lean4`).
2. **Enforce WIP cap (`<= 25` open rows) in `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`**: mark completed shipped items as `SHIPPED/CLOSED` (moving/archiving stale completed rows cleanly so active open rows stay `<= 25`!) and list the 3 active frontier rows (`OPUS-23B`, `OPUS-24`, `ASTRA-24-GPU`).
3. **Append verifiable entries to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`** for the 6 live PRs + `ASTRA-22` + `zoo_preflight_continuum106` with exact commit SHAs / `SHA256SUMS` / `3× R4` hashes.
4. **Update `$HOME/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`** (append/update status lines cleanly without deleting existing LPI history!).
5. **Run the secret-scrubbed `Foundation-0/aletheia-corpus` sync** using the existing corpus compiler script in `$HOME/Projects/expedition/` (check `scripts/` or `publish/aletheia-corpus/` for the exact compiler/verify/push workflow — run `3× -I --verify-only`, `sha256sum -c SHA256SUMS`, verify `SECRET_SCRUB_RECEIPT.json` has `0` secrets and `0` conflicts before pushing!).
6. Write the final sync receipt (including corpus commit SHA, `SECRET_SCRUB_RECEIPT.json` secret count = 0, `EXPERIMENTATION_QUEUE.md` open row count `<= 25`, and `aletheia audit-check` status) to `WAVE_SYNC_DEC30_1025Z_RECEIPT.md`.

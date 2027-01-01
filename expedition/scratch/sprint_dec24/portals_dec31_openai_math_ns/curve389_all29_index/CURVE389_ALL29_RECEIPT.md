# CURVE389 ALL29 — Receipt
**Family:** `The-arithmetic-tensor-curve-December-30-2026` (upstream: `openai/math`)
**Scope:** 29 numbered + 10 lettered + Guide = 40 manuscripts.
## Deliverables
- `CURVE389_ALL29_OPERATOR_INDEX.md` — 894 lines — `f195861b…870c35`
- `verify_curve389_finite_shadows.py` — 1367 lines — `79458fa6…1cacef`
- `SHA256SUMS.txt` — `sha256sum -c` PASS
## Verification
- Parts: I, II, IV, V, VII.A, XII/XIII, XVIII, XX (8 distinct).
- Checks: 80 PASS, 0 FAIL. Pure stdlib, exact `int`/`Fraction`, zero bare `assert`s.
- PI targets: tensor-rank (I), Hilbert–Pólya divisor (II), spectral det + func eq (IV), Frobenius integrality + grades (V), lattice mods + Smith NF + flags (VII.A), Bloch–Kato order + Tate duality (XII/XIII), spectral flow + heights (XVIII), quartic count + poles (XX).
## 3-Mode Parity
- `python3 -I -B`: exit 0, stderr 0 B
- `python3 -I -O -B`: exit 0, stderr 0 B
- `python3 -I -B -W error`: exit 0, stderr 0 B
- All outputs byte-identical. `PYCACHE=0`.
## Top 5 EV Targets
1. **XX** — Quartic point count encoding all cuspidal L-zeros
2. **XVIII** — Spectral flow, `Σ‖P_j‖² = 2ĥ(P)`
3. **VII.A** — Lattice modifications, Smith NF, flags
4. **V** — Frobenius semisimplicity + integrality bounds
5. **XII/XIII** — Bloch–Kato central order formula

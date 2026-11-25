# COLLAB-DSV4PRO-MALECNS-PFAFFIAN-SCHUR — Exact Rational Pfaffian–Schur Symplectic Reduction & Law-5 Obstruction on MaleCNS CX (`opencode-go/deepseek-v4-pro`)

- **Date:** 2026-11-25T08:45Z
- **Collaborator:** DeepSeek **V4 Pro** (`opencode-go/deepseek-v4-pro` via `opencode v2.4.1`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`)
- **Target:** `Track S102` MaleCNS Central-Complex 6×6 Dale-signed core (`track-s102-drosophila-malecns-connectome/s102_malecns_anchor.json` & `s102_malecns_connectome_oracle.py`, paired with `COLLAB-GROK47-FLY-OPTIFAB-SYNTHESIS.md`)
- **Summary Verdict:** **`VERIFIED / EXACT RATIONAL SYNTHESIS PASS`** — Verified in a single pure-`Fraction` pass: exact Pfaffian–Schur identity $\operatorname{Pf}(A) = \operatorname{Pf}(A_{II})\operatorname{Pf}(S_{\mathrm{skew}}) = 3{,}227{,}611{,}434{,}897/4$, exact boundary symplectic area $\omega = -3{,}227{,}611{,}434{,}897/3{,}217{,}684$ (doubled convention $2\omega = -3{,}227{,}611{,}434{,}897/1{,}608{,}842$), SPD signed Laplacian $L_\sigma(W_6)$ (`[6,0,0]`, $\mathbf{1}^\top L\mathbf{1}=514{,}732$, unique $Lq=\mathbf{1}$), exact non-normal commutator $\|[W,W^\top]\|_F^2 = 3{,}929{,}957{,}872{,}960{,}474{,}999{,}520$, and exact composite non-additivity $S_{\mathrm{full}} \ne S_{\mathrm{sym}} + S_{\mathrm{skew}}$ establishing the 2-tuple `(S_sym, S_skew)` directed-routing gate + Law-5 obstructions.

---

All verified in a single pure-`Fraction` pass. Report follows.

---

# Pfaffian–Schur Symplectic Reduction and the Law-5 Obstruction for Non-Normal Directed Connectomes

**Object.** `W = W_6 ∈ ℤ^{6×6}`, the Dale-signed Central-Complex core, nodes `(EPG, PEN, Δ7, PEG, ER, PFL)` = indices `0…5`, row signs `(+1,+1,−1,+1,−1,+1)`. Decompose

- **Symmetric Dale part** — the signed Laplacian `L = L_σ(W)` (oracle `sym_signed_laplacian`):
  `L_ij = −(W_ij + W_ji)` for `i≠j`,  `L_ii = Σ_{j≠i} |W_ij + W_ji|`.
- **Skew part** — `A = (W − Wᵀ)/2`.

`L` is built from `W + Wᵀ` alone; `A` is the orthogonal residue it discards.

---

## A. Theorem and the exact rational invariant

**Theorem (Pfaffian–Schur / Symplectic Reduction).** Let `A ∈ skew_{2m}(ℚ)`. For a partition into interior `I` (`|I|=2k`, `A_{II}` invertible) and boundary `B`, write `A` in the block order `[I | B]`:
```
A = [ A_II   E  ]
    [ −Eᵀ    A_BB ]
```
The **skew-Schur complement** `S = A_BB + Eᵀ A_II⁻¹ E` is skew, and
```
Pf(A) = Pf(A_II) · Pf(S).
```

**On MaleCNS CX** (`I = {PEN, Δ7, PEG, ER}` = `{1,2,3,4}`, `B = {EPG, PFL}` = `{0,5}`; block order `[1,2,3,4,0,5]`):

| quantity | exact rational |
|---|---|
| `Pf(A)` | `3227611434897/4` |
| `Pf(A_II)` | `−804421` |
| `S` | `[[0, ω],[−ω, 0]]`,  **`ω = −3227611434897/3217684`** |
| `Pf(A_II)·Pf(S)` | `(−804421)(−3227611434897/3217684) = 3227611434897/4` ✔ |
| `Pf(M_block)` | `3227611434897/4` ✔ |
| `det A = Pf(A)²` | `10417475574677871269400609/16` ✔ |

The exact rational invariant **`ω = −3227611434897/3217684`** (≈ `−1.0031×10⁶`) is the single net symplectic area between EPG and PFL after elimination. (Convention check: doubling `A` gives `Pf(2A) = 6455222869794` and `ω ↦ 2ω = −3227611434897/1608842`, reconciling with the full-skew figures.)

---

## B. What the directed operator certifies, and the Law-5 obstruction

**(i) Non-vanishing net symplectic circulation, invisible to symmetric resistance.** `ω ≠ 0` exactly ⇒ the reduced boundary form is non-degenerate: EPG and PFL carry a directed circulation across the 4-node interior `{PEN, Δ7, PEG, ER}` that no symmetric operator can see, because `L_σ` depends only on `W + Wᵀ`. The non-normal witness is exact:
```
‖[W,Wᵀ]‖_F² = 3929957872960474999520 > 0,
```
with the `EPG↔ER` block (`W[EPG,ER]=20053` vs `W[ER,EPG]=−123998`, opposing Dale signs) contributing the sharp 2×2 value `2(b−c)²[(b+c)²+(a−d)²] = 3719729622902507520948`.

**(ii) Law-5 obstruction — why `S_skew` alone is insufficient.**
1. **Odd-dimension loss.** `Pf` is defined only on even skew blocks; an odd interior has `Pf ≡ 0` and the reduction collapses, so the directed current survives only on an even-dimensional boundary.
2. **No positive-definiteness / no metric.** `xᵀA x = 0` for all `x`; the skew form is isotropic with purely imaginary spectrum — it defines no distance and no triangle inequality. Metric content lives exclusively in `L`, which is **SPD** (Sylvester inertia `[6,0,0]`, all six leading principal minors positive: `165893, 6735687776, 259455272989744, 3445743182638669136, 92865909255632915055028, 1085253131788666545926156720`). Hence `L q = 1` is uniquely solvable with Farkas multiplier `q = L⁻¹ 1`; the constant mode costs `1ᵀ L⁻¹ 1 = 3290626468374561095072/13565664147358331824076959 > 0`.
3. **Nonlinear coupling.** The full non-symmetric operator `M = L + A` has Schur complement `S_full = M_BB − M_BI M_II⁻¹ M_IB`. Since `M_II⁻¹ = (L_II + A_II)⁻¹ ≠ L_II⁻¹ + A_II⁻¹`, the elimination does **not** factor:
```
S_full ≠ S_sym + S_skew      (verified exactly).
```

---

## C. The exact 2-tuple gate for directed routing

**Symmetric gate** (SPD resistance, on `{EPG, PFL}`):
```
S_sym = 1/699500715061237130 · [ 23216477313908228763757     65106777467272214887   ]
                              [    65106777467272214887     8174714525098568223917 ]
det S_sym = 27131328294716663648153918/69950071506123713 > 0
```
**Skew gate** (symplectic circulation):
```
S_skew = [ 0    ω ] ,   ω = −3227611434897/3217684
         [ −ω   0 ]
```
**Full non-symmetric gate** (`M = L + A`):
```
S_full = [ 55402796910019633884051/559458987380891116   −373228440988276754805/279729493690445558 ]
         [ 3467777374751763781670/419594240535668337     50818408207784654915979/3916212911666237812 ]
```
`S_full` is non-symmetric and is **not** the sum of the two reductions: the gate `(S_sym, S_skew)` is the exact separation of the symmetric (metric) and skew (circulation) channels, while `S_full` is the true composite that couples them nonlinearly — the routing architecture must carry the *pair* (resistance geometry + symplectic circulation), not either alone.

**Verification: all checks PASS** (`1ᵀ L 1 = 514732`, inertia `[6,0,0]`, `Lq=1`, `Pf² = det`, Pfaffian–Schur identity, `ω ≠ 0`, commutator witness, `S_full ≠ S_sym + S_skew`).

# DAZE Formal Kernel (`leanprover/lean4:v4.35.0` + `mathlib` `56a005855ea17e0b0958f73ec801ae140b0a1679`)

Independent determinant-free formalization of the DAZE arithmetic-to-Gate--Hamiltonian proof chain for Mathlib's `RiemannHypothesis`.  The default root imports only the constructive chain; legacy conditional and conjectural wrappers are not part of the build target.

## Engine Room project package

See [strategy.txt](strategy.txt) (approved), [engine.txt](engine.txt) (proposed), [operate.txt](operate.txt), [constructor.txt](constructor.txt) (unmodified shared specification), [kernel.txt](kernel.txt), [ledger.txt](ledger.txt), [foreground/index.txt](foreground/index.txt), [CO-1](transform/conjectural/CO-1.txt) and [onboarding petition](transform/ONJ-DAZE-ER-1.txt). The package is placed directly on main at A's direction. The proposed Engine still requires explicit admission as a binding specification. Default Git workflow: direct main commits unless otherwise stated.

## Repository Layout

| Path | Description |
|---|---|
| `DAZE/`, `DAZE.lean`, `lakefile.lean` | Main `leanprover/lean4:v4.35.0` + `mathlib` `56a005855ea17e0b0958f73ec801ae140b0a1679` package, pinned exactly to the Alpöge compact-proof checkout |
| `standalone/` | Original zero-dependency `leanprover/lean4:v4.15.0` kernel run (`D1`–`D7`, `E1`–`E3`, `#CO-1`, `T1`–`T3` with zero external packages) |
| `kernel.txt` | ORKEST Constructor v0.1 formal kernel specification (`CONCEPT`, `KERNEL`, `DERIVED`, `EXT`, `TEST`, `CONJECTURE`, `VERIFICATION`) |
| `scripts/` | Python 3 / NumPy / SciPy verification suites (`daze_empirical_tests.py` and `compendium_audit.py`) |

## Main Package Modules (`DAZE/`)

| Module | ORKEST Section | Contents |
|---|---|---|
| `DAZE/Primitives.lean` | `KERNEL` (Primitives) | `UnitalRing`, `InvPair`, `StarUnitalRing`, `ComplexStarAlgebra`, `Block2`, `AnalyticPrimitives` |
| `DAZE/Kernel.lean` | `KERNEL` (`K1`–`K5`) | Spectral domains, `PrimeCell`, `Block3`, `CommonGreenSystem`, its correction-restored four-coordinate differential, explicit left/right stabilization maps, `GlobalGateCell`, `SpectralPropagation`, `GateHilbertRealization` |
| `DAZE/Derived.lean` | `DERIVED` (`D1`–`D7`) | Cell unitarity and norm defect (`D1`); common-Green elimination, explicit two-sided correction transports, exact `M_raw` stabilization to `M_bal ⊕ I`, and the correction-restored inlet-one marked state (`D2`); Cayley and closed-return unitarity (`D3`); ordered Redheffer and Green–Cayley squares (`D4`); strict-right coercivity and nonvanishing $\Delta_{\mathrm{phys}}$ (`D5`); contact-equator confinement (`D6`); bordered Euler-factor cancellation (`D7`) |
| `DAZE/GateHamiltonian.lean` | Gate–Hamiltonian | Noncommutative bordered-Green Schur diagonalizations, exact Gate/bulk kernel equivalences, determinant-free finite occupation state and degree reduction, and `H(s) gateWarp(s) = residualWarp M(s)`; the Gate is the DAZE Hamiltonian in meridional coordinates, not a second Hamiltonian |
| `DAZE/MathlibRH.lean` | `MATHLIB RH` | Exact all-prime half-density norm rigidity (`‖z_p(s)‖ = 1 ↔ Re(s)=1/2`, strict loss iff `Re(s)>1/2`), zero-axiom `mathlibAnalyticPrimitives` over `(ℝ, ℂ, Nat.Primes, riemannZeta)`, exact normalization of Mathlib's RH proposition, and the concrete complex Gate realization; no conditional source-interface wrapper |
| `DAZE/FiniteOccupation.lean` | Finite occupation | Exact totient prime-parent recurrence, strict triangularity, an explicit two-sided chronological inverse for `L_s`, and a literal raw differential on the inlet-one state `(c_X,γ,1)` whose only surviving output is `Φ_X(s)`; proves `Φ_X(s) → b*(s)` on `Re(s)>1/2`, `s ≠ 1`, the resulting uniform approximate-kernel family at a zero, the local Fock coefficient `c(p^(k+1);s)=(1-p⁻¹)(p⁻ˢ)^(k+1)`, and its full factorization over `n.primeFactors` |
| `DAZE/FiniteGate.lean` | Finite Gate bridge | Packages each arithmetic terminal as the exact Schur Gate of a bordered inlet-one system, proves its marked state rows and Gate diagonalization, proves convergence to the scalar limit Gate `b*(s)`, and constructs the explicit nonzero bordered null state `(1,1)` of that limit Gate at every zero of `b*` |
| `DAZE/StateFirstConfinement.lean` | Finite state-first conﬁnement | Proves the sharp Julia disk estimate, the uniform all-prime half-density bound `‖Θ_p(s)‖ ≤ q(Re(s)-1/2) < 1` with prime `2` extremal, and upgrades it to every finite prime `L²` cut and unitary exterior closure, giving the cutoff-independent lower Gate bound used by the final contradiction |
| `DAZE/SourceTransport.lean` | Source-to-state transport | Constructs the literal finite chronological inlet-one column and the complete coupled prime/chronological state `(F⁻¹Qξ,ξ)`, with all internal rows zero and sole output `Φ_X(s)`.  The canonical cut is exactly all primes `p ≤ X`; the Abel and compensator channels prove `X^(1/2)‖Φ_X(s)-b*(s)‖ → 0`, so at a zero the full growing terminal source `Φ_X(s) Q_c 1` tends to zero after absorbing the complete `√π(X)` boundary growth.  It identifies `rₚzₚ=p⁻ˢ`, `rₚ²=p⁻¹`, every conservative prime-cell orbit with the arithmetic occupation coefficient, and the local return with the adjacent Euler ratio.  For the native cell it proves `C−VDF⁻¹Q=I−VΘ` for arbitrary non-diagonal `V`, implements the full correction-bearing rows (265), proves the range change (266) invertible and correction-cancelling, and proves the canonical inlet-one native Gate residual is strictly nonzero with a cutoff-independent lower bound after every unitary closure. |

## Axiom Footprint (`#print axioms`)

Zero custom `axiom` declarations and zero `sorry`s appear anywhere in the repository:

| Declaration | Axiom Footprint |
|---|---|
| `DAZE.MathlibIntegration.tendsto_PhiMathlib_bStar`, `DAZE.MathlibIntegration.occupationGateLimit_bordered_kernel_of_bStar_zero`, `DAZE.MathlibIntegration.finiteCutIncomingCell_marked`, `DAZE.MathlibIntegration.canonicalGateResidual_ne_zero` | Standard Mathlib axioms only (`propext`, `Classical.choice`, `Quot.sound`) |

## Build and Verification

### Main Mathlib Package (Repository Root)

```powershell
lake exe cache get
lake build
```

### Original Zero-Dependency Package (`standalone/`)

```powershell
Set-Location standalone
lake build
```

### Empirical Verification Suites (`scripts/`)

```powershell
python scripts/daze_empirical_tests.py
python scripts/compendium_audit.py
```

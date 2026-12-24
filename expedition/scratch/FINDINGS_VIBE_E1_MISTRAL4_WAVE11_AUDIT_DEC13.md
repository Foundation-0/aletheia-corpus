# VIBE-E1 Multi-Lineage Review — B61–B64 (mistral-large-4-0, read-only audit)

All four findings are internally consistent: Lean certificates with `axioms []`, byte-identical Python/C replays, and mutant rejection with zero false accepts. The pattern across all four is the same and is the main thing to flag: the Lean layer proves **cleared-denominator rational arithmetic**, while the physics/analysis lives in the executable replay. That gap is handled honestly in each file but is the sharpest common assumption.

## 1. Hidden assumptions & gaps

- **B61 (cavity QED TRK):** Single-mode dipole gauge throughout; the $A^2$ diamagnetic term is treated via the DSE (no-superradiance) substitution, so the "full vs omitted determinant" comparison is a statement about one truncated Fock model, not multi-mode cavity QED. The Fock-truncation squeezing trap (error crossing $\varepsilon=2^{-52}$ at $|\lambda|=2^{-26}$) is demonstrated only at $m=c=1$ — no scaling law in $(m,c,\lambda,N)$ is proven.
- **B62 (null-cone / Sen / ADE):** The ray-tail bound $\le 1/(7N)$ is explicitly discrete; there is **no continuum UV-finiteness claim**, so the $106/45$ area coefficient is certified at finite $N$ only. The Beltrami/Molien non-uniqueness is established for the listed ADE families (130 series), not a classification theorem.
- **B63 (Maxwell $n=4$):** The exact count $=11$ rests on a 26,241-node octree with radius-$10^{-6}$ uniqueness balls — a real-analytic exclusion argument replayed in binary64, not inside Lean ("Lean covers arithmetic and conditional coverage; executable certificates and real analysis are separate"). The fold brackets of width $4\times10^{-18}$ sit below binary64 resolution in places, so the $9\to11\to9\to7\to5$ cascade is a numerical certificate, not a proof of four transverse folds.
- **B64 (abc towers):** `STRONGER 1 (poles only)` is the key subtlety — the Artin-holomorphy strengthening is certified only at poles, and "entireness alone does not exclude off-line zeros" is stated but not resolved. Crossovers (Easton from $q=22{,}901{,}200{,}281$, Voutier from $830{,}629{,}362$) are computed for specific families, not a universal effective bound.

## 2. Next-level invariants behind the certificates

- **B61:** Multi-mode Bogoliubov/Hopfield symplectic normal form — the symplectic spectrum of the quadratic Hamiltonian, of which the single-mode determinant is one entry; would turn the TRK defect into a per-mode invariant.
- **B62:** The 600-cell even zonal moments already computed ($1,1/4,1/8,5/64,7/128,21/512$, degree-12 miss $133/4096$ vs $132/4096$) point to $2I$ as an **11-design spherical code** — the natural bridge to 4D quaternionic quantization (SiliQuant-style group quantization).
- **B63:** The $9\to11\to9\to7\to5$ fold cascade is a Thom–Boardman stratification candidate; classifying it would upgrade "four folds" from numeric brackets to a catastrophe-type statement, and $n=4\to n=5$ needs a global upper bound, not just enumeration.
- **B64:** An exact Baker–Wüstholz / Stewart–Yu effective abc improvement — the current towers beat Baker only past enormous explicit $q$, so a sharpened linear-forms bound is the immediate structural gain.

## 3. Top 3 falsifiable next experiments

1. **B61 multi-mode check:** build the two-mode Hopfield matrix at $m=c=1$, $\lambda=2^{-26}$, $N=3$; kill gate — symplectic eigenvalues of the full quadratic form must reproduce the single-mode determinant $1-\lambda^2$ only in the decoupled limit; target `Foundation-0/quantum`.
2. **B63 $n=5$ upper bound:** run the same octree/shield machinery for five charges with a radius-1/8 shield; kill gate — any claimed global count must come with signed exclusions + uniqueness boxes at depth $\ge 21$ matching the binary64 replay; target `Foundation-0/point-charges`.
3. **B64 off-line zeros:** for the seven-node order behind `STRONGER 1 (poles only)`, compute $L$-function values off the critical line at the 37 `UNMATCHED_OPEN` slots' heights; kill gate — any nonzero off-line value falsifies the poles-only strengthening; target `Foundation-0/math0`.

No echo-chamber artifacts detected; the multi-basis structure (Lean + C + Python + mutants) is genuinely three-legged in all four PRs.

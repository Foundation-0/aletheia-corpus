# Exact cavity sum rules and gauge truncation

[Open PR](https://github.com/Foundation-0/quantum/pull/3) · `feat/cavity-qed-pauli-fierz-trk-certs`
HEAD `63455d5556467c7d49e34d06ea8704e227487379` · 9 added files, zero deletions, no configured workflows.

- Lean 4.36.0 checked 25 theorems (16 public, 9 private), each with axioms `[]`. Only `Init.Data.Int.Basic` imported.
- `leanchecker --fresh CavityQedTrkCert` exited 0, GNU time peak 128,228 KiB. Full check peak 149,232 KiB.
- C11 GCC 16.2 at -O3 verified 33,546,843 complete certificates/s over 20,000,000 checks, excluding I/O. ASan and UBSan clean at -O1.
- 2,432 C rows matched Python byte for byte in all three isolated modes and both builds. 108/108 mutants rejected, zero false accepts.
- Verification JSON SHA-256 `4e0345b3597ba09df37127e324f9614b7dfc73e15e41d91cbe6b3a4681f29cda`.
- All 192 full oscillator cases positive. Without DSE, 120 stable, 8 flat, 64 unstable.
- For fixed dipole, full determinant m²c² and omitted determinant (m²−mλ²)c². With ℓ=λ√(c/m), instability starts above ℓ²=c.
- At m=c=1 the omitted determinant is 1−λ². Its relative error equals ε=2⁻⁵² at |λ|=2⁻²⁶ and exceeds ε above it.
- The error in 4 Var(p)² stays below ε at 2⁻¹³ and exceeds ε at 2⁻¹². Qubit energy shifts by λ²/2 with gaps unchanged.
- At λ=2²⁷ and m=c=1, binary64 loses the unit in 2⁵⁴+1, returning determinant 0 instead of 1. At c=4 it gives 0 and 16 across gauges, both exactly 16.
- The q defect is −Nc on the top shell and zero inside. N=3, c=1 gives −3. Projected harmonic gauge trace difference −6 at M=2, N=3, m=c=1, λ=2.
- Qubit m=3/2, c=1, λ=3, N=3 gives E₀=3 with DSE and −3/2 without. Compressed Var(p)=24/43 in both. Projected p² gives 75/86.
- The photon TRK defect comes from projection. DSE commutes with both quadratures. Lean proves the cleared algebra, Python checks the operators.

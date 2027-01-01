# Strike 2 receipt: paper, Lean and the Lions wall (31 December 2026)
**Verdict: PASS for our algebra and checks. We do not prove blow-up, and we did not run the upstream certificate.**

SHA-256 (this receipt's own hash is in `SHA256SUMS.txt`, since a file cannot contain it)
- `DSSFractionalCriticalityEngine.lean` f2d28798a1a75caf8cd8419cf9605c81c33bd649540a090fbaffebe1120ef295
- `PAPER_LEAN_WHY_PEEL.md` d4cc48146dc734953102732a86fb014d9b47c838f48870b885a63021a7f45848
- `verify_dss_criticality.py` bcc9fd38af2043087081c42f39f0e0107a0610ec9364ca2b47f79ea2fa6d4063
- `verify_dss_criticality_independent.py` 64496ec8f87602e2e15155fd230b8c558b10255c2c9324a6f295d46b48757941

Lean 4.37.1, 860 lines, `import Init` only
- Recorded run: `lean -o` RC=0 in 2.61 s; `leanchecker --fresh` RC=0 in 37.19 s. Both repeated today on a copy, RC=0.
- `#print axioms`: 75 theorems, 7 with no axioms, 68 with `propext`, `Classical.choice`, `Quot.sound`. No sorry, custom axiom or `native_decide`.
- Lean mutants: 10 of 10 rejected (rc=1); missing-module control rc=1. From `work/lean_mutants.txt`, not repeated today.

R4 parity: modes `-I -B`, `-I -O -B`, `-I -B -W error`
- Verifier A: RC=0 in all three, 27,857 checks, stdout f73aa0510cba2292da2d8c607614bf1bf6d2a753891705aee38174d5035bd2bb
- Verifier B: RC=0 in all three, 30,688 checks, stdout 00c380851fcafff7481af6893ed3ce3b8a4b40cab1d2e3e25298225c0b4434f3
- Stdout is byte-identical across modes, stderr is empty, and there are 0 bare asserts. The FACTS blocks of A and B agree. Verifier mutants: 18 of 18 killed, repeated today.

Corrections to the brief, from the sources
- The paper proves the case α = 1. It mentions 501/500 in one sentence, without proof.
- The fractional Lean files assume a steady rotating profile, not a DSS one, and ship no data. 48 is the number of parameters, not of spectral modes.

Top three findings
1. The wall is in the energy, not the stability. The H¹ contraction improves from 1/4 to 42/167 to 2/5, while the energy toll 4α/(5-4α) diverges at 5/4.
2. Upstream, `radial_le` uses 5/4 as the true threshold. `integrable_nearFarKernel` appears to meet it only through an exponent choice. The lower end α > 1 comes from the integral formula.
3. 501/500 covers 1/125 of the gap. Only the cell layer fixes that exponent, so each new α needs a profile with data. Its existence is open.

Scope: the contraction values and the 5/4 energy threshold are Lean theorems. The toll is a leading-order written estimate, and findings 2 and 3 are source readings.

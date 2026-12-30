# OPUS STRIKE05 — CoreCertKernelV2 Tier-1 (pure-`Init` Lean 4.37.1)

**Overall status: PARTIAL.** K-9, K-11a and the gap-row verifier are finished and compile with 0 errors under `warningAsError`. K-10 (Landau) is drafted, but it does not build yet: four heavy cap decides go over the kernel memory limit. K-12 is only the root import surface; the bundled `tier1` theorem is not written.

Toolchain: `leanprover/lean4:v4.37.1`, commit `6be762c4573d467cf3159beda61a8e74cc269a36`. The only import is `Init`. A token scan of every package file finds 0 `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by` and `partial`. Kernel arithmetic uses `decide +kernel` only.

## Package (`lakefile.toml`, lib `CoreCertKernelV2`)
| File | Theorems | Content |
|---|---|---|
| `CoreCertKernelV2.lean` | 0 | Root module; imports the three modules below |
| `CoreCertKernelV2/K9.lean` | 42 | K-9: QuotientBlindness `dichotomy`, `distanceIffCoeff`, `hookLaw` (run/tick closed form), `pairData`/`kPiBlind` ([[4,2,2]] schedules A/B), `ghostSetSum`, `distanceByContractions`, `lr_commute`, `factorisation`, `lockArithmetic` (B=1 and the kA/nA/kB/nB case split) |
| `CoreCertKernelV2/K11a.lean` | 50 | K-11a: `noNormOne` (no additive σ with x·σx=1 on ≥5 distinct elements), `fiveFails` (F_5), F₄ Hermitian coset parity: `hermitianBound` 2^{m+1}N_r ≤ (2^m+1)M, `lineBound` 4N_r ≤ 3M, `planeBound` 8N_r ≤ 5M, `splits` (1,3),(10,6),(28,36) |
| `CoreCertKernelV2/GapRows.lean` | 253 | Gap-row verifier: 110-step straight-line program, 107 `decide +kernel` shards (`norm2 (op Lᵢ Lⱼ) = Lₖ`), plus soundness lemmas `ev2_*`. Main theorem **`famG_pos : 2 ≤ q → 1 ≤ y → 0 < famG q y`** in every ordered comm ring; `famG q y = ev2 (q-2) (y-1) L.gap` has 532 positive coefficients (28×19) |
| `scratch/K10.lean` (staged, **not built**) | 27 | K-10 Landau, see below |

The package (root + 3 modules) contains **345 theorems**. Standalone compile results under `lean -M 1500`:
- K9: 0 errors, about 1 s, 408 MB.
- K11a: 0 errors, about 2 s, 473 MB.
- GapRows: 0 errors, 9 s, 914 MB.

Logs are in `build_logs/`.

## K-10 Landau (staged, honest status)
Target theorem `landau_tier1`: 10^11·(a₁+Σa_k) ≥ 3448812211044·a₀·(x−1)², i.e. S ≥ 34.48812211044·Δ on 1 ≤ x ≤ √2, given the pairing hypotheses ∫P dμ ≥ 0 for the eight META-01 measures (the analytic input).

The algebraic pieces compile (`scheb_eq` Chebyshev bridge, `chebW_spec`, `caps_le_one`, `line_bound`, homogeneous concave-segment identity `seg_quad`/`seg_good`, `cover`), and so do the caps for the d=40/160 lines.

**Blocker:** `line5_ok`…`line8_ok` (d=540, 79 atoms, ~27k-bit integers, O(d²) hF terms) hit `(kernel) excessive memory consumption` at the 1.5 GB budget (`build_logs/round4.out`). One leftover script error (`a1` used after `subst`, line 463) also remains.

Python check (`tools/landau_data.py`): weights are all ≥ 0, |X| ≤ 2^50, and h_k is monotone, so the Pell bound |S_k| ≤ 2^{50k} plus h_k·Σw ≤ C·h₀ discharges caps for k ≥ K0 = 323/324. Proposed fix: kernel-check only k < K0, and shard the hF tables.

## Python helpers and 3× R4 parity (`R4.txt`)
`tools/landau_data.py` (exact `Fraction`; floats only in diagnostic printing) and `tools/gap_slp.py` (reproduces the META-01 gap coefficients exactly, 73,137 ops) contain 0 bare `assert`s.

Combined stdout sha256 = `27f585b27d231f5da53f9899719792274d39a392494da57250123390b69743a0`, identical in all three modes (`-I -B`, `-I -O -B`, `-I -B -W error`). A ResourceWarning (unclosed file) was fixed to get there.

## Build / leanchecker receipts
**NOT EXECUTED in this run.** The serialized job (`build_logs/final.sh`, run via `scratch/lk.sh`: `flock` on `~/.cache/aletheia-pools/lean.lock` plus `host_resource_guard --pool lean`) was queued. The guard never admitted it, because the lean pool was held by a concurrent worker. It was cancelled when this worker's 45-minute budget ran out, so that no background processes would be left behind.

As a result:
- There is no `lake build` RC.
- There is no `leanchecker --fresh` RC.
- There are no `#print axioms` receipts.

The packaging/verification step should run `bash build_logs/final.sh "$PWD"` under the lock. Evidence so far is limited to the per-module `lean` compiles, which exited with RC 0 and 0 errors.

## SHA-256
```
0d3e269207ccfee72785c6b80f000595c42684ca5ecacb85d43b969b043af79d  CoreCertKernelV2.lean
298e98b80a407dd55ef942f1d2e86e69dd15d8b849b8d01c0743b7c8dc3db646  CoreCertKernelV2/GapRows.lean
e204cf7eb52d41212c402628ecc97356cc89844981afdf8398e907ab0e27e87b  CoreCertKernelV2/K11a.lean
ea07213b97402732f62a431d5ab5a37e6083a8dfd4b2761bd6206f87a1955fc6  CoreCertKernelV2/K9.lean
e3b43dca0acbd700ede57d7b0109279c54613e4e505826fd907d26b5788514a7  scratch/K10.lean
```

## Scope / limitations
- The Landau pairing inequalities are hypotheses, not proved.
- K-10 is not in the built package.
- K-12 has no bundled `tier1` theorem.
- META-08 V1 is not included.
- No claims about the non-Abelian / 672 barrier.
- No git operations were performed.

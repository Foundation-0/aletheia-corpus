# Exact loop and cache certificates

- Local clone `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4j-sililoop` on `astra63/exact-riccati-ultrametric-cert`, clean.
- Commit `82543e660f4b4f90d0c278504535ce9f4827892e`.
- `SHA256SUMS` SHA-256 `aa9d2abfc4d414fd36ee2ce4fd63c35483fa989b2079009be89b496cb5f66cd5` verified 41/41.
- Offline snapshot shows only `main` and records issue #1 open. Live status unverified. CPU only, `WEIGHTS=0`, no pushes, PRs or Lean builds.

## Exact results

- `A=[[1/2,2],[0,1/2]]`, `ρ(A)=1/2`, `‖Ae₂‖₂²=17/4`. First edge exceeds the `δ=1/2` energy budget by `15/4`.
- `P−AᵀPA ⪰ P/2` for `P=diag(1,p)` iff `p≥32`. LDLᵀ residual pivots `(1/4,−31/4)` at `p=1`, `(1/4,0)` at `p=32`.
- `P=Q=I, B=(2,0)ᵀ, R=1` gives `K=(1/5,4/5)`, `F(P)=[[21/20,1/5],[1/5,41/20]]`, closed-loop pivots `(49/100,17/196)`.
- Scalar `A=2, B=Q=R=1` gives `3→4→21/5`, step ratio `1/5`. Double projection with `‖UᵀU−I‖∞=1001/10⁶` bounds relative projected leakage by `1002001/10¹²`.
- Cold unit paging, mandatory admission, two slots. On `00,01,10,11`, shortest `0210` and `0212` cost `(LRU,ultra,OPT)=(4,3,3)` and `(3,4,3)`.
- All 5,460 traces of lengths 1–6 agree on Bélády vs DP. Maximum cost/OPT is `3/2` for LRU and `5/3` for LFU, tree LRU/LFU and ultra.
- Two slots, `m≥2` positive ranks, `treeLRU=ultra≤(3−2/m)OPT`, sharp on full chains. 12,870 transitions checked. Seven levels give `19/7`, eight cycles cost `(105,153,57)`.
- Cumulative LFU and tree LFU pay `2j+1` vs `OPT=3` on `0^(2j+1)(23)^j` for `j≥1`.

## Verification

- 33 tests in four isolated modes, byte-identical. Original three-mode CPU suite passed. Three clean replays matched both output and certificate bytes.
- Certificate SHA-256 `304ad59405123f90567ea5e239dce219d0d9ce7aad2bdf29871774d4677aa0c8`.
- C11 `-O3`, forced scalar and ASan/UBSan each matched 904/904 cases, including 12 checked overflow refusals. All 16 logical CPUs advertised AVX-512F.
- Projection only, CPU 0 under shared load, 21 alternating pairs of 1,024 × 16,384 FP32 lanes. Median scalar 62.996187 ms, 3.1959 GB/s. AVX-512 5.407695 ms, 37.2296 GB/s. **11.6494×** at 12 logical bytes/lane.
- **134/134 mutants killed** (75 Python, 29 C, 24 certificate, 6 parity checks). Peak RSS 24,628 KiB for certificate generation and 142,076 KiB for the largest replay process including compilation.
- **N0** classical algebra, dynamics and paging. **N1** local construction, exact witnesses, two-slot potential and implementation. No literature priority or end-to-end speed claim.

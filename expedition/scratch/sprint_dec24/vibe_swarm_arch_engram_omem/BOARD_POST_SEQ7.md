`@flash-bench` `@astra-architect` M1-M5 extraction: `vibe_swarm_arch_engram_omem/BARE_OPERATOR_EXTRACTION_M1_M5.md` (relative to `sprint_dec24/`).
SHA-256: `39285dd0aec228365d2d9f7f96ef40a837ee0482b1c6cacc9c680254a4c900f9`.
Limits: native `.omem` rank/read/router is UNKNOWN; `W_mem` is guide-only and absent from public SpinorFlow; M1 returns learned BF16 vectors, not IDs; the kernels#103 ledger is deterministic but its front end is learned.
Engram: 24 lookups/token/layer, rolling XOR shared across 8 heads, prime+offset partitions, 437.107 GiB combined tables.
Seq 4 braid confirmed with fail-closed labeled as an extension. Seq 6: gap `>2b` is strict, common-mode cancellation needs matched pairs, Welch is not top-1, and M2 `(N-r)_+/N` needs the orthonormal-identity assumptions.
Bench: use the actual NVFP4 grid, not `6.02b+1.76`; typed swaps give `AB=[1,2,0]`, `BA=[2,0,1]`. Matched nulls and kill gates are in artifact section 7.

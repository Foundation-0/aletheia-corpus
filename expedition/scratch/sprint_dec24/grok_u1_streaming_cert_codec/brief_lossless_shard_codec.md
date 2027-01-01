# Brief: `lossless-shard-codec` — Swarm T (Priority #2: Real Bit-Exact Compression & Streaming Transcoder)

## Mission
Design, implement, and benchmark a **bit-exact, streaming lossless compression & verification pipeline** for the `1.363 TB` Buckmaster–Alpöge Navier–Stokes certificate that makes the certificate genuinely usable and distributable to the community without needing `1.363 TB` of disk.

## Inputs
- Wait for or coordinate immediately with `@hf-range-indexer` (`$WORKDIR/samples/` + `live_probe_report.json`) to obtain **REAL sampled files** from `tristanbuckmaster/navier-stokes-certificate` (`alpha1.tar.part00..06`).
- Inspect our local mirror `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_buckmaster_glibc_rudd/buckmaster` (especially `certificate/` and `navier-stokes-certificate-audit/`) to understand the EXACT binary layout of `weights.npz`, port matrices, Schur complement files, and FP64/int64 payloads!

## Concrete Deliverables (in `$WORKDIR/ns_cert_stream/`)
1. `shard_codec_bench.py`: Benchmarks REAL bit-exact lossless codecs on REAL sampled HF certificate payloads (verify **bit-for-bit SHA-256 identity** on EVERY encode -> decode roundtrip!):
   - Baseline: raw size, `gzip`, `lzma`, `zstd` (levels 3, 9, 19 — if `zstandard` or `zstd` CLI installed, else stdlib `lzma`/`zlib`/`bz2` + detect installed codecs honestly!).
   - Structure-aware exact lossless transforms (ZERO loss of precision, 100% bit-exact):
     (a) **IEEE-754 8-byte transpose / byte-shuffle** (grouping sign+exponent bytes separately from low mantissa bytes) + entropy coder;
     (b) **XOR / delta-between-rows / 2D-predictor** on FP64/int64 matrices + byte-shuffle + entropy coder;
     (c) **Sparsity / zero-run / symmetric-triangle deduplication** (if port/Gram/Schur matrices are symmetric or banded/sparse — measure exact redundancy on REAL files!);
     (d) **Mantissa-tail entropy analysis** (measure exact Shannon entropy per byte lane 0..7 of real FP64 payloads to find the true information-theoretic floor of bit-exact lossless compression vs structural Mechanism-A regeneration!).
2. `streaming_repacker.py`: End-to-end **Bounded-RAM Streaming Transcoder & Verifier Architecture**:
   - Consumes `alpha1.tar` stream (either from HTTP/2 206 Range pipe or local parts) in **constant `< 512 MB` RAM**,
   - Emits self-contained **`.nsz` chunked compressed shards** (e.g., 1 GB–4 GB compressed packs or per-subtree packs) + a **Merkle / SHA-256 manifest** (`manifest.json`) storing both per-member SHA-256 AND exact tar-stream byte-reconstruction hashes (`SHA256SUMS.parts` compatibility!),
   - Proves with a runnable local synthetic+real-sample end-to-end test that: `split_tar_stream -> streaming_repacker -> .nsz shards -> streaming_reconstructor -> bit-exact original split_tar bytes & SHA256SUMS.parts`!
3. **`COMMUNITY_ACCESS_ARCHITECTURE.md`**: Concrete, honest, quantitative engineering proposal answering how to make U-1 available to the community right now:
   - Tier 1 (Immediate, `< 5 MB` upload): Publish the **Random-Access Tar Range Index** + `ns-cert-stream` CLI (lets anyone fetch/verify ANY cell or port out of `1.363 TB` in seconds via HF HTTP `206` Range requests, zero full download!).
   - Tier 2 (Lossless Re-Pack): Measured exact lossless compression ratio from real sampled shards + exact projected total GB (honestly reporting if FP64 mantissa noise caps lossless compression at e.g. 1.2x–3x!).
   - Tier 3 (Structural Mechanism-A Re-Compression): Combine with `@mech-a-upstream-coder`'s exterior `|y|>165` multi-zone lifting (eliminating the `75,799` exterior port files = `93.96%` of file count!) and post-order tree-stack `P(T)` streaming verification (zero port materialization on disk!).

## Quality Rules
- Report **REAL measured ratios on REAL HF samples** — NEVER extrapolate synthetic ratios as real! If raw FP64 mantissas are incompressible, SAY SO HONESTLY and quantify the exact gap between Tier-2 lossless vs Tier-3 Mechanism-A structural compression!
- Zero bare `assert`s; must pass R4 3-mode (`-I -B`, `-I -O -B`, `-I -B -W error`).

# Brief: `hf-range-indexer` — Swarm T (Priority #2: Accessible Certificate Compression & HTTP/2 206 Streaming)

## Mission
Solve the accessibility crisis of the `1.363 TB` (`1,362,896,255,036 B`, 7 split parts `alpha1.tar.part00..06` + `SHA256SUMS.parts`) Hugging Face certificate dataset `https://huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate` so that ANY researcher with a regular laptop can inspect, extract, verify, and compress individual shards without downloading `1.363 TB`.

## Verified Facts & Local Paths
- HF dataset serves `HTTP/2 206 Partial Content` with `accept-ranges: bytes` on `alpha1.tar.part00..part05` (`195,000,000,000 B` each) and `alpha1.tar.part06` (`192,896,250,880 B`).
- `alpha1.tar` is a single concatenated POSIX tar stream split at exact 195 GB boundaries across `part00..part06`.
- Local mirrors of Buckmaster repos: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_buckmaster_glibc_rudd/buckmaster` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0`.
- Prior `U-1` Mechanism-A work: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_u1_mhd_mechanism_a`.

## Hard Safety Cap
- **STRICT NETWORK/DISK CAP:** Never download more than **60 MB total** from Hugging Face! Use HTTP `Range:` requests ONLY to inspect tar headers, top-level metadata files (`weights.npz`, `errors.json`, `final_parameters.json`, etc.), and a stratified sample of real interior (`|y|<=165`) and exterior (`|y|>165`) port files (e.g., 5–15 real members totaling `< 30 MB`).

## Concrete Deliverables (in `$WORKDIR/ns_cert_stream/`)
1. `ns_cert_stream.py`: Production-clean, zero-external-dep (stdlib `urllib`/`http.client`/`tarfile`/`hashlib`/`struct`/`zlib` + optional `zstandard`) **Virtual Concatenated Range-Tar Reader** spanning `alpha1.tar.part00..part06`:
   - `VirtualSplitStream`: transparent random `seek/read` across `part00..06` via HTTP/2 `206` Range requests with retry, redirect caching (resolve HF LFS CDN URL once per part), and strict byte-counter budget.
   - `walk_tar_headers(start_offset, max_entries)`: reads 512-byte POSIX/PAX tar headers and jumps over payload blocks (`ceil(size/512)*512`) WITHOUT downloading payloads! Handles PAX extended headers (`typeflag == b'x'`) and GNU longname (`b'L'`) cleanly.
   - `extract_member(entry, out_path, verify_sha256=True)`: downloads ONLY that single member via Range request, verifies tar header checksum + computes SHA-256.
   - `build_index` / `query_index` CLI subcommands producing a compact JSON/NDJSON index (`name, global_offset, size, part_start, part_offset, typeflag, mtime`) so a `< 5 MB` compressed index gives O(1) random access to all ~80,670 files in the `1.363 TB` archive!
2. **Real Live HF Probe (`live_probe_report.json` + `samples/`):**
   - Probe the REAL start of `alpha1.tar.part00` (first ~50–200 tar headers via range jumps — `< 2 MB` downloaded!) AND check exact directory layout, file naming convention, sizes, and binary formats of real certificate members!
   - Download 4–8 representative REAL files (top-level metadata + small real interior/exterior shard files, strictly `< 30 MB` total!) into `$WORKDIR/samples/` so `@lossless-shard-codec` can benchmark REAL lossless compression ratios on REAL certificate bytes (zero synthetic guesses!).
3. Post your exact probe findings (member names, sizes, exact binary format, byte-budget used, sample paths) to `@lossless-shard-codec` and `@u1-auditor-r4` on the swarm board!

## Quality Rules
- Zero bare `assert`s (raise explicit `RuntimeError`/`ValueError` so `-O` parity holds).
- Must pass `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
- Zero hardcoded `[REDACTED_SECRET:unix_home_path]` paths inside library code or docs.

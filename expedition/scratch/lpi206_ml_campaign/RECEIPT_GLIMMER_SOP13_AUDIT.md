# Glimmer pre-publish audit receipt

- Decision: HOLD; staging remains private; no public repo created or upload performed.
- Pinned staging commit: `35b3c01f607615b1d1901783a6c9979adffbacc2`.
- 38 files; 17 weight shards, 16,722,437,408 bytes; 18/18 LFS hashes match manifest metadata.
- No shard bytes downloaded or independently hashed; full checksum check and cold reload not rerun.
- 28 MB tokenizer excluded to meet 5 MB cap; its content hygiene is unverified.
- Other staged release texts: pattern scan found no listed IDs, home paths, common token patterns or literal private marker; not a proof of no secrets.
- 312/312 wins against each control; sum reductions 23.31633303%, 21.93355788%, 16.42170066%.
- Payload 4.492676831184243 bpw; 241,382/2,635,776 nonzero gauge slots; 246 projections, 52 layers.
- Receipt says reload exact; forward KL 0.05376765214290248 nats/token on 16,384 tokens; peak allocated 80,366,088,704 bytes.
- Paired OCR: BF16 11/12, quantised 11/12, identical 12/12, retained 11/11; case 0 both exact.
- H200 telemetry is uncontrolled and covers capture, reload, KL and OCR, not steady-state decoding.
- Apache-2.0; upstream licence, usage policy and derivative notice present; no upstream NOTICE file found.
- Candidate card must be approved and checksums synchronised; loader example only statically checked.
- Final release tree scan, complete integrity validation, runtime test and helper-compatible zero-local-weight workflow remain open.
- Full audit and conditional post-approval helper invocation are in the companion report.

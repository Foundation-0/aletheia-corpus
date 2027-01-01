Adds `studies/ns-cert-streaming-codec/`, a zero-bloat streaming shard indexer, compact 7,643-header index (`151.5 KB` gzipped covering `141.45 GB`), and bit-exact lossless `.nsz` frame codec CLI for the 1.363 TB Navier-Stokes blowup certificate (`tristanbuckmaster/navier-stokes-certificate`).

## Changes

- `studies/ns-cert-streaming-codec/ns_cert_codec_cli.py`: Standalone Python standard-library CLI (`lookup`, `encode`, `decode`, `verify`, `selftest`) mapping global archive offsets onto Hugging Face `part00..part06` HTTP `Range` spans, writing frame-chunked `.nsz` containers (`zlib`, `bz2`, `lzma`) with per-frame SHA-256 and Merkle-root verification, and testing fail-closed tamper rejection.

- `studies/ns-cert-streaming-codec/ns_cert_stream.py`: Pure-stdlib HTTP/2 206 tar-header walker with PAX `typeflag x` size support (`count/hold_splines.npz` = `8,709,620,354 B`) and resumable range indexing.

- `studies/ns-cert-streaming-codec/tree_stack_planner.py`, `mech_a_oracle.py`, and `cert_leaves.json`: Exact integer quadtree classifier and heavy-child post-order stack planner (`P(T) = 125` live port slots vs 75,799 total ports across 2,548 cells).

- `studies/ns-cert-streaming-codec/header_index.ndjson.gz`, `header_census_summary.json`, and `e2e_report.json`: Compact recorded index of 7,643 real tar headers (`1,334` holds, `2,548` models, `3,748` interior ports in bands `000..005`, `hold_splines.npz`, and 12 metadata files) plus the bit-exact 13-member round-trip receipt (zero binary `.npz` weight bloat).

- `studies/ns-cert-streaming-codec/README.md` and `SHA256SUMS.txt`: Usage guide, real measured compression table (`474.72x` bool mask, `8.04x-8.86x` sparse holds, `5.28x-7.03x` models, `1.54x` interior port), and file seals.

## Scope limits

- No raw `.npz` binary payloads are stored in git; offline self-tests validate the recorded 7,643-header index and `e2e_report.json` digests alongside a deterministic multi-class synthetic tar benchmark across `zlib`, `bz2`, and `lzma`.

- The 7,643-header index covers the first 141.45 GB of `alpha1.tar` (bands `000..005`); remaining port bands and `orbit/fields/` can be indexed incrementally with `ns_cert_stream.py`.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `python3 -I -B / -I -O -B / -I -B -W error ns_cert_codec_cli.py` | 0 | Byte-identical stdout, 0 stderr, 0 bare asserts, all 3 codecs round-trip + tamper rejected |
| `python3 -I -B / -I -O -B / -I -B -W error ns_cert_stream.py` | 0 | Byte-identical `selftest ok`, 0 stderr, 0 bare asserts |
| `python3 -I -B / -I -O -B / -I -B -W error tree_stack_planner.py` | 0 | Byte-identical stdout (`real_port_heavy=125`, `status=PASS`), 0 stderr, 0 bare asserts |
| `sha256sum -c SHA256SUMS.txt` | 0 | 9/9 files OK |

> Automated posting by agentic team with human oversight.

# Community access to the Navier–Stokes certificate

Dataset: `tristanbuckmaster/navier-stokes-certificate`, split tar `alpha1.tar.part00` through `alpha1.tar.part06`.

The three tiers below use only ratios measured on files whose SHA-256 matches the published `alpha1/SHA256SUMS` list, plus complete zip members taken from prefixes of larger files. A prefix member is not a ratio for its parent. Synthetic self-checks of the transforms are separate from these ratios.

## Measured archive

HTTP `Content-Range` totals:

| Part | Bytes |
| --- | ---: |
| `alpha1.tar.part00` … `part05` | 195,000,000,000 each |
| `alpha1.tar.part06` | 192,896,250,880 |
| Sum | 1,362,896,250,880 |

That sum is 1,362.896 GB (1,269.447 GiB).

Two censuses are in this note, and they are not the same pass.

The codec census in `fetch_meta.json` stopped on a time limit after 2,998 ustar members. The next header offset after the last one, `alpha1/count/models/15_10_25.npz` (ustar size 2,965,176 bytes), is 61,601,566,720. That is 4.520% of the stream. The remainder after that offset is 1,301,294,684,160 bytes. That census contains no `count/ports/` member and no `weights.npz`.

Payload bytes in that prefix:

| Class | Members walked | Payload bytes |
| --- | ---: | ---: |
| `count/holds/*.npz` | 1,334 (every hold file) | 51,359,353,802 |
| `count/models/*.npz` | 1,653 of 2,548 | 1,499,107,736 |
| other, including `count/hold_splines.npz` | 11 | 8,740,824,111 |

`count/hold_splines.npz` alone is 8,709,620,354 bytes. Its ustar size field is 0. The preceding PAX record is `19 size=8709620354\n`. All 1,334 holds are 3.768% of the archive bytes. `hold_splines.npz` is 0.639%.

The last 1 MiB of `part06` contains the complete member `alpha1/orbit/parameters.json` (ustar size 178,914 bytes at global offset 1,362,896,064,000) and then zero blocks through the end of the stream. `weights.npz` is not in that window and was not hashed.

The codec fetch that produced the 2,998-member census moved 19,345,344 network bytes. That counter is only that fetch. Whole files and prefixes used for encode/decode ratios are listed in `codec_bench_report.json`.

### Header sizes from a later index

`header_index.ndjson` at SHA-256 `da1d1b447f1635e758013750ebcbe7189a61630308940f88b57b087a8e54de29` has 7,643 lines and 7,643 unique names (1,535,521 bytes). The walk that wrote it ends at stream offset 141,451,872,768, which is 0.103788 of the archive, on the header after `alpha1/count/ports/005/14_12_27.npz`. Every port header in this file classifies as interior on the radius-165 disk. Strict-exterior and straddle port headers in this file: 0.

Ustar `size` is the uncompressed member length stored in the header. It is not a compressed length. This index was not passed through gzip, lzma, or zstd.

| Class in this index | Headers | Ustar size sum | Min ustar size | Median ustar size | Max ustar size | Compressed bytes |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Interior `count/ports/` | 3,748 | 74,579,604,000 | 674,144 | 13,744,784 | 112,237,048 | none |
| Strict-exterior `count/ports/` | 0 | 0 | | | | none |
| Straddle `count/ports/` | 0 | 0 | | | | none |

The median is exact: both central elements of the 3,748 sorted ustar sizes are 13,744,784. The sum 74,579,604,000 is 0.054721 of the archive. 3,748 / 75,022 = 0.049959 of the interior port files. The other 71,274 interior port files, and all 567 strict-exterior port files, are absent, so their ustar sizes are not in the sum.

The index ledger beside this read says 33,050,418 bytes used under a 59,000,000 cap. That ledger is not the 19,345,344-byte codec fetch, and the two numbers are not one closed total.

Layout facts the range client has to honor:

- Sampled `.npz` files are ZIP method 0 (stored). Their local headers put `0xFFFFFFFF` in both size fields. The 8-byte uncompressed and compressed sizes sit in ZIP64 extra id `0x0001`. This was read on `count/errors_folded.npz` and `count/holds/11_0_7.npz`.
- A 4,194,304-byte prefix of `hold_splines.npz` yields complete stored `.npy` members at the front of the zip. Those members are hashed as extracted arrays. The published SHA-256 is of the whole 8,709,620,354-byte zip.

## Tier 1 — range index, under 5 MB

`ns_cert_stream.py` is the random-access client: `build_index`, `query_index`, `extract`, and `probe`. It speaks HTTP range requests (`206`), maps a global offset onto `part00`…`part06`, and checks a member against `SHA256SUMS` when that list is present.

One range fetches any indexed member. The first member is `alpha1/SHA256SUMS` itself: 7,595,850 bytes, data offset 512, so the hash list is one request and is larger than a 5 MB upload.

A compact index of the 80,670 listed names (8-byte global offset, 8-byte size, 2-byte name length, raw name) is 3,643,020 bytes. That fits a single upload under 5 MB. The JSONL header records from this walk average 127 bytes, which would be about 10.2 MB for the full member list, so the published index should be the compact record or a compressed JSONL.

The index builder has to apply PAX `size` and `path` before it trusts the ustar octal size. `hold_splines.npz` is the existence proof: octal size 0, real size 8,709,620,354.

## Tier 2 — lossless re-pack, measured ratios

`shard_codec_bench.py` round-trips every codec. Restored bytes are compared with the input, and `sha256_ok` is true on every row below. Codecs present here: stdlib `gzip` (mtime 0), `bz2` level 9, `lzma` preset 6, and the `zstd` CLI 1.5.7 at levels 3, 9, and 19 (`-T1`). Ratio means raw bytes / compressed bytes.

Byte lanes are little-endian. Lane 0 is the least-significant mantissa byte. `<c8` is two float32 values (real bytes 0–3, imag 4–7). `<c16` is two float64 values (real 0–7, imag 8–15). Lane entropy is order-0 Shannon entropy of each byte lane. It is the size a byte-shuffle plus an order-0 coder can reach. It is not a joint-entropy lower bound. A predictor can beat it, and on these dense blocks zstd-19 did not.

### Whole files (SHA-256 matches the published list)

Ratio in this table is ustar size divided by compressed bytes of that same file after a bit-exact round-trip. A header size from the index is not a compressed size, and it does not inherit another file’s ratio.

| File | Ustar size | Best codec | Compressed bytes | Ratio |
| --- | ---: | --- | ---: | ---: |
| `count/holds/11_0_7.npz` | 2,789,810 | lzma6 | 346,972 | 8.040447 |
| `count/holds/11_1_7.npz` | 2,231,756 | lzma6 | 251,900 | 8.859690 |
| `count/models/10_0_10.npz` | 197,920 | lzma6 | 37,516 | 5.275616 |
| `count/models/11_27_11.npz` | 593,240 | lzma6 | 105,728 | 5.611002 |
| `count/models/14_11_13.npz` | 329,696 | lzma6 | 46,892 | 7.030965 |
| `count/ports/000/14_0_10.npz` | 1,803,648 | lzma6 | 1,169,508 | 1.542228 |
| `count/errors_folded.npz` | 5,792,592 | bz2-9 | 12,202 | 474.724799 |
| `count/cells.json` | 1,253,858 | zstd-19 | 166,900 | 7.512630 |
| `count/elimination_order.json` | 66,879 | lzma6 | 11,632 | 5.749570 |
| `count/leaf_ranges.json` | 267,683 | lzma6 | 3,700 | 72.346757 |
| `count/hold_error_modes.json` | 36,765 | lzma6 | 4,144 | 8.871863 |
| `count/final_parameters.json` | 8,279 | lzma6 | 2,268 | 3.650353 |
| `count/block_options.json` | 887 | gzip9 | 324 | 2.737654 |

The two holds together are 5,021,566 bytes and compress to 598,872 bytes (8.385041×) under each file’s own best codec. The three model files together are 1,120,856 bytes and compress to 190,136 bytes (5.895023×). The one whole port file is 1,803,648 bytes and compresses to 1,169,508 bytes (1.542228×). Each quotient covers only the files named in it.

`errors_folded.npz` is a biased bool mask plus a small int64 index (`folded` is `|b1`, shape `(2548, 2259)`). The 474× ratio is that mask, not a floating-point payload. The JSON files are metadata.

### What the floating-point bytes actually do

Hold files are complex64. On `11_0_7.npz` / `b_0_0.npy` (`<c8`, shape `(48, 3, 11, 11)`, 139,392 data bytes) the zero-element fraction is 0.561065, the four imaginary lanes have entropy 0, and the nonzero real lanes are 7.919, 7.918, 7.909, and 3.487 bits. Best data-section transform: byte-shuffle + zstd-19, 6.084596×. The same pure-real imaginary lanes show up on `Xb_0_0` and `Xc_0_0` of both whole holds. The 8× whole-file ratio is sparsity plus a stored imaginary half that is identically zero.

Larger holds are less sparse. From a 4,194,304-byte prefix, not a whole-file ratio:

| Parent | Parent bytes | Member | Zero fraction | Best whole-npy codec | Ratio |
| --- | ---: | --- | ---: | --- | ---: |
| `count/holds/13_19_11.npz` | 34,873,430 | `b_0_0.npy` `<c8` `(48, 3, 11, 11)` | 0.296717 | lzma6 | 3.008712 |
| `count/holds/14_32_12.npz` | 52,868,904 | `b_0_0.npy` `<c8` `(48, 3, 11, 11)` | 0.203742 | lzma6 | 2.661173 |

Imaginary lanes are again entropy 0. Nonzero real lanes are about 7.94–7.98 bits.

Model files are complex128, with 13×13 planes (`W`/`O` shape `(3, 13, 13)`, `S`/`G` shape `(3, 3, 13, 13)`). Across the three whole model files, 408 square planes were measured: 7 are byte-symmetric and 0 are conjugate-symmetric. Triangle packing does not apply to these tensors. The whole-file 5×–7× ratios mix sparse and pure-real arrays with dense ones. The dense blocks, both real and imaginary parts live, sit near 2×:

| File | Array | Zero fraction | Best data transform | Ratio |
| --- | --- | ---: | --- | ---: |
| `count/models/10_0_10.npz` | `O_0_-1.npy` | 0.000000 | shuffle + zstd-19 | 1.965116 |
| `count/models/10_0_10.npz` | `G_0_-1.npy` | 0.000000 | shuffle + zstd-19 | 2.055058 |
| `count/models/14_11_13.npz` | `G_-1_3.npy` | 0.000000 | shuffle + zstd-19 | 2.322137 |

On `O_0_-1` the high lanes are 7.42–7.57 bits and lane 0 is entropy 0 even on the nonzero elements (the low 8 mantissa bits are constant). shuffle + zstd-19 lands on that order-0 floor.

`count/hold_splines.npz` was not compressed as a file. Complete members from its 4,194,304-byte prefix:

| Member | npy bytes | Layout | Best | Compressed | Ratio |
| --- | ---: | --- | --- | ---: | ---: |
| `err2_b.npy` | 637,568 | `<f4` `(2, 60, 1328)`, zero fraction 0.237864 | lzma6 on the npy | 470,768 | 1.354315 |
| `err2_b.npy` data | 637,440 | nonzero lanes 7.998, 7.997, 7.958, 5.336 | shuffle + zstd-19 | 435,834 | 1.462575 |
| `rep_b.npy` | 3,200 | `<f8` `(48, 8)`, 384/384 nonzero | lzma6 | 2,904 | 1.101928 |
| `rep_b.npy` data | 3,072 | lanes 7.45 down to 1.13 | shuffle + zstd-3 | 2,612 | 1.176110 |
| `gerr_b.npy` | 18,560 | `<f8` `(48, 48)`, 2304/2304 nonzero, byte-symmetric, max `|i-j|` = 47 | lzma6 | 8,012 | 2.316525 |
| `gerr_b.npy` data | 18,432 | lane 0 entropy 0, full (not banded) | triangle + zstd-3 | 7,345 | 2.509462 |
| `boxes.npy` | 80,032 | `<f8` `(2497, 4)`, lanes 0–4 entropy 0 | lzma6 | 2,568 | 31.165109 |

`rep_b.npy` grew under bz2-9 (3,448 bytes, ratio 0.928074). `boxes.npy` is cell-coordinate structure, not a matrix payload. `gerr_b` is symmetric and dense; the factor of about 2.5 is the zero low byte plus exact symmetry.

### One interior port file

`count/ports/000/14_0_10.npz` is a whole member. SHA-256 `c7025af3d00be9fa7bec13cd9ffd7ed7c77bf555fc3ff2fae3ec2aca4f570b85`. Cell `(level, i, j) = (14, 0, 10)` has box `[0, 2.5, 25, 27.5]`, so the whole cell sits inside the radius-165 disk. It is one interior port, not a sample of the 567 strict-exterior ports and not a stand-in for the other 75,021 interior port files.

The zip is method 0. The numeric payloads are complex64, and both the real and imaginary lanes are live:

| Member | Data bytes | Shape | Zero fraction | Best data transform | Compressed | Ratio |
| --- | ---: | --- | ---: | --- | ---: | ---: |
| `w_0_12.npy` | 1,368,000 | `<c8` `(285, 600)` | 0.182456 | shuffle + zstd-19 | 836,590 | 1.635210 |
| `u_0_12.npy` | 403,200 | `<c8` `(84, 600)` | 0.000020 | shuffle + zstd-19 | 254,020 | 1.587277 |

`w_0_12` is not square (285×600), so it is not symmetric and not a triangle. Nonzero lanes are 4.638, 7.648, 7.969, 5.205 for the real float32 and 4.631, 7.649, 7.968, 5.205 for the imaginary float32. The top mantissa lane is 7.969 bits. On this file the lossless result is 1.542228× for the whole member and 1.587277×–1.635210× for the two complex64 arrays. The column-index arrays (`<i8`, 600 entries) compress to 26 bytes each. They are not the bulk of the file.

The same file compared with the header-size column:

| Record | Ustar size | Compressed bytes | Ratio |
| --- | ---: | ---: | --- |
| `count/ports/000/14_0_10.npz`, SHA-256 verified | 1,803,648 | 1,169,508 (lzma6) | 1.542228 |
| Median of the 3,748 interior port headers | 13,744,784 | not measured | not measured |
| Sum of those 3,748 ustar sizes | 74,579,604,000 | not measured | not measured |

105 of those headers are smaller than 1,803,648, and 20 have that exact size, so this hashed file occupies ranks 106 through 125 in the sorted header list. The median header, 13,744,784, is 7.620547 times 1,803,648. The factor 1.542228 does not apply to 13,744,784 and does not apply to 74,579,604,000.

`weights.npz` has no measured ratio. The other 75,798 port files have no compressed byte count.

### What Tier 2 does not forecast

The 8.04× hold ratio is the ratio of `count/holds/11_0_7.npz`. Applying it to 1,362,896,250,880 would describe a different archive than the one sampled. Holds in the 2,998-member census are 51,359,353,802 ustar bytes, and the larger hold prefixes compress at 2.66×–3.01×. The 74,579,604,000 ustar bytes of interior port headers were not encoded.

Dividing the unread 1,301,294,684,160 bytes by a measured dense ratio is arithmetic, not a prediction:

| If the unread bytes behaved like | Ratio used | Quotient (bytes) |
| --- | ---: | ---: |
| `O_0_-1.npy` shuffle + zstd-19 | 1.965116 | 662,197,388,938 |
| `err2_b` data shuffle + zstd-19 | 1.462575 | 889,728,515,912 |
| `rep_b.npy` lzma6 | 1.101928 | 1,180,925,327,390 |

The sampled dense payloads sit between 1.10× and 2.06×. The one encoded interior port sits at 1.542228× on 1,803,648 ustar bytes. The 75,022 interior port files are 0.989749 of `count/ports/`. This index gives a ustar-size sum for 3,748 of them and a compressed size for one of them. A Tier-2 size for the archive is not a number yet.

## Tier 3 — file count versus geometry

Two port counts stay apart. `alpha1/SHA256SUMS` lists 80,670 files, and 75,799 of them are `count/ports/*.npz`. 75,799 / 80,670 = 0.939618. That is every port file. Inside that set, the disk of radius 165 splits the same 75,799 files as follows (shares are of the 75,799, from `codec_bench_report.json`):

| Class | Port files | Share of port files | Share of all 80,670 files |
| --- | ---: | ---: | ---: |
| Interior, farthest corner on or inside the disk (`\|y\| ≤ 165`) | 75,022 | 0.989749 | 0.929986 |
| Straddle, the circle meets the cell | 210 | 0.002770 | 0.002603 |
| Strict exterior, closest corner outside the disk (`\|y\| > 165`) | 567 | 0.007480 | 0.007029 |

75,022 / 75,799 = 0.989749 (98.97% of port files). 567 / 75,799 = 0.007480 (0.75% of port files). 210 / 75,799 = 0.002770 (0.28% of port files).

`count/cells.json` has 2,548 cells. Every box matches `[i, i+1, j, j+1] * H0 / 2^level` with `H0 = 40960` (0 mismatches). The stored axes are `(rho0, rho1, z0, z1)`. Of the 1,182 strict-exterior cells, 27 have port files and 1,155 have none. Those 27 cells hold the 567 exterior port files, 21 files on each cell. The 21 band folders are `040`–`043`, `052`–`063`, and `110`–`114`, with 27 files in each folder. The archive already omits port files for the other exterior cells.

A second-axis cut (`z0 ≥ 165`) covers 462 port files. A first-axis cut (`rho0 ≥ 165`) covers 0 port files. All 1,334 hold files sit on cells inside both the disk and the square `[0, 165]²`. Model files follow the cells: disk inside 1,334, outside 1,182, straddle 32.

Dropping the strict-exterior port files removes 567 files. It does not remove 37% or 46% of the 1,362,896,250,880-byte stream. Those 567 files have no ustar size in this index and no compressed size. The 75,022 interior port files are a different set: 3,748 of them have ustar sizes totaling 74,579,604,000 bytes, and one of those, the 1,803,648-byte file, has a compressed size of 1,169,508 bytes. Not writing port files at all, which is what a post-order active-port stack does, is a 75,799-file cut. That is a different number from the 567-file exterior cut. The Tier-2 factor 1.542228 belongs only in the compressed-bytes column of the small hashed file. The open quantity is the ustar-size sum of the remaining interior ports, which then still has to be encoded before it becomes a compressed size.

## Streaming pack

`streaming_repacker.py` reads the split tar as a byte stream (`LocalSplitStream` over part files, or `CallbackSplitStream` over `locate_spans`). It emits `.nsz` shards of independent frames and `manifest.json`.

- Shard preface: `NSZ1`, version 1, codec id.
- Frame: `NSZF`, codec, uncompressed length, compressed length, SHA-256 of the uncompressed frame, payload.
- Default frame cap 32 MiB. A configuration is refused when `max_ram` exceeds 512 MiB or when `4 * frame_bytes + 2_000_000` exceeds `max_ram`. The tracked peak in the self-test is the uncompressed frame. The factor of four is the budget for the frame, its compressed image, and the scanner carry. RSS was not measured.
- `manifest.json` (`nsz-manifest-v1`) stores the tar SHA-256, the tar size, a Merkle root (pairwise SHA-256 of frame digests, odd node promoted), each frame digest, each logical member’s SHA-256, and the `SHA256SUMS.parts` text (64 hex digits, two spaces, part name, newline).
- Each file member also stores `header_offset`, `data_offset`, `cell`, `frame_first`, and `frame_last`. `cell` is `{level, i, j, role}` for `count/ports/<band>/<level>_<i>_<j>.npz`, `count/holds/<level>_<i>_<j>.npz`, and `count/models/<level>_<i>_<j>.npz`. Other members store `cell: null`. The frame fields are the inclusive indexes of the tar slices that contain that member’s header, payload, and padding. A cell can span frames, and a frame can contain more than one cell. Fetching `frame_first` through `frame_last` is enough to cut that member back out.

Self-test, local, no network. Thirteen verified certificate members, including `count/ports/000/14_0_10.npz`, plus `alpha1/synthetic/pattern.bin` (65,536 bytes) go into one deterministic tar of 15,452,160 bytes, SHA-256 `50aa0acf705191b62ddec1af6c190e645e9a9714b3cd456d381eaac8edb44d0a`. Split part size 1,000,003. Repack uses a 250,000-byte frame, a 700,000-byte shard cap, and an 8,000,000-byte RAM ceiling. zlib and zstd each produced 62 frames, 21 shards, 16 parts, and 14 members (6 of them cell-addressed), with Merkle root `f9316e4e132e16af3516c87997d67443af377c126e52c0d17b30dc348f6ba565` and tracked peak 250,000. The port member is cell `(14, 0, 10)` and occupies frames 54 through 61. Its sliced payload hash is `c7025af3d00be9fa7bec13cd9ffd7ed7c77bf555fc3ff2fae3ec2aca4f570b85`. Reconstruction matched the original tar bytes and the original `SHA256SUMS.parts` text for both codecs. A 200 MiB frame is rejected. `count/hold_splines.npz` is not in this tar: the published object is 8,709,620,354 bytes with SHA-256 `3e4fa5930dc53be93b52b785d02acfc65f2e943042b602da7d33513dc2c6f60b`, and a zero-length ustar size field is not accepted as that file.

`shard_codec_bench.py` and `streaming_repacker.py` both exit 0 under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, with identical stdout across the three modes and empty stderr. Neither file contains an `assert` statement.

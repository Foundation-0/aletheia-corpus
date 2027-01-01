# Ship audit

Audit of `ns_cert_stream/` and `mech_a_pack/` against the published `alpha1/SHA256SUMS` list (80,670 files), the saved header index, and a local checkout of `tristanbuckmaster/navier-stokes` at `04d6f97e4a3092e2ab0f210a319eb97b551068ee`. No new bytes were fetched from Hugging Face for this audit.

## Verdict

**(a) HOLD** on publishing `ns_cert_stream` to `Foundation-0/navier-stokes-cert-lab` or `Foundation-0/continuum`.

**(b) GO** on opening an upstream issue, with `mech_a_j_relaxation.patch`, on `tristanbuckmaster/navier-stokes` at commit `04d6f97`. The upstream certificate suite was not executed. This GO is for opening the issue.

The HOLD is the architecture note. `COMMUNITY_ACCESS_ARCHITECTURE.md` still describes a 2,998-member walk that reached no port file. The header index, after `extend_index` stopped, contains 3,748 interior port sizes totaling 74,579,604,000 bytes. The download sum of the two recorded counters is 52,395,762, under 60,000,000. Source SHA-256 values below match the three-mode run, so that run was not repeated. A fresh `ast` scan still finds 0 `Assert` nodes.

## R4 three-mode parity

Each script was run as `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. An `ast` scan of the seven scripts found 0 `Assert` nodes. Stdout matched across the three modes and stderr was empty, except for the mid-edit failure noted under `ns_cert_stream.py`.

| Script | Exit codes | Stdout SHA-256 |
| --- | --- | --- |
| `mech_a_pack/mech_a_oracle.py` | 0, 0, 0 | `df583d42479e8f97083e6116f555300fa93df305b65fd31676200f1bfefbf954` |
| `mech_a_pack/tree_stack_planner.py` | 0, 0, 0 | `41684caae06a646cca2ba6931e2cdf73dfc6141102d353ecd3562fb9e56dad3b` |
| `mech_a_pack/test_mech_a_pack.py` | 0, 0, 0 | `5e143a2b5c8c01047aa7be4b8182ea107ff85981ab59d3999a843c5c26b82eeb` |
| `ns_cert_stream/tier3_stream.py` | 0, 0, 0 | `41684caae06a646cca2ba6931e2cdf73dfc6141102d353ecd3562fb9e56dad3b` |
| `ns_cert_stream/shard_codec_bench.py` | 0, 0, 0 | `9c20c8fe948c3b94704037174a4d01b1e8d8c84b4d26f05d9ef5ae76ad580844` |
| `ns_cert_stream/streaming_repacker.py` | 0, 0, 0 | `cb43e132222a13eca492da7e7f3064b8ac2d774432279bd4901be6b079225d22` |
| `ns_cert_stream/ns_cert_stream.py` | 0, 0, 0 | `8cdae19fafa1e644564f08896cfe9b60b8234a98229d7b594a881f5c2aab48d5` |

`tier3_stream.py` prints the same stdout as `tree_stack_planner.py`. `test_mech_a_pack.py` printed `ns_repo=skipped` because `NS_REPO` was unset. A separate `patch -p1 --dry-run --batch` of `mech_a_j_relaxation.patch` from the repository root returned 0 and left `git status --short` empty.

`ns_cert_stream.py` changed while the first three-mode pass was in flight. That copy failed in all three modes inside `_test_pax_size_overrides_zero_ustar`: `tarfile.PAX_FORMAT` had written a plain ustar member, the test zeroed its size, and the walker then rejected the payload as a header (`tar header checksum failed at offset 512`). The file now builds a real typeflag `x` record whose body is `size=<len>` and a ustar header whose size field is 0. The three-mode rerun of that file prints `selftest ok` and is the row above. Its SHA-256 is `461bc0cb9415b334b38e944e31329e175f1c5b3acf42af42327f1f1c40cf7e34` (90,136 bytes).

`shard_codec_bench.py` reported `result=PASS` on 24 rows and 0 `sha256_ok` failures. The regenerated stdout matches `codec_bench_report.json`. `streaming_repacker.py` reported `result=PASS`. Both codecs reconstructed tar SHA-256 `50aa0acf705191b62ddec1af6c190e645e9a9714b3cd456d381eaac8edb44d0a` (15,452,160 bytes) and Merkle root `f9316e4e132e16af3516c87997d67443af377c126e52c0d17b30dc348f6ba565`. Those two digests match `e2e_report.json` and the streaming section of the architecture note. The 13 real members in that tar match `SHA256SUMS`, including `count/ports/000/14_0_10.npz`.

## Real sample and header audit

`SHA256SUMS` has 80,670 entries: 75,799 `count/ports/*.npz`, 1,334 `count/holds/*.npz`, 2,548 `count/models/*.npz`, 968 `orbit/fields/`, and 21 other names. Every whole file under `ns_cert_stream/real_hf/files/` (prefix extracts excluded) matches that list. The on-disk port file is 1,803,648 bytes, SHA-256 `c7025af3d00be9fa7bec13cd9ffd7ed7c77bf555fc3ff2fae3ec2aca4f570b85`.

Part sizes recorded from `Content-Range` sum to 1,362,896,250,880 bytes (`part00`–`part05` at 195,000,000,000 each, `part06` at 192,896,250,880). This audit did not repeat those range requests.

`count/hold_splines.npz` is in the index at global offset 30,943,744 with size 8,709,620,354. The next header, `count/holds/11_0_7.npz`, sits at the PAX-padded end of that size. The published whole-file SHA-256 is `3e4fa5930dc53be93b52b785d02acfc65f2e943042b602da7d33513dc2c6f60b`. The whole object was not downloaded. Prefix `.npy` members are round-tripped as extracted arrays. They are not a SHA-256 of the 8,709,620,354-byte zip. The empty-file digest `e3b0c442…` is not used for this member in `e2e_report.json`.

`extend_index` is no longer running. The saved index holds 7,643 members, 0 duplicate names, and one offset gap: 1,024 bytes between `count/hold_error_modes.json` and `count/hold_splines.npz`, the unindexed PAX header. The first member is `alpha1/SHA256SUMS`, 7,595,850 bytes, at offset 0. The last member in this file is `alpha1/count/ports/005/14_12_27.npz`.

| Class | Members | Payload bytes from tar headers |
| --- | ---: | ---: |
| `count/holds/*.npz` | 1,334 | 51,359,353,802 |
| `count/models/*.npz` | 2,548 | 6,753,160,024 |
| `count/ports/*.npz` | 3,748 | 74,579,604,000 |
| other | 13 | 8,753,841,669 |
| Sum | 7,643 | 141,445,959,495 |

All 3,748 port headers classify as interior (`|y| ≤ 165`) by exact integer arithmetic on `(level, i, j)`. Bands present are `000` through `005`. Strict-exterior ports (567 files, bands `040`–`043`, `052`–`063`, `110`–`114`) are not in this prefix. Port sizes: minimum 674,144, median 13,744,784, maximum 112,237,048. One hundred twenty-five of the 3,748 are at or below the one hashed port (1,803,648). That hashed file is a small interior port. 71,274 other interior port files, all 210 straddle files, and all 567 exterior port files have no size in this index.

`header_census.jsonl` is the older 2,998-member prefix (1,334 holds, 1,653 models, no ports) and matches the opening table of the architecture note. It is not the index above.

A compact record of 8+8+2 bytes plus the raw `SHA256SUMS` name is 3,643,020 bytes for all 80,670 names. That file has not been written. The saved index is a partial NDJSON.

## Download cap

The hard cap is 60,000,000 bytes. Two counters exist.

| Counter | Bytes | State after the walk stopped |
| --- | ---: | --- |
| `ns_cert_stream/byte_ledger.json` `used` | 33,050,418 | Final for this walk. `cap` on that run is 59,000,000. No `extend_index` process remains. |
| `real_hf/fetch_meta.json` `network_bytes` | 19,345,344 | Static. No remaining script writes this field. |

The ledger was observed earlier at 11,796,748, which is smaller than 19,345,344, so the fetch total is not contained in that earlier snapshot. Treating the counters as disjoint, the sum is 52,395,762, under 60,000,000. The walk has stopped, so the ledger is not climbing toward its 59,000,000 run cap. The cap check passes on that sum. The two numbers are still separate records.

## Measured compression (Tier 2)

Ratios are raw bytes / compressed bytes from the three-mode rerun of `shard_codec_bench.py`. Every encode/decode compared equal to the input bytes. Whole-member rows match `SHA256SUMS`. Prefix rows are complete zip members cut from a prefix. They are not ratios for the parent file.

| File | Bytes | Class | Best codec | Compressed | Ratio |
| --- | ---: | --- | --- | ---: | ---: |
| `count/holds/11_0_7.npz` | 2,789,810 | complex64 hold | lzma6 | 346,972 | 8.040447 |
| `count/holds/11_1_7.npz` | 2,231,756 | complex64 hold | lzma6 | 251,900 | 8.859690 |
| `count/models/10_0_10.npz` | 197,920 | complex128 model | lzma6 | 37,516 | 5.275616 |
| `count/models/11_27_11.npz` | 593,240 | complex128 model | lzma6 | 105,728 | 5.611002 |
| `count/models/14_11_13.npz` | 329,696 | complex128 model | lzma6 | 46,892 | 7.030965 |
| `count/ports/000/14_0_10.npz` | 1,803,648 | interior port | lzma6 | 1,169,508 | 1.542228 |
| `count/errors_folded.npz` | 5,792,592 | bool mask | bz2-9 | 12,202 | 474.724799 |
| `count/cells.json` | 1,253,858 | JSON | zstd-19 | 166,900 | 7.512630 |
| `count/elimination_order.json` | 66,879 | JSON | lzma6 | 11,632 | 5.749570 |
| `count/leaf_ranges.json` | 267,683 | JSON | lzma6 | 3,700 | 72.346757 |
| `count/hold_error_modes.json` | 36,765 | JSON | lzma6 | 4,144 | 8.871863 |
| `count/final_parameters.json` | 8,279 | JSON | lzma6 | 2,268 | 3.650353 |
| `count/block_options.json` | 887 | JSON | gzip-9 | 324 | 2.737654 |

Prefix floors, not whole-file ratios: `hold_splines` `rep_b.npy` lzma6 1.101928× (3,200 bytes), `err2_b.npy` lzma6 1.354315× (637,568 bytes), larger-hold `b_0_0.npy` lzma6 3.008712× and 2.661173× (139,520 bytes each). The 474× row is the bool mask. The 8× hold rows are sparse complex64 with a zero imaginary half. The one port row is 1.542228× on a 1,803,648-byte file. The median tar size of the 3,748 interior ports in the index is 13,744,784 bytes.

The architecture note keeps those measured ratios apart from the 75,799 / 80,670 file-count share, states that 1.965116× applied to the old unread remainder is arithmetic rather than a forecast, and states that dropping exterior ports removes 567 files. Those separations are right. The same note still says, in the opening census, that no `count/ports/` member was reached, and later that the interior-port byte total is unread except for the 1,803,648-byte file. The header table replaces that sentence: 74,579,604,000 bytes of interior port payload size are known from headers, 1,803,648 of those bytes were hashed, and 71,274 other interior port files plus all 210 straddle and 567 exterior port files have no size in this index.

## Geometry and the tail patch (Tier 3)

Recomputed from `count/cells.json` and `SHA256SUMS` with integer squares on the dyadic grid `H0 = 40960`. Box formula mismatches: 0. Corners on `|y| = 165`: 0. Float `rho^2 + z^2` versus the integer test disagreed on 0 of the 2,548 cells. The float counterexample `0x1.d2b0c30200317p+6`, `0x1.d2b0c30200315p+6` is outside by the integer test and not outside by a product against `165.0 * 165.0`. It is not a cell corner.

| Class | Cells | Port files |
| --- | ---: | ---: |
| Interior, farthest corner on or inside the disk | 1,334 | 75,022 |
| Straddle | 32 | 210 |
| Strict exterior, closest corner outside the disk | 1,182 | 567 |

75,799 / 80,670 = 0.939618 of all data files. 75,022 / 75,799 = 0.989749 of port files. 567 / 75,799 = 0.007480. The 567 exterior port files sit on 27 cells, 21 files each, in the 21 band folders named above. The other 1,155 exterior cells have no port file. `cert_leaves.json` matches these weights and has SHA-256 `575894fa0013123a4936bc92d8e9178558fa1d05de0152a6f86fb97e64f6b15c`. The same digest is on the copy under `ns_cert_stream/`.

An independent post-order stack on that quadtree (3,397 nodes, 867 cells with ports, heaviest cell 119) gives heavy-first peak 125, light-first peak 164, Strahler number 6, and unit-pebble heavy peak 12. `tree_stack_planner.py` also reports geometric order 130. The synthetic 8-ary depth-4 trees match the printed pins (balanced peak 33 either order, skewed heavy 12 and light 33).

Upstream lines checked at `04d6f97`:

| Location | Text found |
| --- | --- |
| `certificate/nsorbit/weights/functions.py:73` | `require(J == 1, …)` |
| `certificate/nsorbit/weights/tail.py:110` | forcing modes tested against `levels[0]` |
| `certificate/nsorbit/weights/tail.py:283` | zone already in `1 .. len(levels)` |
| `certificate/nsorbit/weights/tail.py:449` | `first_tail_level=levels[0]`, `last_level=levels[-1]` |
| `certificate/nsorbit/plane/admissible_charge.py:55` | `len(levels) == 1` |
| `certificate/nsorbit/final.py:244` | force mode compared with `first_tail_level` |
| `certificate/nsorbit/data/read.py:59` | `PORT_FILES = 75799` |
| `lean/CoerciveChallenge.lean:732` | `structure PieceWeights` |
| `lean/CoerciveChallenge.lean:860` | `multiplierGap` |

The patch does not touch Lean. For one level, `levels[0] == levels[-1]`, so the `final.py` switch from `first_tail_level` to `last_level` is the same comparison. `TailEnclosure.level` counts levels strictly below the argument, so with `levels = [L]` the patched class key `(level(L+1), level(v))` is `(1, 0)` for every `v <= L`, which is the key the current `admissible_charge.py` uses. The patch’s exterior test is `_strict_exterior` on integer squares of the closest corner `(box[:, 0], box[:, 2])`. `165.0 * 165.0` does not appear in the patch. `J == 1` remains the requirement until the patch is applied.

`mech_a_j_relaxation.patch.raw` is an extra file. The dry-run was the `.patch` file only.

## Hygiene

Scanned the Python, Markdown, and patch files under `ns_cert_stream/` and `mech_a_pack/`, excluding `real_hf/`, `samples/`, and bytecode. No host absolute path, no host user name, and no token or key pattern.

## Checksums of the audited sources

| SHA-256 | Bytes | Path |
| --- | ---: | --- |
| `461bc0cb9415b334b38e944e31329e175f1c5b3acf42af42327f1f1c40cf7e34` | 90,136 | `ns_cert_stream/ns_cert_stream.py` |
| `02993397d401e61e7046426264e10ff1c0d0425f1952b55627c2350f0240baf9` | 35,174 | `ns_cert_stream/shard_codec_bench.py` |
| `ab433c1fd6d6cdf59ba7b92c254bb66e236340f70d5fb290b0e3324f0bca6c94` | 33,760 | `ns_cert_stream/streaming_repacker.py` |
| `116436ca4a307d7f5b282671ad530b812baf2ef8c114fe534be8e32411f7f993` | 816 | `ns_cert_stream/tier3_stream.py` |
| `67353a6a7716458d2ce6b82942e8b4d32069cafbdfa1fcf649b0d522e980fca2` | 16,840 | `ns_cert_stream/COMMUNITY_ACCESS_ARCHITECTURE.md` |
| `52345a82cb5b8d2d9f641d2fc95fb031548cc8c40ae1f5318df6005493e02b97` | 2,521 | `ns_cert_stream/TIER3.md` |
| `9c20c8fe948c3b94704037174a4d01b1e8d8c84b4d26f05d9ef5ae76ad580844` | 347,351 | `ns_cert_stream/codec_bench_report.json` |
| `cb43e132222a13eca492da7e7f3064b8ac2d774432279bd4901be6b079225d22` | 3,760 | `ns_cert_stream/e2e_report.json` |
| `b6eb6255007962eccf3b966cb091b18f58f66fa44878dce8583763e501f83dfa` | 6,434 | `mech_a_pack/mech_a_j_relaxation.patch` |
| `cab2839d644952615083aaa8d5513dfa87b6801b27b2cb07a4feed0f3f8b3482` | 12,882 | `mech_a_pack/mech_a_oracle.py` |
| `54fb0a82003051d84b748e79d86c6f54635f9411f98561d497e2c7042862d5e8` | 13,936 | `mech_a_pack/tree_stack_planner.py` |
| `5c1ec2b7046a68bca0f96e84dad46b96c1ab82c41ef12c323da6b37a0ef1d961` | 8,092 | `mech_a_pack/test_mech_a_pack.py` |
| `8b28408a23b6aca3397e6a41cc2f50a4bfca3c85976e48371936e37f7a0cf12f` | 7,228 | `mech_a_pack/MECH_A_TECHNICAL_NOTE.md` |
| `575894fa0013123a4936bc92d8e9178558fa1d05de0152a6f86fb97e64f6b15c` | 32,609 | `mech_a_pack/cert_leaves.json` |

`header_index.ndjson` at the stopped read is 1,535,521 bytes, SHA-256 `da1d1b447f1635e758013750ebcbe7189a61630308940f88b57b087a8e54de29`.

## What closes the HOLD

The walk has stopped, the disjoint-counter sum is 52,395,762, and `ns_cert_stream.py` still has SHA-256 `461bc0cb9415b334b38e944e31329e175f1c5b3acf42af42327f1f1c40cf7e34`.

Publish after this is true: `COMMUNITY_ACCESS_ARCHITECTURE.md` drops the claim that no port member was reached, and it reports header sizes and hashed payloads as separate columns. The 1.542228× ratio stays attached to the 1,803,648-byte file. The 74,579,604,000-byte interior-port header sum, or a later index, is the size column. It is not a compression ratio.

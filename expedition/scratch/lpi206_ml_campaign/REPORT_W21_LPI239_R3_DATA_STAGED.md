# LPI-239 Stage-3 data restage receipt

Status: window-level data gates pass; full task hygiene and payload-disjointness do not.
Scoring remains unapproved pending provenance and content review.
Stager: `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage_lpi239_r3.py`
Output: `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/`
Independent audit: `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/audit_lpi239_r3.py`
Manifest SHA-256: `b1b7a5b0ca2d14a1758ba03d1573d1621f7b2f59054f65a5709c5bae10b4653c`
All 255 pinned shards verified: 14,399,055 compressed bytes, 12,490 rows.
`sha256sum -c SHA256SUMS`: PASS for all 11 listed files.
Tuples are (payload bytes, trajectories, surviving windows, selected windows).
Train: (6,799,988, 524, 33,059, 4,096); 511 panel trajectories.
Validation: (1,199,397, 93, 7,282, 512); 93 panel trajectories.
Shared32 among surviving windows: 0; trajectory-ID intersection: 0.
Complete train and validation payloads do share 32-byte substrings.
The locked exclusion applies to eligible windows, not all complete payloads.
Training windows excluded by validation 32-byte intersection: 8,056.
Selected byte counts: train 262,144; validation 32,768.
Binary layout: repeated u32 little-endian length followed by complete UTF-8 JSONL payload.
Index offsets are absolute payload starts; assistant spans are payload-relative [start,end).
Frozen window files contain absolute u64 little-endian code-file offsets.
Visual f32 files are little-endian [tile][16][64]; metadata is one u8 per tile.
Visual sizes, hashes, finite values and range [-1,1] were verified.
No weights or staged data were created inside the expedition repository.
Repository hygiene FAIL: 346 pre-existing .bin and 14 pre-existing .parquet files.
Inventory: `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/preexisting_binary_inventory.txt`
Source teacher identity and upstream rights are unverified; automated screening is not exhaustive.

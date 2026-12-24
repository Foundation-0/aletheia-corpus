# LPI-239 Stage-3 data staging receipt

Directory: [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/
Source: DSFFGFG456/fable-5-coding-and-debugging-traces at dd283de3f8b7ab5ecb2f4a26a22717f162d71557.
File listing below uses paths relative to the directory above: bytes, SHA-256, unigram entropy in bits/byte.

- LICENSE_NOTICE.txt: 796 B; 44d9b3619923196f71a68482731a2e043030818159176c7b97a46f23978d1746; 4.956400 bits/byte
- MANIFEST.json: 66266 B; 95747687754fffa4ce9486588a5ec4a6616ae321b26e3679608d5c6ac68b8129; 4.125611 bits/byte
- SHA256SUMS: 1375 B; 9dae9e68c0047f26d6dff4ac249861d3427bd5629b58258108c81eaf6b2eef25; 4.702934 bits/byte
- code_train.bin: 8395495 B; 0646b0646323787f78e27d3c55fbd41252db969f8dede129293440a3fde74d2b; 5.129207 bits/byte
- code_train_offsets.u32: 1040 B; 182925ea92e094236d8441c55d9fa7d6da6a07d27872e69a08234bfe93acbc47; 6.443040 bits/byte
- code_val.bin: 110977 B; fe54aca0283533e88876c673889f00c655cb3de0091fa5c46b2d5b34e7ba27bb; 4.883490 bits/byte
- code_val_offsets.u32: 32 B; e07a35289a092dd9704c966e210e0a8955c412159043a60d9f5cd8ab2cc2c09a; 2.875000 bits/byte
- data/train-00000.parquet: 54260 B; aed99f7305a758fda8ca6dbe098a8b83426881d8829c789cd0c06189c92a2a53; 7.817770 bits/byte
- data/train-00001.parquet: 111332 B; c8135d6931a26a488b52637bbca9412537221d29c812eb6a2b30e6a8b6f889c4; 7.945210 bits/byte
- data/train-00002.parquet: 143632 B; dedb4bbc75ba673993a9173e183baefd38bf19d7f0d0e69c200119dfc6e13aa9; 7.960059 bits/byte
- data/train-00003.parquet: 182172 B; 2bab6f0863834f85adbba5adab6686aa2f0d9a6871f519875ffbc018dbb29c05; 7.950574 bits/byte
- data/train-00250.parquet: 30434 B; 7dcaa46b0de1ac998aa2a787d6cbde8b91c4feb42ae75f19be8f4f6f57ee63c4; 6.902216 bits/byte
- stage_lpi239_data.py: 9430 B; db79950df1ab84dee8a79e40091d73a612eb585531aafaba002af13a6c0f8eca; 5.262968 bits/byte
- vis2d_train.f32: 16777216 B; 466e41fbdcb724ceaa5c0864c62963895680fbade99d5e9e2886600937bcf9f1; 7.371793 bits/byte
- vis2d_train_meta.u8: 4096 B; d57777eee1e461154e9bb67649a46abb921e141348484af6653e57795c465e25; 1.000000 bits/byte
- vis2d_val.f32: 2097152 B; c3bca0a437d50a624fc047c0af40efc5155053e7e57124c8824dca890dd372bc; 7.371768 bits/byte
- vis2d_val_meta.u8: 512 B; e20e3ec22877892b7290c285411951a23a7e11953504f78f56279dec8e4842f3; 1.000000 bits/byte

Code: train 259 records, 8395495 bytes; val 7 records, 110977 bytes.
Validation shard 250 has only seven eligible rows and cannot reach 1 MB without duplication.
Source shard 00000-00003 and 00250 are retained; 00004 and 00005 were downloaded speculatively then removed, 776,996 total Parquet bytes downloaded.
Trajectory SHA-256 and serialized record SHA-256 intersections are empty; shared text or task relationships are not excluded.
Offsets: uint32 little-endian byte boundaries, record_count + 1, first 0 and last bin size.
Text: raw UTF-8 records with role headers and literal content/newlines; full serialization and source row indices are in MANIFEST.json.
Visual: IEEE-754 float32 little-endian [tile][patch row * 4 + patch column][pixel row * 8 + pixel column].
Visual tags: one uint8 per tile, 0 easy and 1 hard. Train 4096 tiles, val 512 tiles, separate seeds.
C++20 loaders should decode little-endian values explicitly, validate bounds, and bit_cast float32 bits.
SHA256SUMS covers all files except itself; self-hashes cannot be embedded without recursion.
Attribution, declared CC BY 4.0 and teacher provenance caveat: LICENSE_NOTICE.txt.

# SiliGlimmer public release receipt

- Public model: https://huggingface.co/ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral
- Final commit: `bc6a33f6779120b88b470db73adb62344c4ef730`; visibility `private=False`.
- Upstream `meta-models/Muse-Glimmer-1.5-30B` at `4bc2b4050e6e7ea0d989131dbe55d7eb5b1a72aa`: tokenizer LFS SHA-256 matches staging: `c9dbee66967b58f31a7c27f723c3760da3526ccd0427578e8905b0abb0031c4d`.
- `SHA256SUMS`: 36/36 entries matched; all 17 shard metadata hashes unchanged against Run 4. Non-LFS bytes hashed; LFS integrity checked using Hub metadata, not downloaded shard bytes.
- Anonymous HTTP 200: model page, `README.md`, `SHA256SUMS`, `config.json`; Hub page reports `trackDownloads: true`.
- Live README and SHA256SUMS leak-pattern scan: 0 hits; tokenizer content was not scanned, but its hash matches the public upstream tokenizer. Pattern scans do not prove absence of all secrets.
- Loader example statically checked against public PR head; no independent model load performed.
- Release comment: https://github.com/Moissanite-Labs/siliglimmer/pull/1#issuecomment-7893057402

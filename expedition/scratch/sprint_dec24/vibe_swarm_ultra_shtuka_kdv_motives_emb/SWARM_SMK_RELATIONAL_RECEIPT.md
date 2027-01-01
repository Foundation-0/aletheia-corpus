# Verification receipt
The independent audit passed. Each of four programs produced identical stdout under `-I -B`, `-I -O -B` and `-I -B -W error`, with 0 B stderr and no bytecode cache.
Run `sha256sum -c SHA256SUMS.txt` for all 11 files and `python -I -B replay_smk.py` to reproduce the output hashes.
## SHA-256 of source and text
- `smk_relational_engine.py`  `99c41ee4b261d1c09d55976cf33d82a6f2a9c396f1fb5d336f5c52f1cbb36d98`
- `verify_smk_independent.py`  `571b40ccc624965fe32b18548177088f246be128e5c8e7b8a51d57c143349e1f`
- `RELATIONAL_SMK_SPEC.md`  `2b14a9bb2fe618cb9c59cff9e7e0e00957c5d67db1131275e3aa69d6b0cd9b2f`
- `SWARM_SMK_RELATIONAL_REPORT.md`  `3abddef7a7ce1379e1307f8cafcd31247973bdfda40257e4aae3046560366b2c`
- `SOP27_WHY_PEEL_SMK_RELATIONAL.md`  `688c02a1799ab451dac1b9a854e7916fcb2f94d75ca2c5f3ee51d49f27bfd02f`
- `SMK_ADVERSARIAL_AUDIT.md`  `fd88311cd8431065dd4af7d0630fe7ded44b25c36cff2bfd9135b828541174e6`
## SHA-256 of standard output
- `smk_relational_engine.py`  `3f7d6c142725446c00ef60f2dbad25f4dfb229af81abf74aaa36af0e9ad0d3fe`
- `verify_smk_independent.py`  `fb0885b1ade255425468d66aa73a9b6ebc801430989d3e00773302cb20336727`
- `trace_class_depth.py`  `964f7d29612ad8d03a36ac8ad2eb004fb07d5addc6dfb203d040ef7c3a5dcaae`
- `verify_cyclotomic_depth.py`  `0740255e701f771e1354f018d8697e7532e22969a1ba9dbf3f26cfd74d171111`

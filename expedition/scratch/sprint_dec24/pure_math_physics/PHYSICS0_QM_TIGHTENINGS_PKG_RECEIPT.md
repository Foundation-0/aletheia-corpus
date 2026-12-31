# Quantum magnetism verification package

- Bundle directory `physics0_quantum_magnetism_tightenings/`. Verified on CPython 3.14.8 with `PYTHONDONTWRITEBYTECODE=1`.
- Inventory (9 files) `BUNDLE_RECEIPT.json`, `CERTIFICATES.json`, `MANUSCRIPT.md`, `README.md`, `SHA256SUMS.txt`, `independent_oracle.py`, `mutate_quantum_magnetism.py`, `verify_bundle.py`, `verify_quantum_magnetism.py`.

- Exact checks per run. Primary 6998, independent oracle 6969.
- Both engines rejected 35/35 `semantic_mutants` on mathematical grounds and refused 13/13 `certificate_mutants`.
- Crash controls 6/6 in each engine, with `crash_as_kill=0`.
- Direct runtimes in seconds for primary, oracle and mutations, respectively. 5.811, 8.112, 10.181, total 24.104.

- `verify_bundle.py --write` exited 0 in 51.353 s.
- Master `--check` under `-I -B`, `-I -O -B` and `-I -B -W error` exited 0 in 41.687, 42.500, 41.713 s, respectively.
- All three runs had byte-identical stdout, empty stderr and zero file, mtime or SHA changes.
- Master stdout SHA-256 `8455e01dedd49db4ac36fb1aafe612973a7e5c6a479540c34b8a567939987958`.

- The `0444/0555` copy passed via relative `--root` in 38.067 s and was removed after restoring owner write permissions. The symlinked root was refused.
- The runner refused a temporary directory inside the root, CRLF manifest bytes, unlisted files and directories, a dangling symlink, and eight inexact Python syntax or API probes.

- apros gate `0/0` for README and manuscript. `sha256sum -c SHA256SUMS.txt` passed for 8/8 entries. `PYCACHE=0`.

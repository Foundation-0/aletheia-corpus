# Double-cover verification receipt

- Inventory (9 files) `README.md`, `MANUSCRIPT.md`, `verify_ore_strong.py`, `independent_oracle.py`, `mutate_ore_strong.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`.
- Both verifiers covered 597 normalized matrices (87 at rank at most one, 510 at rank at least two), eight structured examples, and a switched non-bipartite lift of the five-cycle.

- Primary mathematics 96,733 checks. Independent mathematics 178,591 checks. Independent certificate verification 52,614 checks.
- Each verifier checked 2,161 colourings and 42,290 same-colour pairs, including the switching and validator controls.
- `semantic_mutants=34` paired source mutations rejected mathematically by both verifiers. `certificate_mutants=10` tamper cases refused by both.

- Six exception classes, 12 injections, `crash_as_kill=0`. The exactness scan rejected all 13 built-in controls and five source injections across the four Python files.
- `--write` exited zero. `--check` under `-I -B`, `-I -O -B`, and `-I -B -W error` exited zero with identical stdout, empty stderr, and unchanged file bytes, SHA-256, mtimes and ctimes.

- Master check stdout SHA-256 `f3c3accf76eabf0f6fcdde999463fb615c40aa000ec8e95221bb7372a5a428dd`.
- Internal replay stdout SHA-256 `d76f809c3678ea93e3dc4bbbf060af733b82af86ce1fa319825a9acdad35f502`.
- Default and relative-root checks passed on a copy with directories at `0555` and files at `0444`. The copy was removed after verification. Symlinked roots and ancestors and an in-root `TMPDIR` were refused.

- CRLF manifest and payload tampering, unlisted files and directories, and listed and unlisted dangling symlinks were refused.
- `sha256sum -c SHA256SUMS.txt` passed for all eight listed files. Apros reported 0 failures and 0 warnings. `PYCACHE=0`.

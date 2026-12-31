# Witt carry audit repair

- P0.1 `MANUSCRIPT.md:11`, `README.md:5`, `verify_witt_carry.py:4` define the quotient class and distinguish the differential image.
- P0.2 `MANUSCRIPT.md:52`, `MANUSCRIPT.md:113`, `verify_witt_carry.py:233`, `independent_checks.py:277` prove and check global fullness using the same zero-factor tuple.
- P0.3 `verify_witt_carry.py:233`, `verify_witt_carry.py:656`, `run_r4.py:198` bind the certificate to recomputed witness data.
- P0.4 `MANUSCRIPT.md:117`, `MANUSCRIPT.md:125`, `MANUSCRIPT.md:158`, `MANUSCRIPT.md:181` give universal pencil lifting, descent and the finite replay scope.
- P1.1 `MANUSCRIPT.md:39`, `verify_witt_carry.py:193`, `independent_checks.py:178` use canonical binary lifts for weight 90.
- P1.2 `MANUSCRIPT.md:95`, `verify_witt_carry.py:449`, `independent_checks.py:348` prove codimension one for all odd primes and replay six.
- P1.3 `independent_checks.py:2`, `independent_checks.py:73`, `independent_checks.py:348`, `independent_checks.py:465`, `MANUSCRIPT.md:233` document and implement the independent methods.
- P1.4 `verify_witt_carry.py:561`, `verify_witt_carry.py:583`, `independent_checks.py:392`, `independent_checks.py:480` enforce exact internal counts and inconsistent lift controls.
- P1.5 `mutate_witt_carry.py:21`, `mutate_witt_carry.py:65` test computation and tally prose separately.
- P1.6 `verify_witt_carry.py:21`, `mutate_witt_carry.py:73`, `mutate_witt_carry.py:96`, `mutate_witt_carry.py:140` enforce expected IDs, propagated modes and crash rejection.
- P1.7 `verify_witt_carry.py:666`, `mutate_witt_carry.py:73`, `run_r4.py:183` keep verification read-only and compare the full snapshot.
- P1.8 `run_r4.py:94`, `run_r4.py:155`, `run_r4.py:212`, `SHA256SUMS.txt:2` enforce the canonical inventory and complete receipt.
- P2.1 `MANUSCRIPT.md:28` gives three incident normals per binary point.
- P2.2 `MANUSCRIPT.md:227` states the minimum length for a nonzero local carry class.
- P2.3 `independent_checks.py:73` returns sparse echelon rows and names them accordingly.
- P2.4 `run_r4.py:54`, `run_r4.py:78`, `run_r4.py:207` check bytecode and source hygiene and print relative artifact names.
- P2.5 `README.md:11`, `README.md:49` put verification first and give a maintainer regeneration command.

- R4 WRITE PASS and R4 CHECK PASS in all three modes. Each exited 0 with empty stderr. Full bundle inventory, nanosecond mtimes and SHA-256 digests stayed fixed across checks.
- Check stdout was byte-identical under `-I -B`, `-I -O -B` and `-I -B -W error`. SHA-256 `412bffee42e53b8fccf97d8080a14c23962c8e381288f87864d4ddaece6f2b72`.
- The primary, independent and mutation replays each matched across three modes, with 7,689, 858 and 768 stdout bytes respectively and empty stderr.
- Finite coverage was 139 disconnected patterns with 132 pair and 52 triple supports, and 2,048 pencils with 36,480 equations, 984 nonzero carry bits and 487 pencils needing correction.
- Mutations had 14 semantic kills and 2 prose kills out of 16, with 10 classifier controls, 0 crash-as-kill, 0 survivors, 0 skipped and 0 unexpected errors.
- `SHA256SUMS.txt` checked 8/8 files. Manifest SHA-256 `41e265365d256af5ee03ccd8c992b4098292025ce35af553cc9127c73a8f3640`.
- Strict apros with duplicate checks reported 0 failures and 0 warnings. `PYCACHE=0`.
- A read-only copy passed. Unlisted files, duplicate entries, malformed digests, and modified receipts or certificates with regenerated manifests were rejected.

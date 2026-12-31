# Jung-Lew package receipt

The [sealed bundle](junglew_d16_rigidity_upgrade/README.md) verifies generic rigidity through dimension 16. The [study report](junglew_d16_rigidity_upgrade/STUDY_REPORT.md) proves the criterion for at most three parts in every dimension.

- The primary verifier and independent oracle agree in all 15 reduced dimensions. At dimension 16, 49,686,252,284 window partitions pass Maxwell, 13,734 fail the pair test, and 432 further tuples fail the triple or star test.

- The mutation suite detected 40 semantic changes. All nine exception controls were classified as crashes, with `crash_as_kill=0`. The gate passed 30 refusal tests.

- `run_r4.py --write` passed. All three Python modes for `--check` produced byte-identical stdout and empty stderr.

- The check passed on a non-writable copy with file mode 0444 and directory mode 0555. File modes, mtimes and hashes matched before and after all checks. The copy was removed.

- All eight manifest entries passed `sha256sum -c`. Python cache count was zero. The strict prose gate returned zero failures and zero warnings.

- Manifest SHA-256 `431c9c29c5ff8f8bde3096d077fadc6c4ba69a00ded6cff893428bc6dd494fc0`.

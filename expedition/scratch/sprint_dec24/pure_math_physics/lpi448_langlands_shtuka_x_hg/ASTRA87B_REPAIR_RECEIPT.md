# Repair receipt

- P1-1. MANUSCRIPT.md:196-217,235 and STUDY_REPORT.md:38-40 credit Hajdu and Tijdeman for the N0 kernel and width. N1_prov covers symmetry, threshold rank and tensor calibration. Templates in verify_langlands_hg.py:717-738,800-802 and pins in independent_checks.py:550.
- P2-1. MANUSCRIPT.md:49 specifies matrix units inside the diagonal blocks.
- P2-2. verify_langlands_hg.py:38-54,229-249,285-304 and independent_checks.py:159-203,295-317 check ranks 29, 28 for all 29 deletions and 19 with fixed pair. Three representative facets have linear rank 26 and trace-one affine dimension 25.
- STUDY_REPORT.md:44-50, langlands_hg_certificates.json:470-486 and R4_RECEIPT.json:6-24 separate 55 computed results from 11 inputs or proof-backed constants.
- P2-3. MANUSCRIPT.md:121 and STUDY_REPORT.md:13,54 bind four probes to counts 0 and 140 and explain external digest publication. See verify_langlands_hg.py:345-352,487-488 and independent_checks.py:372-374,543-550,565-569. Both rejected changes to five or 141 even with updated document hashes.
- P2-4. mutate_langlands_hg.py:79-88,104-149, run_r4.py:172-180, STUDY_REPORT.md:52 and R4_RECEIPT.json:53-63 record 108/108 killed. Observed survivors, misattributed and exception_only were all zero.
- json_value_mutants = 66, prose_mutants = 26, math_code_mutants = 16. The latter two comprise the 42 fresh_write_refusal_probes.
- P2-5. MANUSCRIPT.md:233-244 and STUDY_REPORT.md:34-36 give public references and self-contained scope.
- P2-6. mutate_langlands_hg.py:125 uses system temporary directories. run_r4.py:188-191 limits publication to write mode. See STUDY_REPORT.md:56.

Both --write and direct --check with --jobs 2 exited 0. All eight checksums passed. No bytecode was found.
A nine-file copy under /tmp passed chmod -R a-w and run_r4.py --check --jobs 2 as an unprivileged user, exit 0. Paths, modes, inodes, sizes, modification and status times, and hashes were unchanged. All eight checksums passed again. The copy was removed.

SHA256SUMS.txt digest for external publication `db185304f6ec3fb433f7b270c3d610d264e89aff3a04f94ff38e87fdb027edd5`

```
4fbab85e26afcbdcc5a1722cbebf4669607b86a2d0f9bb2dd51b564fdf4d67f9  MANUSCRIPT.md
2aefd98f37a843864895fff18a041e2dbbf79228ff49e6a219420b891cb311c3  R4_RECEIPT.json
d55a73d576431741d1125430099f2fb58e9a1660750fcdfc7f161b53fba3c53b  STUDY_REPORT.md
35f9b14f6aa1ecd329ffc66cb805e1bf871b940572b6a0cdb5458f581805cbec  independent_checks.py
84b3afd02cf22dbfe01b8016937b6ea55f9f80668005172ad38fb5cb77499ec6  langlands_hg_certificates.json
e2a97314e07b4e4a5552ac2397df9b4990b4948434c805ae7caaf7537358904a  mutate_langlands_hg.py
235f6acad7a4c08014f8daee97656c183bc2115b2f482b30024b87e5ba5d4b03  run_r4.py
53812ad00d6072c196035cb3a3a3f22c7a3f5b34e997dea10001563d0de9e55a  verify_langlands_hg.py
```

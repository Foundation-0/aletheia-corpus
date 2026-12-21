# Changes made for publication

This page lists every change made to the files in this folder after the join and the two authors finished, and every file left out. The statuses, flags and notes in `PART1_STATUS.tsv` follow the lead's rulings. Neither author's results file was altered in any value.

`<work>` stands for the folder the authors worked in on the check machine.

## Files that were changed

| File | What changed | SHA-256 before | SHA-256 after |
|---|---|---|---|
| `PART1_STATUS.tsv` | Statuses changed: A28 (lead's ruling on the material rule), A02, A09, A03 and A18 to REPRODUCED with their flags (lead's convention that the table is applied by its letter), A48 to RULE_DEPENDENT, B04 to NOT_TESTABLE. Reasons of A28, A48 and B04 replaced. Flag text added to A09 and A10 to A14. A35 B value +7.45% changed to +7.4%. Notes of B05, B06, B09 and B10 corrected (B06 on g5 and one unit in the last place, and B05, B09 and B10 on the reconstruction convention). One column, `note`, added at the end. No other cell changed. | `98d596f67c906581becc27c401dbac8c71e638a6941a5fbc942d7eeb2ddb4bb1` | `576bcd6906ad7486d5e7c2b49aa6380eee982fe04239136855165de949802243` |
| `COUNT_TABLE.tsv` | Recomputed from the status table after the changes above. | `6ce771e2aca4462ed1fb5e6a0d0fdbfda97a81e4028ab61225b8c236894bcc0a` | `96261c83bae362316fcf9bd585efb407e4a1777f76aa0fc5081bf006cd4d1b09` |
| `MATERIAL_RULE.md` | Status note added at the top, giving the ruling and the A48 consequence. Punctuation: semicolons replaced by periods, long lines broken. Meaning unchanged. | `3127712b4aee3deef85ee1d179c10ca145b6bccd4e9b77900426da8d7f81970c` | `d8812964b65c5df6c5c99ed8529a9083fb0748726ad0fc592d9f1f1d544605b0` |
| `MISMATCH_NOTES.md` | Correction of a count: 13 of 16 compared agents changed to 13 of 17, from the A04 row of `PART1_STATUS.tsv` and `RESULTS_A.tsv`. Correction of a figure: A35 M-B +7.5% changed to +7.4% (1,140 over 1,061 is +7.446%), as the independent check found. Status note added at the top about B04. Punctuation: semicolons replaced by periods, long lines broken, `@verifier` handles put in backticks. | `65435d2c56d91e8fd87726d5efe79496e7eb2add68c694646acdde106579a84e` | `fc2dba0b16ab462aa4c039e2b544a01d026da66e75006db3434cb946de33add0` |
| `DISAGREEMENTS.md` | The join worker's sentence that a row set, end rule or marker found after seeing the number is not accepted for REPRODUCED was deleted, because it contradicts the lead's convention. Status note added at the top. Punctuation: semicolons replaced by periods, long lines broken. | `637bed0b5e7f78fd96d0094b5faea50a255556394c09feda0d592ef7c5e7cbf0` | `7b2d611c21d3f77691ebf112fc4eae129930d541409fa5afd8d3f1c712c78425` |
| `AMBIGUITIES.md` | Punctuation only: semicolons replaced by periods, long lines broken. | `5ad8b7eab0258c15815c2463ae26bf446460612aa31f2443c22ce62708cfe1b4` | `1fde4cd34adcd1d2ac46484c3e8d329828205cba063653562fb9c15b803229fe` |
| `ORDER_OF_WORK.md` | Punctuation only: semicolons replaced by periods. | `acee797f796090e83abd8a3fed9d1a23913e5df8393d7a0acbb86560009fe145` | `c14f13c214ff1932b33246a3670da057f30860d51f0e7c6c23dfdbfd363840d3` |
| `author_A/RUNLOG_A.md` | The interpreter path was rewritten to `python3.12` (1 place). | `970cb4cc1ccf4f995ca487a3a9fa2f5f6258c60b65dd5125d02b262d126560dc` | `7b0f47341084fe1ee4c9a1c994128c022eac56f777a16779ccc2dc3002b8d3ed` |
| `author_A/sbx.sh` | The run folder prefix was rewritten to `<work>` (1 place) and the interpreter path to `python3.12` (1 place). | `0d103bdca33985e1881e9a3ccb34a3cab176d7e101e759ee18f9a3138ef3030a` | `7d07fccfd92b20e56a6f8352258ceabd5f34e9a6712fda9675e9413302b59e8f` |
| `author_B/RUNLOG_B.md` | The interpreter path was rewritten to `python3.12` (1 place). A bare system temp path was reworded to "no use of the system temp folder" (1 place). | `51cd7255c964ba6471013d87a5a918f7b38efe91020c21703586416e917ec35a` | `e8f16d3972a28caf0528ea1fb131771202d945c5670ce0b382a5ccb503e68d9d` |
| `author_B/parity_B.sh` | The run folder prefix was rewritten to `<work>` (1 place). | `d87975323779fb00205dd3938833c56c8971758fd910ad4f33fedf3a9d4f8c01` | `25393317f38cb3d36a41ea145031741e174567ee83db917639d96013fb8f2867` |
| `author_B/sb_B.sh` | The run folder prefix was rewritten to `<work>` (1 place) and the interpreter path to `python3.12` (1 place). | `1a8c96554d9c29d88af6575ae78c3b6ac7e972631131db864a88f60860061889` | `c81c71415415607adbb50a937bf8909889e42e030af9d1db60954bfc1339422e` |

The three scripts above (`sbx.sh`, `sb_B.sh`, `parity_B.sh`) are listed in the authors' hash files with their hashes from before the change. Their published copies therefore do not match the hash files. The "before" hashes in the table are the ones in those files. To run them, set `<work>` back to the folder in use and `python3.12` to a Python 3.12 interpreter.

`author_B/part1_B_v2.py.keep` and the three output JSONs `author_B/outputs/out_part1_B_v2.json`, `author_A/outputs/out_records_m1.json` and `author_A/outputs/out_rows_final.json` were first left out and then added back, unaltered. The `.keep` file holds no local path, so it needed no cleaning.

Its hash is the one in the second block of `HASHES_B.txt` (f785c8b8013616e4fe10e3852f66ba3b9039751e74059eab94562ddd291e7023, before and after).

A script check found that the three JSONs hold row ids, line numbers, timestamps, counts and the ledger's column header line only. No cell text from the ledger beyond ids.

All other files are byte for byte what the authors and the joiner wrote, including both hash files, both results files, both definitions files and all other code.

## Files left out

| What | Why |
|---|---|
| Both authors' copies of the record (`corpus/`) | They are copies of the record. |
| Both authors' `tmp` folders, and `parity/` in author B's folder | Scratch and bulky output. The parity outputs are the per-mode copies of outputs that are kept once. |
| Author A's `e4_*`, `o4_*` and `err_*` files | Per-mode copies of outputs and error streams. |
| Author A's `out_math_m2` to `m4`, `out_records_m2` to `m4`, `out_trans_m1`, `out_report_rows_m1` | Byte-identical copies of files that are kept. Math outputs share the hash prefix 1cf67ee0ee9e, record outputs 4216d63091dc, transcript outputs 15d28289d033, report-row outputs d10401f7b930. |
| Author A's `out_records_IB.json`, `out_records_IOB.json`, `out_records_IBWerror.json`, and `err_IB*.txt` | Empty files made by a shell slip, which A's run log reports. |
| Author B's `out_part1_B_v1_buggy_parse.json`, `err*.txt` | The first, buggy output of version 1 (hash prefix c362c687da8d9b0a, equal to `out_part1_B.json`), and empty error files. |
| `out_tables_B.json` and `tx_probe_out_B.json` (author B) | Lists of record file names, label counts and structure counts from the transcripts. The values that matter are in `RESULTS_B.tsv`. |
| The joiner's `j_*.py`, `*.bak`, `coord_variant*` files and `make_status.py`, `sbx.sh`, `tmp` | Working scripts and backups of the join. The join's findings are in the four join pages. They can be added on request. |

## Hygiene scan

Run on this folder by `scan.py` before the hash list was made. The scan looks for local paths, email addresses, personal names, tokens or keys, names of private repositories and record folders. The counts are in the report that came with this package.

Ledger ids, file names and the repository reference that appear in results, definitions and scripts come from the record. They were left unaltered on purpose.

The places where such identifiers occur include:

- Ledger row ids and file names that the reports cite, inside `RESULTS_B.tsv` and `TYPED_RECOUNT_B.tsv` (A15 and the churn row), `tables_B.py` and `ra_report_rows.py`.
- The pattern `Foundation-0/aletheia# ?1` in `DEFINITIONS_A.md` and `AMBIGUITIES.md`. It is the text author A matched at the start of polling task logs.
- The file path of the graph file, which the plan itself names in section 4.5, in four scripts.

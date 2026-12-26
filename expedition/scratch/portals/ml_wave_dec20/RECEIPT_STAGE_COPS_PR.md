# Lean 112 declaration coverage receipt

HEAD: 8b21e95cde7b0a70f9669656f4eb539a26409c3c
Branch: fix/lean-112-declaration-coverage
Changed files: src/cops_local_reads.py, native/text.inc, tests/test_native_text.py
Build: make -B all passed without warnings.
CopsonInequality: before 18; after 28; Python and C17 full output byte-identical.
CopSOSConvex: before 43; after 91; Python and C17 full output byte-identical.
The long-file terminal previews differ in generated spill-file names and truncation offsets.
Targeted modules: test_bulk_reads, test_read_shortcuts, test_native_text, test_native_search_reads, test_codes.
python3 -I -B: 41 passed.
python3 -I -O -B: 41 passed.
python3 -I -B -W error: 41 passed.
No bare asserts in src; diff contains none of the prohibited IDs or paths.

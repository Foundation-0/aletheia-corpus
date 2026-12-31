# Exact verification receipt
CPython 3.14.8 · `verify_local11d_welch_sic_butson.py`
Verifier SHA-256 `889eda68421f35971c8baf2ae93dc67f14c2589860786989bb5d61e9e21adcc3`
Report SHA-256 `eabf9573603b4b32797b6b35cd2325b9fbef70d54685f5d6ac612769752e3d9d`
- `python3 -I -B verify_local11d_welch_sic_butson.py` · exit 0 · PASS · stderr 0 B
- `python3 -I -O -B verify_local11d_welch_sic_butson.py` · exit 0 · PASS · stderr 0 B
- `python3 -I -B -W error verify_local11d_welch_sic_butson.py` · exit 0 · PASS · stderr 0 B
All three stdout streams are byte-identical (1174 B each).
Stdout SHA-256 `d23b0dd3a5b97702ffc5627ab6ab66cdc817d6cf248a99a0bbd5b24a6de4d180`
AST audit passed. The report embeds the tested script byte for byte.

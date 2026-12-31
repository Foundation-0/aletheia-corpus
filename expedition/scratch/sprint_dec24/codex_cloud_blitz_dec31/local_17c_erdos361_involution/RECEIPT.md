# Exact verification receipt

Python 3.14.8 ran `verify_local17c_erdos361.py` with each command prefix below.

- `python3 -I -B`
- `python3 -I -O -B`
- `python3 -I -B -W error`

All exited 0 with PASS, 0 B stderr and identical 14107 B stdout verified by cmp.
The common stdout SHA-256 is `c49ee779d18cee3932e3669d6978ed2b5989ea24ad632fb7204cd3a6b58aa9bb`.

# Local 7C verification
Python 3.14.8 ran `verify_local7c_conway99_fuglede.py` in all three modes.
Source SHA-256 `f04ef1cc94cff5d9c21b73f68a7f2514476aedd4e4c7318e1bb60bd5a157bbf4`
| Mode | Exit | Stdout SHA-256 | Stderr |
|---|---:|---|---:|
| `-I -B` | 0 | `a8a5766d5caacf62bfc7ce2fd289635c3f74b1b9024cd60a0cdbef95d80184e1` | 0 B |
| `-I -O -B` | 0 | `a8a5766d5caacf62bfc7ce2fd289635c3f74b1b9024cd60a0cdbef95d80184e1` | 0 B |
| `-I -B -W error` | 0 | `a8a5766d5caacf62bfc7ce2fd289635c3f74b1b9024cd60a0cdbef95d80184e1` | 0 B |
Stdout byte-identical at 480 B. PYCACHE=0.
Each run passed 2,233,720 explicit checks, 16,384 masks and 20,515 LP certificates.
Word profiles 38,759. Nine-set choices 352,716. Non-CM survivors 0.
AST audit found zero floats, true divisions, asserts, powers or pow calls.

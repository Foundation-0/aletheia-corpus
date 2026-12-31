# Hodge-Grothendieck R2 audit receipt

| Finding | Fix |
|---|---|
| P1-1 | `MANUSCRIPT.md:68` specifies the rational degree-three moment problem for the excluded spectrum and states the separate realizability question. |
| P1-2 | `MANUSCRIPT.md:297` gives both denominator sets, the numerator primes, and the scope under integral basis changes. |
| P1-3 | `MANUSCRIPT.md:284` and `:304` give the polar seeds, the 27 ordered primitive rows and their scales, and determinants 640 and 64 for the two choices. |
| P1-4 | `MANUSCRIPT.md:249` gives the seven oriented Fano triples, the basis product rules, and the doubling formula. |
| P1-5 | `independent_checks.py:892` reserves semantic refusals for verification failures. The missing-certificate control yields a crash and `crash_as_kill=0`. The 57 probes yielded 21 semantic kills and 36 expected refusals, with 3 crash controls tested separately. |
| P1-6 | `mutate_hg_r4.py:260` sends generator output in a certificate copy to the independent checker and uses its verdict. |
| P2-1 | `run_r4.py:229` checks manifest and receipt bytes. Both CRLF probes refuse. |
| P2-2 | `run_r4.py:314` and `mutate_hg_r4.py:217` resolve scratch parents before any temporary writes. Both refused a symlink into the bundle. |
| P2-3 | `README.md:16` lists Python 3.11+ and POSIX directory locking with `fcntl.flock`. |
| P2-4 | `run_r4.py:297` drops the aggregate mutation deadline. Individual probe children retain 300-second timeouts. |
| P2-5 | `STUDY_REPORT.md:8` identifies stored data, live derivations and the inputs kept in Python source. |
| P2-6 | `verify_hg_r4.py:509` derives Gram inertia from eigenvalue signs. `independent_checks.py:371` uses exact LDL pivots. |
| P2-7 | The manuscript defines the entry bound, graph, Gram sizes, input denominators, regulator, gauge, curve invariants, sign of t, adjoint and trace pairing. Symbols and certificate paths are disambiguated. The study report drops the undefined tallies. |
| P2-8 | `MANUSCRIPT.md:290` cites Coxeter, Part III, section 3.8, pp. 36-37, for completeness and identifies what the orbit computations verify. |
| P2-9 | `run_r4.py:120` scans all four scripts for unsafe powers and inexact APIs. Probes cover builtin and imported aliases, qualified calls and inexact JSON parsing. |

Fresh `--write` and all three `--check` modes (`-I -B`, `-I -O -B`, `-I -B -W error`) exited 0. Check stderr was empty. Shared stdout SHA256 `8137f522e26f8c8204831dfe571c8660a6156929a78178d4edf2a1560901ed32`.
Apros 0/0. `sha256sum -c` passed 9/9. Full relative-root check passed at 0444/0555. Both trees kept file sets, mtimes and SHA256. Copy removed. `PYCACHE=0`.

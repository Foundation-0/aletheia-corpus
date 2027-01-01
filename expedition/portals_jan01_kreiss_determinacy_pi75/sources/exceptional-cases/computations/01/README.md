# Calogero–Moser families and cuspidal points

[Paper 01 (PDF)](../../papers/01-Calogero-Moser.pdf) · [All computations](../README.md)

These calculations accompany Sections 4–6 and 9. The proofs in Sections 7 and 8 use the earlier mathematical conclusions. The program does not decide incidence or normalization by enumerating examples.

## Replay

The replay uses Python 3.12 and NumPy in a temporary directory. Set `KEEP_RUN=1` to retain the new outputs. The supplied tables and logs stay unchanged. Keep assertions enabled. The recorded run used Python 3.12.3 and NumPy 2.4.4 on 64-bit Linux.

```sh
bash replay.sh
```

This command uses the supplied input tables and checks the 39 certificates from GAP3 using a distinct Python implementation. It recomputes the lower-rank wall comparisons, central characters, Adams components, and cuspidal tests. No network connection, GAP, Julia or Magma is needed for this route. A successful run prints `All tests completed.` Timings in the central-character logs may differ.

To regenerate the inputs as well, use an absolute path for each of the following optional variables. Set either one or both. Use [GAP3-jm with CHEVIE at revision 64365f3](https://github.com/jmichel7/gap3-jm/tree/64365f30757f5374c86511b377d7d98eb15c1e02) and the [CHAMP 1.6 database](https://github.com/ulthiel/Champ/releases/download/v1.6/Champ-DB.zip). The full replay uses the Linux GAP executable in this distribution. The GAP version line appears in `runs/versions.log`.

```sh
GAP_DIR=/absolute/path/to/gap3-jm \
CHAMP_DB=/absolute/path/to/Champ-DB.zip \
bash replay.sh
```

The files in `runs/` record the full replay. During a replay from the compact tables only, the database and GAP export logs are retained, while the version line is written for the current Python environment. Raw GAP matrix exports are temporary intermediates. The portable forms are the JSON files and the compressed coefficient tables below.

## Inputs and recorded checks

| Manuscript | Inputs and operations | Results |
|---|---|---|
| Section 4.1, binary groups | The character formulas in `binary/binary.py` generate Euler rows and Adams links. `report.py` writes the generic partition and changed walls. `sharp.py` bounds the degrees. `pencil.py` constructs the quaternion matrices and evaluates the separating determinants modulo 65521. | `binary/chambers.json`, `runs/binary.log`, `runs/pencil.log`. At slope 19 two pairs remain for group 19. At slope 48 none remain. The last slope in the loop has no pairs left to test. |
| Sections 4.1 and 5.3, Hecke comparison and degree bounds | In `rouquier/`, `schur.py` expands the six representative lists of factors from Chlouveraki, Section 6.3. `verify.py` matches the CHAMP character rows and partitions to the binary labels. `compare.py` compares them with the binary calculation. | `rouquier/characters.tsv` and `rouquier/walls.tsv` are regenerated and compared exactly. See `runs/champ-full.log` and `runs/rouquier.log`. Distinct connected labels need not have a direct Adams edge. |
| Section 4.2 | `higher/checkold.py` parses the CHAMP CM and Rouquier tables, reverses each Rouquier parameter segment and checks refinement. `higher/oldad.py` recovers exterior powers and computes Adams edges from character rows modulo 65521. | `runs/champ-families.log` and `runs/champ-adams.log`. The latter repeats the partition check on import. The totals are 18 generic comparisons, 652 distinct wall comparisons within their groups, and 1328 nonsingleton CM parts. |
| Section 4.3 | `higher/higher.g` extracts ordinary characters and factored Schur elements from CHEVIE before forming any components. `higher/certificates.py` checks the exported inputs, every edge in the forests, and the specialized Schur partitions. | `higher/G29.data` through `higher/G37.data` supply coefficients and `.out` supplies certificates. See `runs/summary.log` and `runs/certificates.log`. All 39 comparisons pass. |
| Section 4.4 | `higher/extract_high.g` and `export_high.py` generate the four matrix tables `higher/g*.json`. `higher/moments.py` uses `g32/trunc.py` for polynomial interpolation. The corresponding pair for group 32 is `g32/extract.g` and `export_data.py`. `g32/walls.py` recomputes the two parameter comparison. | `runs/export*.log`, `runs/z*.log`, `higher/z*.txt`, `g32/G32walls.json`, `runs/walls.log`. The four final counts are 15, 28, 19, 40. Group 32 has 79 generic components and 30 changed walls among 204 Euler walls. |
| Section 5.2 | In `coxeter/`, `inspect_e.py` and `check_links.py` read the supplied Chevie.jl data. `adams.py` constructs components and signed trees. `moments.py` computes class coefficients and central characters. `check_links.py` also checks fake degrees, Schur groupings and alternative connections. | `runs/adams.log`, `runs/moments.log`, `runs/check_links.log`. The final counts for H4, E6, E7 and E8 are 13, 17, 35 and 46. |
| Section 6 | `coxeter/verify_f4.py` checks the three zero-Euler trees, possibly with different spanning edges. `audit_f4.py` computes restriction matrices, a-values and truncated induction. `audit_e8.py` uses a Euclidean root realization and a separate divided-difference calculation for the two zero families. | `runs/verify_f4.log`, `runs/audit_f4.log` and `runs/audit_e8.log`. All 41 F4 parameter pieces pass. The E8 scalar values on the degree 70 and degree 2100 rows are 0 and 290304. |

## Formats and scope

* `tables.zip` contains the 68 original CHAMP database members read by these calculations. `select_champ.py` checks the full archive digest `218e2b77127f8a6427f1994c300b40a055a6f5abe60e47c213e4cba7b74a4eda` before selecting the members. `runs/champ.log` gives the SHA-256 digests of the individual uncompressed members, checked by `rouquier/verify.py`. The CHAMP distribution credits Ulrich Thiel and uses the GNU GPLv3. See `LICENSE-CHAMP.txt`.
* The six table files in `coxeter/` come from [Chevie.jl at revision feca073](https://github.com/jmichel7/Chevie.jl/tree/feca07398060b946c82b61a72ee16755ce605a7f/src/tbl). They are read as text. The original license is in `coxeter/LICENSE-Chevie.txt`. Only the H4, F4 and E-series tables are needed by the programs. The H3 table also allows comparison with the hand calculation.
* In the GAP exports, remove a backslash followed by a newline before parsing as JSON. The arrays in each `.data` file give the cyclotomic conductor, coefficient vectors, class sizes, exterior-character indices, reflection columns including the identity, the ordinary character matrix, and the Schur data. Each matrix entry indexes the coefficient vectors, which are ordered by increasing powers of the chosen primitive root. Each Schur row consists of a leading exponent vector, a coefficient index, and a list of factors. Each factor gives an exponent vector, a degree and the index of its value at one. Exponents are numerator–denominator pairs.
* Each `.out` record gives the normal, a representative, the Adams components, the Schur partition and a spanning forest. A zero normal denotes the generic stratum. An edge gives the two one-based endpoints, degree and signed multiplicity. The Python check uses exact cyclotomic norms for units and the prime 65521 for signed multiplicities. Their absolute values are bounded by the rank. In the group 32 matrix calculation `g32-test.json` is used to compare 31 outputs after constructing the Adams partitions. Its partitions do not determine the central characters.
* The second implementations share input tables or root conventions where stated. Passing the tests checks the deductions from these inputs. It does not rederive the character tables, prove the symmetrising trace theorem, or replace the mathematical arguments for arbitrary parameters.

## Reproducing the determinant specializations

The full replay used the GAP3 library dated 7 January 2024, as recorded in `runs/versions.log`. In Section 4.1 the image of the primitive sixtieth root is the first element of order 60 among the powers `a^(65520/60) mod 65521` for increasing integers `a` starting at 2. For each group and slope `t`, `binary/pencil.py` initializes the Python random generator with seed `5 + t`. For each wall with pairs still to separate, it samples the coordinates in the field and solves the wall equation for the first coordinate with nonzero coefficient. The two pairs left at `t = 19` lie on one wall of group 19. Both are separated at `t = 48`, so no pair requires the final slope 351.

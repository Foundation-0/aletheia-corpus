VERDICT: FAIL | P0:2 | P1:10 | P2:11

## Method and execution limits

- **Static audit only.** I had file read and search tools but no local shell, so I ran none of the scripts. I did not use a remote sandbox, because that would have published the bundle.
- **Not verified:** the SHA-256 values against actual bytes, the live `--check` result, the 57-mutant run, and behaviour on a real `0444/0555` tree. What I say about those comes from tracing the code.
- **What I did:** I read all ten files in full and re-derived by hand every claim the bundle gives enough data to check. The digests agree across the receipt, the manifest and the certificates.

**Mathematics I confirmed by hand**

- **Vector 1:**
  - `5550/123` gives a bound of 45 with remainder 15, and `d >= 30` follows.
  - `tr(S^3) = 6C(n,3) - 12T^-`, which is 2 mod 4 when n is 3 mod 4.
  - Both spectra check out: 20490 with `T^- = 32055`, and 20475 = 3 mod 4.
  - The sphere-vs-cube lemma, the `q_ij` parity equivalence, and both Gram determinant tables with their counts are correct.
- **Vector 2:**
  - All three rank-2 countermodels satisfy their stated identities.
  - Frozen-datum minimality under the (max-entry, |det|) ordering holds.
  - The 389 invariants are correct.
- **Vector 3:**
  - The facet formula `3f(P)^2` is correct. The dual cone is `{α >= 0, z_i in (α_j+α_k)P°}`, and its extreme rays have α equal to a unit vector.
  - The three facet counts and the incidence total `168480 = 240*702` are correct.
  - `3^26`, `2^48`, the odd-skew parity argument and the Hessian ranks 10/18/27 are correct.

**Hygiene that holds by inspection**

- There are no bare `assert`s, floating-point tolerances, non-ASCII characters or literal host paths.
- `--check` writes only to the system temp directory.
- It refuses `{}`, `null` or tampered certificates (`run_r4.py:454`), and malformed or tampered receipts (`run_r4.py:466-485`, `498-500`).
- There is no default mode. Running without `--write` or `--check` is an argparse error that writes nothing.
- The manifest covers all nine files other than itself.

## P0

**P0-1. The central claim, that every headline numeral is bound to a live recomputation, is false.**

- **Where claimed:** `README.md:4-6`, `MANUSCRIPT.md:25-27`, `MANUSCRIPT.md:317-321`.
- **What the code does:** most Vector 3 and Target 2C results are typed-in constants (`verify_hg_r4.py:75-98`). The "independent" verifier compares them with a second typed copy (`independent_checks.py:74-96`, `452-499`).
- **Never constructed anywhere in the bundle:**
  - the 240 units and the 57600 products
  - the 723 rays
  - the polar vertices and the 27 normals with determinant 640
  - φ, ψ and the slopes
  - the corank-1 form and the 56-dimensional ω
  - the Hessians
  - the two-flag tables and every PolPos threshold
  - the 343-case Sylvester sweep
  - the 2A gauge "kill instance"
- **How the "matches" work:** `corank_det_matches` only checks that `3**26` equals a typed literal (`verify_hg_r4.py:571`, `589`). `q8_slopes` is `-4` times a typed list (line 574).
- **Counterexample 1:** set `V3_HESSIAN` (`verify_hg_r4.py:93`) and `HESSIAN` (`independent_checks.py:92`) to `[1, 2, 3]`, delete the generated artifacts and re-seal. No template or computation touches the Hessian. Every gate should pass while `MANUSCRIPT.md:232` still says 10, 18, 27.
- **Counterexample 2:** `w4_both = 999` in both files also passes. Nothing checks it against the window `[10, 69]`, although `STUDY_REPORT.md:63-64` says such relations "are verified live".
- **Disclosure does not cure it:** `STUDY_REPORT.md:60-64` admits these are sealed inputs, which directly contradicts the README and manuscript. The source findings are cited only as hashes of files not in the bundle (`verify_hg_r4.py:100-103`).
- **471 checks:** this total (`README.md:46`, `MANUSCRIPT.md:326-328`) is the sum of four typed integers. It cannot be reproduced here.
- **Repair:** construct these objects in both programs, or relabel them "externally asserted, not verified here" and remove "PROVED" and "every headline numeral".

**P0-2. The unified thesis is contradicted by the manuscript's own sphere-vs-cube result.**

- **The claim:** `MANUSCRIPT.md:246-248` says the relaxation `Tr(S'^2)=5550` with entries in [-1,1] "is blind to the mod-4 residue layers".
- **The contradiction:** `MANUSCRIPT.md:77-84` proves those same constraints force every `|S'_ij| = 1`.
  - For symmetric S', the feasible set is exactly the set of real Seidel matrices.
  - All of them satisfy the Tier 2 mod-4 law, so this relaxation is exact, not blind.
- **No replacement witness:** the only evidence that could support SDP blindness is the moment-matrix witness, which is explicitly open (`MANUSCRIPT.md:86-88`).
- **Overclaims that depend on it:** the title, "It cannot" (`MANUSCRIPT.md:11`), the general conclusion (`257-259`), and the README status "PROVED (1A/1B partial)" (`README.md:42`), where both named targets are partial.
- **Also wrong:** `MANUSCRIPT.md:248` says only the Tier 3 oracle sees the mod-4 layers. Tier 2 is itself a mod-4 test computed from the spectrum.
- **Repair:** delete the Vector 1 blindness claim, restate the thesis as a conjecture or motivation, and mark Vector 1 PARTIAL.

## P1

**P1-1. "Falls only to Tier 3" is unproved, and the Tier 3 congruence excludes no spectrum by itself** (`MANUSCRIPT.md:64-71`).

- Switching vertex i replaces `q_ij` by `73 - q_ij`, which flips its parity. The condition is therefore not switching-invariant, while the spectrum is.
- For odd n, every switching class contains an Eulerian graph, with `S = J - I - 2A` and all degrees even. Then `S^2 = (n-2)J + I (mod 4)`, so `M = 3J (mod 4)` holds automatically.
- Any Seidel matrix with the passing spectrum would therefore have a cospectral representative satisfying Tier 3.
- "Global subset margin 630" is never defined. It is just twice the sum of the positive eigenvalues (`verify_hg_r4.py:315-319`), so every spectrum with trace zero, multiplicity 45 at -7 and all other eigenvalues positive gives 630.
- **Repair:** state that the spectrum passes Tiers 1 and 2 and its realizability is undecided here, or supply a real refutation.

**P1-2. The unframed trivialization in Target 2A is ill-posed, and false in the reading the text suggests** (`MANUSCRIPT.md:118-121`).

- The manuscript defines [c] as a class modulo `(σ-1)R`. The natural object is the semilinear map `F = [[1,c],[0,1]]σ`.
- Under `P = diag(1,-i)`, F becomes `[[1,i],[0,-1]]σ`. The lower-right entry is now -1, so the relevant coboundaries are `(σ+1)R`, and `i` is not one of them.
- Invariant check over F_9: `F` with c = 1 has 3 fixed vectors, while c = 0 and c = i each have 9. These objects are not isomorphic.
- The weaker conclusion survives. The σ-fixed unit gauge identifies c = 1 with c = 2, so [c] is recoverable only up to units.
- If a Hermitian-lattice gauge was intended, the manuscript must say so and explain why Re(c) is still a "cocycle class" there.
- **Repair:** define the object and its isomorphisms, and replace "trivializes" with "recovers [c] only up to units".

**P1-3. The orientation parity in Target 3B is backwards, and the φ refutation is overstated** (`MANUSCRIPT.md:204-212`, `254-259`).

- On Im(O), the map -I reverses orientation, sends φ to -φ and fixes ψ. Passing to the opposite algebra likewise negates φ and preserves the associator 4-form.
- φ is therefore the orientation-odd form and ψ the even one, the reverse of "orientation-odd coassociative 4-form psi".
- `MANUSCRIPT.md:211-212` also says a framed φ reading gives the same slopes (4, 4, -4). So φ does recover the sign once framed.
- What is shown is only that one unframed evaluation has slope 0 on three directions.
- **Repair:** drop "orientation-odd" and limit the refutation to that specific evaluation.

**P1-4. "Unimodular changes do not" introduce prime 5 is false** (`MANUSCRIPT.md:200-202`).

- The stated property is that every coordinate "factors over {2, 3}", which includes numerators.
- `z = (1,1,0,...,0)` is an O-type polar vertex. The unimodular shear `(a,b) -> (a+4b, b)` sends it to `(5,1,0,...)`.
- **Repair:** restrict the statement to denominators, or fix the basis explicitly.

**P1-5. The "zero-shared-code", "copies no helper" and "different algorithms" claims are false.**

- **Where claimed:** `independent_checks.py:12-13`, `STUDY_REPORT.md:12-16`, `README.md:59-61`, `MANUSCRIPT.md:318-320`.
- `sign_matrix` (`independent_checks.py:177-191`) is statement-for-statement the same as `gram_sign_matrix` (`verify_hg_r4.py:230-244`), including variable names.
- Several other parts use the same formulas in the same order:
  - the sign enumeration
  - the rank-2 datum checks
  - the curve block
  - the window widths
  - all of `recompute_v3`, apart from the factorization routine
- Only determinants, factorization, the refuted power sums, the bound division and section splitting really differ.
- There is no import coupling, but common-mode errors are not excluded.
- **Repair:** rewrite the shared parts independently, or claim only "no imports; selected algorithms differ".

**P1-6. A nested crash can be counted as a clean kill while `crash_as_kill` stays 0.**

- `classify` inspects only stderr (`mutate_hg_r4.py:173-178`, called at line 347).
- `run_r4.py` catches the child's traceback and prints it to stdout inside the REFUSE line (`run_r4.py:215-217`, `275-277`).
- **Counterexample:** change the D9 replacement at `mutate_hg_r4.py:104` to `N75 = None`.
  - The verifier dies with a TypeError.
  - The stage is still `independent_checks`, which is the designated one.
  - stderr is empty, so the class is "clean" and all four counters stay 0.
- The current D9 and D10 mutants do not appear to crash. The reported "strictly 0" is still not something the harness can establish.
- The category E controls miss this because they run probes directly, not through the orchestrator.
- **Repair:** emit a structured crash flag from `run_r4.py`, or scan stdout as well.

**P1-7. None of the sixteen "source-logic" mutants mutates logic.**

- All of B1-B16 (`mutate_hg_r4.py:64-81`) edit a typed constant. D3, D4, D8, D9 and D10 do the same.
- Most are caught by a literal comparison with the duplicate constant, not by mathematics.
- No formula, sign, operator, loop bound or comparison is ever changed.
- They are not assertion edits, but `STUDY_REPORT.md:19-20` and `93-94` ("substantive mathematical source-logic") misdescribes them.
- **Repair:** add mutants such as `12` to `6` in the trace law, `6*O*S` to `3*O*S`, a flipped cofactor sign, and a wrong Newton coefficient.

**P1-8. Target 2C and the determinant-640 claim cannot be checked as written.**

- A+, A-, M, PolPos-R1, R2 and `Hdg_1` are never defined (`MANUSCRIPT.md:145-168`). The thresholds 70/524 and 78/704 are therefore not falsifiable.
- "All b >= b*" is an infinite-range statement given with no proof. The "exact Bareiss certificates" cited are not in the bundle.
- "The 27 primitive facet normals" (`MANUSCRIPT.md:196-198`) are 27 unspecified choices out of 1,133,740,800. The determinant 640 depends on that choice.
- **Repair:** include the tables, the background matrix, the definitions, a monotonicity or leading-coefficient proof, and the 27 normals.

**P1-9. The orchestrator does not refuse to overwrite an inconsistent seal, contrary to `STUDY_REPORT.md:230-231`.**

- `--write` compares only the certificates file (`run_r4.py:394-401`). It then overwrites the receipt and manifest unconditionally (`run_r4.py:445`).
- **Counterexample:** edit any README sentence and run `--write` without deleting anything. The certificates are unchanged, so the stale receipt and manifest are silently replaced.
- **Repair:** verify any existing receipt and manifest first, and refuse on mismatch.

**P1-10. `--check` is never mutation-tested, and the documentation says it is.**

- `mutate_hg_r4.py:12-14`, `mutate_hg_r4.py:122-124` and `STUDY_REPORT.md:103-104` say category F requires `--check` to refuse. The code runs `--write` (`mutate_hg_r4.py:375-383`).
- No probe covers a tampered receipt, a `{}` or `null` certificate, a bad manifest, an unlisted file or a read-only tree.
- **Repair:** add `--check` probes for each case and correct the prose.

## P2

1. **Unlisted directories pass.** `run_r4.py:505` tests only regular files, so `extra/evil.txt` or a dangling symlink is accepted. `README.md:68-69` says any unlisted file is rejected.
2. **A relative `--root` breaks.** `run_r4.py:245-250` joins the script path to root and also sets `cwd=root`. `--root bundle` therefore looks for `bundle/bundle/verify_hg_r4.py`. Use `os.path.abspath`.
3. **Standalone validation is loose.**
   - `independent_checks.py:572-642` raises a traceback on `{}` or `null`.
   - It accepts `45.0` for 45 and `1` for `true`.
   - `--check` never validates the receipt's `parity`, `hygiene`, `independent_checks` or `adversary_check_totals` fields semantically (`run_r4.py:465-485`).
4. **`--write` has gaps.** `README.md` is missing from the required-file list (`run_r4.py:386`), so its absence crashes the run after the certificates are committed. `--write` also never compares counts with the report block, so it can produce a seal that `--check` rejects.
5. **Residual internal identifiers.**
   - Trivially decodable project prefixes, a study name and vendor names sit in character codes at `run_r4.py:75-113` and `mutate_hg_r4.py:126-133`.
   - "Rev3 frozen findings" is at `verify_hg_r4.py:100`, and an unavailable "brief" and "vector author" are at `MANUSCRIPT.md:296-297`.
   - This conflicts with `STUDY_REPORT.md:235-238`.
6. **The scanners are weaker than described.**
   - Internal tokens have no trailing boundary (`run_r4.py:180`), despite the "word-boundary" wording.
   - Only two host prefixes are checked.
   - The AST scan misses augmented division such as `x /= 2` (`run_r4.py:152`).
7. **The mutation counters are inflated.**
   - `exception_only` and `crash_as_kill` increment together (`mutate_hg_r4.py:416-418`) outside the classifier controls, so they carry little separate information.
   - Every category C kill is guaranteed by a file hash, so a harmless typo fix would also be "killed".
   - The 7 classifier tests are counted among "57 falsification probes" (`README.md:29`, `63`).
8. **Undefined or unused notation.** `t_i` (`MANUSCRIPT.md:53`), `F_PP(z)`, c and β (`101-105`), the direction indexing 6/16/26 (`204`), and the "84 table entries" (`214`).
9. **Imprecise terminology.**
   - "Exact rational curve of conductor 389" (`MANUSCRIPT.md:138`) should be "elliptic curve over Q".
   - The three facet classes are not "slot-permutation orbits" (`189`). They are orbits of `W(E8)^3 ⋊ S3`.
   - The "link to triangle counts" (`97-99`) holds only for the two denominators divisible by 2701. The first is `7^5*29*37`.
10. **References and novelty.**
    - No bracketed reference is cited in the text.
    - Reference [2]'s title and 1946 date look like a conflation of two Coxeter papers. This is from memory and should be checked.
    - Tier 1 is the classical relative bound, and Tier 2 is an elementary identity close to known Seidel characteristic-polynomial congruences. `STUDY_REPORT.md:188-190` lists the hierarchy as N1_prov.
11. **Erratum C is incomplete** (`MANUSCRIPT.md:285-306`).
    - It concedes the frozen module used the wrong norm and that table values change, but gives neither set of values.
    - It also misses the simple explanation: `x1 -> conj(x1)` is a linear isometry carrying one norm to the other. That is why the Hessian ranks agree and the Jordan-product identities fail.

VERDICT=FAIL
Target: feat/vpvnp-3cnf-hc-p-projection-and-bss-wall @ 62ce65fe (author Ahraz Arifuddin <ahraz.arifuddin@gmail.com>, 1 commit over origin/main)
MECHANICAL (all PASS): git status clean; diff = 12 files, all under results/vpvnp-3cnf-hc-projection-bss-wall/; .lake/ and __pycache__ ignored/untracked; `git diff --check` rc=0.
  `lake build --wfail` rc=0 (re-run fresh in a tmp copy: 14 jobs, 0 warnings); leanchecker --fresh rc=0 on all 6 modules.
  #print axioms on 13 key theorems: only subsets of {propext, Classical.choice, Quot.sound}; no sorryAx or custom axiom; no sorry/admit/axiom/native_decide/unsafe/implemented_by/partial.
  Python -I -B / -I -O -B / -I -B -W error: rc=0, identical stdout sha256 prefix 1842afa90a386b64, 0 bare asserts, Fraction/int only.
  README hygiene: no internal IDs, /home/ paths, vendor names or Co-Authored-By; does NOT claim VP!=VNP / P!=NP (README.md:47-49).
BLOCKING DEFECTS (prose overclaims what Lean proves):
 1. README.md:17-18 and README.md:41 say `splitCNF` is proved to bound split-variable occurrences by 3 ("Proved in Lean"). No such theorem exists.
    `isBoundedThreeOccurrence` (VPVNP/Bounded3CNF.lean:194) is never used. `splitBodyAux_bound` (:831) only bounds copy indices. The bound is checked only in Python on 4 instances.
 2. Check 2a, splitting: Lean proves only the forward lift (`splitCNF_eval_lift`, Bounded3CNF.lean:942). The converse is missing (a satisfying assignment of the split formula restricts to one of the input).
    So is weightedPoly(Φ) = weightedPoly(splitCNF Φ). `sumOver_group_collapse` (:480) is proved but never used. The README title and "projection" framing are unsupported.
 3. Check 2b, Hamiltonian projection: no 3-CNF to HC construction is formalized. `hcPolyOn` (HamiltonianProjection.lean:121) sums over a caller-supplied cycle list, not all Hamiltonian cycles.
    The only content is hand-listed K3/K4 identities (:146, :159). README.md:42 partially admits this, but the title (README.md:1) and Result section (README.md:9-11) still claim a projection.
 4. Check 2c, char 2: Char2Preservation.lean has no permanent/determinant and no odd-characteristic statement. It contains only generic ring-hom functoriality (:96-139), F2 truth-table facts (:141-158) and renamed Bounded3CNF lemmas (:160-178).
    The char-2 vs odd-char separation is NOT formalized (Python only, verify_char2).
NON-BLOCKING CAVEATS:
 - Check 2d, BSS: the walls are elementary Rat facts (c·n^3Q+d < (a/2)·n^4Q eventually; n^4Q < n^3P when 4Q<3P; a/3<a) plus `regOpCost` numerals chosen by fiat (BSSTransferWall.lean:12-16).
   No BSS machine/model is formalized; the "BSS"/"transfer" names are labels. Proofs are genuine and README.md:44 hedges them.
 - scripts/verify_vpvnp_bss.py:366-368 `require(... if idx == 0 else True)` counts 3 vacuous checks into TOTAL_CHECKS=176.
 - README.md:36 heading "Law-4 scope table" uses internal-looking jargon; suggest "Scope table".
FIX TO PASS: prove occurrence ≤3 and the converse/weightedPoly equality for splitCNF, or drop those claims. Retitle so the package does not claim an HC projection or a char-2/odd separation it does not formalize.

# WORKING NOTES — shtuka_jugendtraum_bedrock (2026-12-29)

## Source audit (done first)
- `Jugendtraum.txt` footnote 6 = lines 436-439 (verbatim: "Independently, while this course was going on, a proposed
  definition of shtukas over Spec(Z) has appeared, resolving virtually all the questions mentioned above, via very heavy
  use of AI; cf. https://github.com/constantterm/gln. / The relation to the contents of this course is not clear to me.")
  Real place: Remark 9.4 (l.2989), Thm 9.5 (l.3015-3018), D_lambda (l.3020-3026), Isoc_R (l.3033-3040).
- `mit_gln_full_text.txt` (3 lines; one giant line 2) is Sutherland's VERIFICATION-STATUS page. It does NOT contain
  ShtukaCondition, Shtuka0f, jet filtrations, or any tensor-complexity bound. It only names `Results.shtukas_definition`
  (Challenge.lean 37,755, "a conjunction of 3 clauses") and "four modules under GaussianModel".
- The brief's names: there is no `Shtuka0f` anywhere; the 7-field object is `ShtukaOf`
  (Challenge.lean 28665-28682, SHA 7192667d… matches the hash quoted on the MIT page, line 2 of mit text).
  Fields: low, scale, value, frobenius, short, unique, algebra. `unique` is a FIELD (axiom), not a consequence.
- `ShtukaCondition` verbatim: prior fetched `Results/Clauses/Shtukas/Defs.lean` (SHA 2c85f8d2…, 493 lines), l.221-230.
  pos = l.60-67, c = l.49, typeDeg l.86, IsInv l.92-97, legs/type l.142-144.

## Plan (inspect -> derive -> write -> verify)
1. Exact finite theory of `pos` (field-independent, adapted-basis/contingency-table model):
   T1 m(i,j) >= 0 and m = contingency table with margins (gr A, gr B)  [Bruhat: P\G/P <-> tables]
   T2 antisymmetry pos(B,A) = -pos(A,B); pos(A,A) = 0^n; pos(A,B)=0^n <=> A=B
   T3 typeDeg pos(A,B) = c(B) - c(A)
   T4 triangle: max/min sub/superadditive; Ky-Fan top-k dominance (proved n<=3; finite-verified n=4)
   T5 Rees-lattice identity: pos(A,B) = invariant factors of (L_A, L_B)  (IsInv)
2. ShtukaCondition structure theorem: (dense T) => T is a step function 0,V1..V_{m-1},0, l_i = pos(V_{i-1},V_i);
   leg balance sum typeDeg l_i = 0; m != 1; m=2 => l_2 = -l_1, l_1 >= 0; realizability = chains of tables.
   Enumerate minimal leg configurations n=2,3,4.
3. ShtukaOf finite abstraction: R-stable lattices with height bound -> bounded index (R >= N M_n(Z)); order/trace-dual
   index theorem [O:R]^2 | disc R; counterexamples: drop height (cZ^n), drop shortness (diag idempotent family).
4. S3: antilinear alpha with alpha^2=-1 needs even dim (|det A|^2 = (-1)^d); R_{>0} torsion-free kills j^2=-1.
5. Python verifier (Fraction/int only, no assert, >=30 mutations, 3x R4), Lean pure-Init file, report, SHA256SUMS.

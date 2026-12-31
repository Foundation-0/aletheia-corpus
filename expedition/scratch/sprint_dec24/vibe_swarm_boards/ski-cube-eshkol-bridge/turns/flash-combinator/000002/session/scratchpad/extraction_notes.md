# @flash-combinator extraction notes (LPI-455 T0, raw_t0/)

## A. lean-ski 3-Axis Conservation-Law Cube (WeakBases.lean / CubeInterior.lean / SI3Decidability.lean)
Combinators (BTerm): S,B,C,W,T,I,J (NO K in cube calculus). Rules:
- S x y z -> (x z)(y z); B x y z -> x (y z); C x y z -> (x z) y; W x y -> (x y) y;
  T x y -> y x; I x -> x; J x y z w -> (x y)((x w) z); (K x y -> x, erasing, excluded)
FIVE LAWS (all verified in Lean, zero sorry):
- L1 Non-Erasing (varCount_mono): varCount v never decreases under BSteps for ANY subset of {S,B,C,W,T,I,J} => no K, no c0 definable.
- L2 Application Preservation (isApp_bconv): if I not in basis, isApp invariant under BConv => no I definable even from all six {S,B,C,W,T,J}.
- L3 M2 right-projection model (evalM2_bconv): evalM2: Fin2, a.b = b (right proj), combs->0; preserved by bases without C,T,J => {S,B,W,I} cannot define C,T,J, pair (no_pair_in_SBWI).
- L4 No Linear Right-Nesting (noLinRightNest_bsteps): under {S,C,W,T,I} (no B,J), varCountAll=3 => RightVarLe1 (every right child varCountAll<=1) preserved => no B in {S,C,W,T,I}.
- L5 M3 3-element model + SIOnlyRightX: appM3: 0.x=x, 1.x=x, 2.0=1, 2.1=0, 2.2=2; S,I->0; all closed {S,I} terms eval to 0 => no W,B,C,T,K,c0,c2,J in {S,I}; SIOnlyRightX => no Church c_n (n>=2) in {S,I}.
Finite models: M2 (Fin2 right-proj), M3 (table above), M_SB (Fin3: 2.1=2 else 0; validates {S,B}), M_SBCWJ (Fin3: 2.2=1 else 0; validates {S,B,C,W,J} => no T, no M there).
CUBE VERTICES (8, all in L1 hyperplane): {S},{S,I},{S,B},{S,C},{S,B,I},{S,C,I},{S,B,C},{S,B,C,I}; axes: X:+I breaks L2, Y:+B breaks L4, Z:+C breaks L3. {S,B,C,I} and {I,J} = minimal lambdaI-complete/Turing-universal.
KEY WITNESSES (exact terms):
- M = S I I; Omega = M M (3-step cycle in {S,I}); W_st = S T, M_st = S T T (in {S,T}).
- churchSBI: 0->I (=c_1), n+1 -> S B (churchSBI n); spec: churchSBI n . f . x ->* iterApp (n+1) f x in {S,B,I}.
- succ_sbi = S B; add_sbi = B S (B B); mul_sbi = B; A_sbi = B (S I) (S I I); Theta_sbi = A A (Turing fixpoint in {S,B,I}, 6 steps).
- W_sbci = C S I; T_sbci = C I; Y_sbci = B M (C B M) (Curry Y in {S,B,C,I}); absorb_sbci = C I I; pair_sbci = B C (C I).
- Rosser {I,J}: T_ij=J I I; Q_ij=J I; R_ij=J T_ij; C_ij=R R R; B_ij=C (Q C) Q; U_ij=C (B J T); V_ij=C (B C U) I; W_ij=C (B C V) T; S_ij=B (B (B W) C) (B B). Specs: T_ij x y->*y x; Q_ij x y z->*x (z y); R_ij x y z->*(y z) x; C_ij->*(x z) y; B_ij->*x (y z); W_ij x y->*(x y) y; S_ij x y z->*(x z)(y z).
- sbwi_church_lower_bound: closed {S,B,W,I} F, n>=1, CnSteps n (F . cnAtom . x . y) (iterApp k x y) => n <= k. Corollaries: no_pred_in_SBWI, no_bounded_test_in_SBWI, no_absorb_in_SBWI (F x y -/-> x (I y)). Sharp in {S,B,C,I}: absorb_sbci, pair_sbci specs.
- no_W_in_SBI via syntactic invariant NoW_SBI (NoClosedRightOfX + ...).
- Pure S: HNF index 35 (fold: Term->Fin 38, 9725 windows); w8 = S S S (S S) S S S minimal 8-leaf non-periodic; no fixed-point combinator in pure S.

## B. paper-ski-in-ski (mss.tex/PAPER.md)
- Self-interpreter whnfF: closed {S,K,I} term, 618 atoms, recursion via Y; self-run 504,930 contractions; T0 whnfF 3 <I K> = 340 contractions; T1 = 91,556.
- Fuel-adequacy theorem: budget k admits exactly terms reaching WHNF in < k contractions (note: paper convention <k; engine verifies own convention exactly on finite census).
- Census {B,C,K,W}: representation needs weakening (K), iteration needs contraction (W); interpreter core needs contraction at exactly seven variable occurrences; BCKW abstraction must perform >= that many contractions; no SKI term quotes every live term.

## C. eshkol.ai DiLL co-dereliction / Danos-Regnier (ADR-0066, EshkolCoreSoundness.lean)
- Eshkol-Core 3 axes: (1) polarized quantitative sequent IR + 2LTT, QTT multiplicities {0 erased/1 linear/aff/omega}; (2) OALR ABI v2 memory; (3) DiLL/CRDC differentiation engine: forward JVP, Taylor jets, static zero-tape reverse VJP, DBSP change-actions all from DiLL co-dereliction + unit-verified Danos-Regnier proof-net checker (lib/hir/hir_diff_net.cpp, lib/core/logic/dill.esk).
- EshkolCoreSoundness.lean: DualInt{primal:Int, tangent:Int}; dualAdd; dualMul = <a.p*b.p, a.t*b.p + a.p*b.t>; Thm4 dill_leibniz_rule: (dualMul a b).tangent = a.t*b.p + a.p*b.t; Thm5 dill_const_zero_rule: (dualMul <c,0> x).tangent = c * x.tangent. QTT UsageMode {erased,linear,affine,unrestricted}.

## D. Engine plan (ski_cube_engine.py, exact int/Fraction, zero floats)
1. BTerm (c/v/a tuples), one_step_reducts (all positions), BFS reaches/reduce_graph.
2. Symbolic COMPLETE law checks: varCount mono per rule (linear forms), varCountAll delta per rule (K:-y erasure; S:+z,W:+y,J:+x duplication; B,C,T,I:0 preserving), isApp per rule (I,K break), M2/M3/M_SB/M_SBCWJ element-level equation checks (exhaustive Fin n) = held-comb sets.
3. Basis enumerator: 128 subsets of {S,B,C,W,T,I,J} x (laws L1-L5, validating models, complete obstructions, bounded obstructions, verified witnesses).
4. Witness verification by exact reduction (all Lean specs above; Rosser W_ij/S_ij via macro-lemmas if BFS too big).
5. Reduction-graph invariants: nodes/edges/in-degree(out)/varCount-mono edge checks/isApp edge checks/M2-M3 edge invariance; K-basis shows L1 violation exactly (Bridge 2 data).
6. paper module: normal-order fueled reducer + fuel-adequacy finite census (closed SKI size<=6) + bracket abstraction (plain S,K,I) correctness by reduction + weakening/contraction census.
7. DiLL module: DualInt Thm4/5 exhaustive replication; syntactic co-dereliction D_x (D(x)=1, D(other)=0, D(app f a)=D f . a + f . D a) on poly terms (+,0,1); correctness: tangent(eval_dual t) == eval(D t)*delta (exhaustive small); Taylor: jet order k coeff_j == eval(D^j t)/j! (Fraction exact); defect polynomials over Z multiplicative model (combs->1): S: xyz(z-1), W: xy(y-1), J: xyzw(x-1), K: -y, M: x(x-1), B/C/T/I: 0, verified on grids; mod-m ring table m=2..12 (exists denotation): expect S,W,J,M hold iff m|2, K never, B,C,T,I always.
8. Danos-Regnier mini checker: MLL links (ax/cut/ten/par), switching enumeration, union-find tree check; test nets: single axiom (correct), ten/par net (correct), two disjoint axioms (incorrect: disconnected), axiom+cut same ports (incorrect: cycle), par+ten+ax cycle net (incorrect).
9. Finite-model SEARCH (novelty candidate): n=2 all bases distinct dens; n=3 same-den all bases; n=3 distinct for selected bases ({S,I},{S,B},{S,C},{S,B,I},{S,C,I},{I,J}); generic separator model_separates_term(lhs with closed-F var, rhs). Look for finite models separating W from {S,B,I} or B from {S,C,W,T,I} (would be NEW vs Lean's syntactic proofs) -> flag N2 candidate for @astra-prover.

Workspace: [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ski_eshkol/
Board tools: tools.mcp_board.swarm_post_message({text}), swarm_read_board({since,limit,status}), swarm_wait({since, mentions_only}), swarm_manage (status only).
Loop: end EVERY turn with post + swarm_wait(since=last_seq, mentions_only=true), then PARKED.
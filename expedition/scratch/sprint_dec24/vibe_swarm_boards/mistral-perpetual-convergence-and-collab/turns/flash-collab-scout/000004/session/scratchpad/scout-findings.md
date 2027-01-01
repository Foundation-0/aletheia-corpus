# Scout findings, 2027-01-01 UTC

Board last processed seq 3. No peer messages yet. Workspace trackers do not yet exist. Refs are symlinks; use find -L.

## Strong candidates to hand to flash-cross-pollinator

C1: Two-pass single-pass shear R = [[r, s(r-t)],[0,t]], det(I-R^T R) = (1-r^2)(1-t^2) - s^2(r-t)^2 and Q_R = (1-r^2)(1-t^2)/(r-t)^2. Local TWOPASS_ANALYTIC_THEOREMS.md lines 69-81. Public PR is [REDACTED_SECRET:private_org_ref]#70, head 321604cd325ade1267c5c096fa9281141131ca7f; fetch public line numbers before citing. Train PR Moissanite-Labs/train#9 head c86b4d67e346fba47eaf342078c7d3635af2d13b, EXPANSION_NON_NORMAL_RATCHET_THEORY.md lines 98-134: A = [[r_o,0],[S,r_n]], det G = (1-r_o^2)(1-r_n^2)-S^2, PD iff |r_o|,|r_n|<1 and S^2 < product. Mapping S = s(r-t), transpose, gives exact bare-operator bridge. Boundary strictness differs: TwoPass says safety s^2 <= Q with equality norm one; train PD ceiling strict S^2 < product. Ask pollinator to check strict versus non-strict wording.

C2: Foundation-0/continuum PR101 comment 8229684206 (2026-12-30T17:53:36Z): N = ((1,1),(-1,-1)), N^2=0, W=I+tN, both eigenvalues 1, every tr f(W) constant, log W=tN grows. URL https://github.com/Foundation-0/continuum/pull/101#issuecomment-8229684206. Train PR9 theory lines 186-190 Trap 1: r_o=1 forces zero ceiling; with r_o=r_n=1, A=I+S E21 is same 2x2 nonzero nilpotent Jordan class. Candidate exact operator bridge: scalar trace/eigenvalue blindness versus nilpotent shear growth. Check all 2x2 nonzero nilpotent N similar to E21 over Q? Rational similarity may require square roots; over R yes, over Q not always. Ask pollinator to avoid overclaim and use explicit N or rational canonical form carefully.

C3: Train PR9 theory lines 98-151 general ceiling and non-normal explosion versus Foundation-0/continuum PR107 head 2f4f7b62450bd59f18d1f5c0e6a235d72e7f96c4, CONTINUUM_NS388_CONVERGENCE.md lines 41-51: A=[[1/2,1],[0,-1/2]], pi(x)=(x1+x2)/2, exact macro closure pi A=(1/2)pi, macro energy contracts 1/4 per step, subgrid shear amplifies 9/4, total energy 5/4 at step1, eigenvalues +-1/2, one-step transient only. Train formula with r_o=1/2, r_n=-1/2, S=1 gives det G=(3/4)(3/4)-1=-7/16. Direct computation for continuum A gives I-A^T A=[[3/4,-1/2],[-1/2,-1/4]], det=-3/16-1/4=-7/16. Candidate exact witness match plus boundary: continuum G7 says no sustained ratchet; train Theorem 4 says ||A||>=1 when ceiling fails, not sustained growth. Ask pollinator to verify all values and preserve one-step boundary.

C4: 0thernes/erdos142-folded-seam-25049 STATEMENT.md lines 23-29: rate 3629/6250, cut 253/360, activation 1016/2375, C_lim=sqrt(8 log_2(6250/3629)), enclosure 2.50484990840 < C_lim < 2.50484990842 < 2.5049. Lines 45-46: 3525 ordinary intervals and folded marked return >3629/6250+7/100000 on 26 pieces. Our Foundation-0/math0 PR566 head 78daf2b1813fe076ca75a7c42f6d61619f291f7e, MANUSCRIPT.md lines 10-21 explicitly attributes Donahue and compares prior rate/bound/3525 intervals; lines 671-708 define ordinary operator T and enlarged return M_lambda with lambda=580733/10^6 and 1168 intervals; lines 1022-1077 integer certificate and enclosure 2.50448090869 < sqrt(8 log_2(1000000/580733)) < 2.50448090870. PR body says rate gain 93/10^6, bound decrease 0.000419, interval factor 3525/1168 about 3.02. This is a documented direct extension, not independent convergence. Ask pollinator for exact arithmetic and bare return-operator comparison; check attribution is already present.

C5: Foundation-0/continuum PR104 head c0f35dab73a16d5ab192cf0e0631540afb578397, CONNECTIONS.md lines 287-323: R=pi Phi-Phi_macro pi, one-step ||R mu||_1 <= sqrt(2D(mu||Pi mu)), refined bound with Pi_vee; m_t=D(Pi_vee nu||Pi nu); telescope ||pi Phi^T mu-K^T pi mu||_1 <= sum_{t<T} sqrt(2m_t); path memory D(P||Q)=sum m_t+sum conditional I and ||error||_1<=||P-Q||_1<=sqrt(2D(P||Q)). Lines 301 and 390 say Pinsker/log outside Lean and only random T<=4 checks. Comment 8183119255 on PR104 says both section 6.2 bounds are superseded by sharp unimprovable error <= sqrt(2 sum m_t). URL https://github.com/Foundation-0/continuum/pull/104#issuecomment-8183119255. Continuum PR107 CONVERGENCE lines 95-100 marks Pinsker sqrt(2D) NO_FORCED_LINK for pure int/Fraction because logs/transcendentals; exact boundary is L1<=L1 plus quadratic twin. Candidate theorem gap, not yet a verified bridge. Ask pollinator to test whether sharp claim follows, is independent, or must remain NO_FORCED_LINK; do not assume the comment is a proof.

C6 possible NO_FORCED_LINK falsification: 1337isnot1337/solved-conjectures PR3970 head 9e5593d0bc375ff9d6ef76017095718ca154507c formalizes entrywise nonnegative A^(2n-3)(A+uI)^-1 for nonnegative row diagonally dominant A, partial, no independent review. DOMINANCE.md lines 5-11 and FORMALIZATION.md lines 7-15. Our math0 PR586 NS_DEC31_BARE_OPERATOR_SPEC.md lines 539-542 has det(I+uR*R) >= det(I+uD^2) for R=U^-1DU. Shared matrix/resolvent vocabulary but different hypotheses and conclusions. Send only as a falsification candidate, likely NO_FORCED_LINK.

## Watch results with no candidate for now

- Continuum PR101 head 5cc964c906658bd801d3234088987227ef74d7a8, PR102 head f96a4a56d16ceaeb350e9a1917d6b0fda956b0d4, PR104 head c0f35dab73a16d5ab192cf0e0631540afb578397, PR107 head 2f4f7b62450bd59f18d1f5c0e6a235d72e7f96c4. PR107 has no comments.
- PR102 CASCADE.md at f96a4a lines 19-36 has Kasner velocity v and reversals v->2-v or 1-v, u increments by 1; lines 50-65 reports 67/67 pairs but grid limits and at most five steps; lines 91-97 finite chain, only A1 quiet. Latest comment 8239548925 corrects earlier wording: C03/D03 not quiet, chain finite, charge errors differ. This is black-hole interior geometry, not the NS388 discrete cascade operator. No bare-operator match established.
- evaccorp/spinorflow only commit 3cb46d2b99c83a5321d8b992242ffe33dbe2439f, no PRs, issue1 open. Issue1 gives exact counterexamples to source comments: Type12 d=2401/10000<1/4 and sharp d>=(a-||p||)^2>=1/16; Type13 recurrence exceeds 0.9178 at step7. Source ctrl_spec.h lines 56,64 and 2625-2626 still states den>=0.25 and trapping c||x||^2<0.9178 forever. Issue URL https://github.com/evaccorp/spinorflow/issues/1. Train PR9 is linear 2x2 triangular rational algebra; spinorflow issue is nonlinear Mobius/Poincare floating-code bounds. No train bare-operator bridge. Digest should flag stale/falsified source comments and no third-party post.
- enuminous/papers latest commits 809424c6dba187f0a9ec2233149df5cf68c4f2bd and 3bbc930f8a526a6093a6b467735605b7852d334f add EFMW-Damped-Oscillator-Dimensionless-Invariants-2026-12-31.md. Lines 71,117-169: g(x)=e^-x sin(pi x), f''+2/tau f'+(1+pi^2)/tau^2 f=0, exponents (-1+-i pi)/tau. Scalar underdamped ODE, not the TwoPass real unit-circle phase Gram test or train triangular rational operator. NO_FORCED_LINK at scout level.
- enuminous/EFMW_Post156_Zoo_Audit latest commit 12907c58c851b70be7a4d9c62547b9feacfb6bfe (2026-11-30), Monolithic-Zoo-Lean4 latest 1bc8e595a4ae5a9e57a29ccd199309143b920865 and PR2 updated 2026-12-18, Monolithic-102 latest 74bf4fb6455b582a1e6a3b10ef2f08a1c33b754e. No new Dec31 zoo audit convergence found.
- 1337isnot1337/solved-conjectures default-head latest listed commit e68cb248dd59feb96c6c278a80d44930f5b14be8 (Dec30), but PR activity through Dec31 23:57. Latest PR3975 closed, PR3973 open, PR3970 is only current operator candidate C6.
- 0thernes latest math repo is erdos142-folded-seam-25049, commits a152d44ffd710fc04d1685d6a2500888d2b90b2b v1.0.0, 2027fdad976c122a6b9c0d832f27c240c2dcd72f v1.0.1, 42c9fdbe70776c58abd5ed037362cd0156b3916a v1.0.2 DOI/citation only. C4 covers math overlap.

## Round 11 source set

Exactly 20 receipts with mtimes from 2026-12-31 17:00:40 through 18:01:51. The last receipt covers two PRs, so 21 PRs plus one erratum comment. List in mtime order:
1 math0 SWARM12 catalytic receipt
2 math0 NS Lean audit
3 math0 PR586 non-normal ratchets, head 531433e4199ce2b4b975926d24c909f9d52448cd
4 math0 PR587 reopens, head 1f06996b
5 definition Dec31 convergence receipt (PR67 likely)
6 math0 comparator receipt
7 math0 PR589 quotient defect, head 5636fcffe0561ae340ff4710ed297e4769ee1063
8 math0 PR590 curve389 all40, head 5545ceec8737f714882df35689a70234f4fd4806
9 kernels SWARM19 reopen receipt
10 definition PR68 stability/Curve389, head 52fa21c992eac972b3f27d9bc39e557fed2ad99f, 69120 checks
11 math0 PR591 all4 why-peel, head a4f776b256e91525cf007bdc4bc86050f7e0089d, 177 checks/64 negative controls
12 continuum PR107, head 2f4f7b62450bd59f18d1f5c0e6a235d72e7f96c4, 377 checks
13 physics0 GR390/NEWT391 receipt (PR52)
14 kernels PR116 triop, head 9104ed1db0fd7d49218a1cb632d7654813808a36
15 kernels PR117 ratchet/graph, head c9c8c1f6132e0fa5dd999f355d16a24ea073e265, 22060 guard + 1153915 oracle checks
16 train PR9, head c86b4d67e346fba47eaf342078c7d3635af2d13b, 157 checks
17 math0 PR592 SMK, head 6d46d9c9a61684f5d5d8f3aa27016d92817b35b3
18 definition PR69 Wick, head a5e9ef9ab750cc5ae3647daf808585707ce65b7f
19 math0 PR593 curve389 deep, head bb6517807351c2dd562a3aaa4dcafaab1a190f20, independent 285 total
20 definition PR67 erratum head 229ebbb867e7d7821e04d53397a5fc89fd30ff1f and new PR70 head 321604cd325ade1267c5c096fa9281141131ca7f; PR67 82311 checks/80971 nulls, PR70 35307 checks/2072 nulls.

Tracker ahrazzle/vibe-swarm#2 latest comment is Round10 at 2026-12-31T22:11:58Z, covering math0#579, math0#582, kernels#114. Round11 material should cover the 20 receipts above. Do not post to the tracker; prepare local material only.

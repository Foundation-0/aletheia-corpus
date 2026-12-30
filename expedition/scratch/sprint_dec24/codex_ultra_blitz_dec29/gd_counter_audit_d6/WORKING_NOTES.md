# Working notes (counter-audit)
- 23:3x inputs read. INPUT DEFECT: supplied PAPER_TEXT.txt = arXiv *abstract page HTML* (598 lines, sha 6d9e3aa1...),
  not the paper body. Draft B hashes its P as 379d5251... and cites P lines up to 3731. So P-citations are uncheckable from the snapshot.
- Plan: (1) try fetching arXiv 2612.39689v1 body to a separate dir (disclosed, read-only); (2) reproduce Draft B verifier + Lean;
  (3) re-derive the LP and hunt bugs; (4) optimise multi-shape LP at d=4,5,6; (5) fresh verifier + Lean; (6) report.
- Fetched arXiv 2612.39689v1 HTML/PDF to /tmp (sha pdf e423eb35...). Draft B verifier reproduced: 36716 checks, sha d1ebb314.
- Key observation: §9 rows give an LP over (x_i, A_i, a_i, f_i). Draft B's one-extra-transition witness uses f_i=a*x_i for i>=2,
  whereas the Hölder floor there is g-p(1-x_i) < b x_i: unused slack at every deeper transition. Solve the full chain LP.
- 23:5x EXPLORATORY LP: §9 rows allow g up to 14/37 (d=4 -> 37/23), 119/262 (d=5 -> 262/143), ~0.498 (d=6). Draft B is far from its own wall.
- Two unused resources: (R1) Holder floor f_i=g-p(1-x_i) hits 0 at x=1-g/p: finite # of transitions, then platform-free terminal tree
  with bounded well (as in Draft B §8). (R2) let short axis a_i < x_{i+1} (child duration). Straight connection along the short axis then
  loses x_{i+1}-a_i; fix = L-SHAPED CONNECTION: leg 1 along short axis (exits ellipsoid), leg 2 along long axes, arrival time fixed, so
  departure time inherits the spread of the long longitudinal draw. cost: leg1 n f_i < B l_{i+1}; leg2 n f_i < a_i+(B-1) l_{i+1}.
- Need full row list incl. f_{i-1}<a_i (well fits platform/smoothness of the platform wall), rounding, waiting.
- FULL-ROW LP (incl. fit F_{i-1}<=a_i, rounding, wait, leg2, terminal F_N=0): d=3: 1/5 (5/4), d=4: 1/3 (3/2), d=5: 3/7 (7/4), d=6 still rising at N=7.
  Candidate improvements over Draft B at d=3 (6/5->5/4), d=5 (1.7243->1.75), d=6 (tbd). 'fit' is a genuine necessary row missing from §9 (6)-(7).
- Harness note: keep commands fast, parallelise independent jobs.
- lp_solve (exploratory floats): primal-with-terminal == wall: d=3 5/4, d=4 3/2, d=5 7/4, d=6 g*=0.49513.. alpha*=1.980708.. (N~13-16)
- CORRECTION: straight segment along short axis with a_{i-1}<x_i violates |y|/L<=7. Straight-only valid iff x_i<=a_{i-1} (S) or long axis (T): nF<=a_i+(B-1)l_i.
- Tier 1 (straight only, a_{i-1}>=x_i, Draft B's own machinery + bounded-width terminal tree): 5/4^-, 3/2^-, 82/47~1.74468, 1.966568.
- Tier 2 (L-connection): 5/4^-, 3/2^-, 7/4^-, 1.980708^- = wall. Dropping last(a) => alpha=2 at d=6 (blocking hypothesis).
- d=3 has last & wait both tight (A_1=x_1): needs Draft B §8 bounded-ratio constant-cost argument, not power slack.
- EXACT (Fraction simplex): wall g* = 1/5,1/3,3/7,9659/19508 for d=3,4,5,6 (alpha*=5/4,3/2,7/4,19508/9849). Wall for d=6 needs 6 transitions;
  construction LP attains same value (N=1,2,4,13). d=6 row drops: lasta->2 exactly; fit->>=1.995 ; stage->3.
- Nonconvex platforms (combs/foams): conn_i and lasta_{i+1} have EQUAL dual weights, so only the combined row
  A_{i+1}+x_{i+1} <= A_i - nF_{i-1} + B x_{i+1} is used; local cell-exposure argument suggests it persists. (remark only, not theorem)
- Draft B paper-level checks done by hand: d=3 constant-cost endpoint OK, E6' algebra OK, rounding (3) OK, sphere constants OK.
- CLEAN WALL (all d,beta): (n+1)F_{i-1}<=A_i [conn+fit], A_1<=Bx_1, A_2<=A_1-x_1, F_1>=g-p(1-x_1) => g<=(n-1)/(n+1+1/p), alpha<=(d+1+b)/(3+b).
  d=3 attained for all beta (x1=3g,a=g,l=2g). d=6,beta=1: refined 6-transition wall 19508/9849 (uses lasta).
- Draft B Lean: lake build OK (11 s), axioms: 49 none, 41 std incl Classical.choice; leanchecker --fresh running in background.
- Witnesses strict: d=6 L alpha=1.98 (N=13), S alpha=1.966 (N=12); d=5 L g=427/1000, S g=426/1000; d=4 g=33/100.
- NEXT: verify_counter_audit.py, GdCounterAuditPlus.lean, report.
- Draft B's P hash 379d5251.. == `pdftotext p.pdf -` of arXiv v1 PDF (3734 lines). P-citations are genuine; supplied PAPER_TEXT.txt is the wrong file.
- beta=2/3,1/2: closed optimum == (d+1+b)/(3+b) for d=4,5,6 with strict witnesses. 
- Verifier final: 52882 checks, 70/70 mutants, 9 identical runs sha 199e9a61.. Report drafted; Lean build queued behind shared lock (lp2/run.sh: build, axioms, leanchecker --fresh).
- Lean OK: build, axioms, leanchecker --fresh rc=0. Finalised.

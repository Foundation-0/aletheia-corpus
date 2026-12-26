# Blinded audit: fast JL, round 2
VERDICT=FAIL
Target: feat/fast-jl-boosting-lean @ 5b4563d39f1938839d44b79bfbc80c0679dbee07.
Worktree: clean, zero untracked files; requested branch and commit checked.
Forbidden-token scan: RG_EXIT=1 (no matches).
Grid wall: statement assumes only n < 5, proves A 5 ≤ 993; 32,63,125,249,497,993 witnesses tightness and non-vacuity.
Rational wall: arbitrary integer p and natural q, positive q through 5, initial and five step inequalities exactly as requested; conclusion 4*p 5 < q 5. Example p=1, q=128 is non-vacuous.
Proof reasoning: five strict doublings imply p 5/q 5 < 32*p 0/q 0 ≤ 1/4; umbrella module imports ExponentBoost.
Documentation: reviewed stated wall and trajectory scope; README marks 🟡; FORMALIZATION and HISTORY label partial and exclude analytic content. The documented all-117-theorem axiom audit was not independently reproduced.
Build: lake build Conjectures.FastJohnsonLindenstrauss RC=0, 0 warnings, on local host ahraz; this run did not comply with AGENTS.md's homelab execution requirement.
#print axioms: NOT RUN; homelab unavailable (hostname did not resolve), and AGENTS.md requires remote homelab for Lean runs. Standard-axioms-only criterion remains unverified.
Local origin/main: 3794f408cb58f35ddc2767a5c7a2f2fc6562272e.
Live main: 3794f408cb58f35ddc2767a5c7a2f2fc6562272e; main overlap status CLEAN (same SHA; comparison unnecessary).
Open PR file scan: FAIL; #2580 touches results/fast-johnson-lindenstrauss/README.md and results/fast-johnson-lindenstrauss/audit.md; README.md overlaps the branch.
All 13 open PRs returned by the requested list were checked via paginated PR file APIs; no other matching paths found.

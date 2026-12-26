# Push Verified Maxwell Three-Charge Simple-Caustic Proof & 3D Equilibrium Counts to `Foundation-0/point-charges`

Create a clean PR on `Foundation-0/point-charges` packaging the verified planar simple-caustic proof (`6 -> 4` equilibria for three positive charges), the 259-height + uniform-tail interval certificates, and the exact 3D equilibrium counts (`5 / 1 / 3` regular tetrahedron and `24 / 24 / 18` five-charge mirror covers).

## Strict Safety & Repo Hygiene Rules
- Clone `Foundation-0/point-charges` into a clean temporary directory `/tmp/point-charges-pr-caustic` (`gh repo clone Foundation-0/point-charges /tmp/point-charges-pr-caustic`), inspect the existing repo layout, conventions, `README.md`, and any existing studies/scripts so our contribution fits seamlessly!
- Create branch `feat/maxwell-three-charge-simple-caustic-and-3d-counts` off `origin/main`.
- Source files: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/c3_maxwell_continuum/SOP27_WHY_PEEL_MAXWELL_CONTINUUM.md` and `verify_cluster3_maxwell_continuum.py`.
- Adapt cleanly to `point-charges` conventions:
  - Place the polished report + verifier in the natural location matching existing repo layout (e.g., `studies/maxwell-three-charge-simple-caustic/` or matching existing folder pattern).
  - Polish `SOP27_WHY_PEEL_MAXWELL_CONTINUUM.md` -> clean public mathematical prose (remove any internal references like "Cluster 3", "Pilot #3", "Bridge #3", "SOP-27", "T4" jargon; keep EVERY theorem, proof step, formula, interval box, and honest scope statement intact!).
  - Make `verify_cluster3_maxwell_continuum.py` cleanly self-contained (renamed appropriately, e.g., `verify_maxwell_simple_caustic_and_3d.py`) and ensure 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) runs with bit-identical stdout and `8/8` negative controls rejected.
- Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py` on every added/edited file -> ALL must return `ok=True` (`dash=0`, `home=[]`, `id=[]`, `priv=[]`). Verify zero `__pycache__`.
- Commit cleanly, push branch to `origin`, open a clean `apros`-audited PR on `Foundation-0/point-charges` via `gh pr create`, and remove `/tmp/point-charges-pr-caustic`.
- Write a `<=20` line receipt to `RECEIPT_PR_POINT_CHARGES.md` in the current working directory with PR URL, commit SHA, R4 stdout SHA-256, and hygiene verification.

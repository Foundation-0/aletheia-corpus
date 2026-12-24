# Continuum Master PR — Schur-Green Information-Bessel

- PR URL: https://github.com/Foundation-0/continuum/pull/88
- Commit SHA: c73b51bb8488ef131c2055abe0a62e750d604878
- Branch: feat/schur-green-information-bessel-master → Foundation-0/continuum (main)
- Lean file: studies/schur-green-information-bessel/SchurGreenMaster.lean
- SHA-256: 7ddf48239cc32bb96af4a02700aa4430d6ae21d331fdae042882b1f52847e156
- Theorem count: 30
- Headline theorems: schur_green_trace, schur_green_information_bessel,
  bordered_bessel, second_pivot, nested_loss, rayleigh_excess,
  cycle_decomposition, k4_presentations
- #print axioms (all 30): [propext, Classical.choice, Quot.sound]
- lake build: exit 0; lake env lean SchurGreenMaster.lean: exit 0, 0 sorry, 0 warnings
- Python receipt (verify_schur_green_master.py, 0 bare asserts):
  - python3 -I -B        → exit 0, PASS
  - python3 -I -O -B     → exit 0, PASS
  - python3 -I -B -W error → exit 0, PASS
- Clean grep (staged files): 0 matches for /home/, LPI-, SOP-, sorry
- Worktree /tmp/continuum_schur_green_master_wt removed cleanly (exit 0)

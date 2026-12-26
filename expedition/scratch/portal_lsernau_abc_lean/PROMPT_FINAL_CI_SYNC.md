# Quick CI check on #10795 + append PR #7/#8 to UPSTREAM_PR_QUEUE.md

1. Run read-only `gh pr view 10795 --repo google-deepmind/formal-conjectures --json state,mergeable,statusCheckRollup,comments`.
2. Append `google-deepmind/formal-conjectures#10795` (`93f55b25`, Beal finiteness from `abc` + `fermatLastTheoremThree`) and `facebookresearch/atlas-lean#59233` (`f684b32a`, Fermat–Catalan + Beal finiteness from `abc`) + `Foundation-0/math0#190` (`e5a2b33`, updated with `FermatCatalanBealFromAbc.lean`) + `Foundation-0/math0#54` & `#173` comment URLs to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md`.
3. Write a `<=10L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/FINAL_WAVE_CI.md` with `#10795` exact CI status.

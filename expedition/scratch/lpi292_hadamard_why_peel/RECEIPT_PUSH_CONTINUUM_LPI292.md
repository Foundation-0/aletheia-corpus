# Receipt: push of Hadamard copy-tensor-contract study to Foundation-0/continuum PR #96

- Commit SHA: ae0db959f3f6233157339cdce68e351ea13a0a74 (branch feat/trace-one-gram-moment-envelope, pushed to origin)
- PR #96 comment URL: https://github.com/Foundation-0/continuum/pull/96#issuecomment-7955695509
- Tracker issue #21 comment URL: https://github.com/Foundation-0/continuum/issues/21#issuecomment-7955696108
- R4 stdout SHA-256, verify_why_peel_hadamard_mechanism.py (all 3 modes identical, rc=0, empty stderr, ends in PASS): e014ce911503ef6a12ce33fba934644c5646d60b8029e0edcca509d77e6d1e16
- R4 stdout SHA-256, verify_nn_bilinear_peel.py (all 3 modes identical, rc=0, empty stderr, CHECKS=213 FAILURES=0): 85feb3d7158609e1db6e34def06e1a78f8d9e9c25babcc3ae61c2f278a12f2e3
- Hygiene auditor on all 5 files in studies/hadamard-copy-tensor-contract/: ok=True, zero findings (home=0 id=0 priv=0 dash=0 pyc=0)
- Zero bare asserts in both verifiers; zero bytecode caches produced
- Worktree cleanup confirmed: git worktree remove succeeded, directory no longer exists, worktree list clean
- No stray files created in /tmp (all mktemp outputs removed)

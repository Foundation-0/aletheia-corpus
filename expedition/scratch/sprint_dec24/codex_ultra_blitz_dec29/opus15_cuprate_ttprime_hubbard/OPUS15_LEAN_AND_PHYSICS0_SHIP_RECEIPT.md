# OPUS15 Lean + Physics0 Ship Receipt

Date: 2026-12-30

## PR
- URL: https://github.com/Foundation-0/physics0/pull/36
- Number: #36
- Branch: feat/cuprate-ttprime-hubbard-u8-n78-exact-bounds
- Commit: 9d9532f53247a34c5554927ffca79d05dc0df129
- Files: 290 changed, 28692 insertions
- Base: main (a83b249)

## Lean builds (lake build, MemoryMax=8G, flock)
- build_TpM15  rc=0  wall=169s
- build_Tp0New rc=0  wall=132s
- build_TpM14  rc=0  wall=129s
- build_TpP15  rc=0  wall=128s

## leanchecker --fresh (MemoryMax=8G, flock)
- check_TpM15  rc=0  wall=188s
- check_Tp0New rc=0  wall=230s
- check_TpM14  rc=0  wall=243s
- check_TpP15  rc=0  wall=384s

## dev/check_controls.sh (MemoryMax=8G, flock)
- rc=0  wall=208s
- All 4 Axioms*: 4 theorems each, union = {Classical.choice, propext, Quot.sound} (zero extra axioms)
- All 4 Neg*: 6 corrupted statements each evaluate to false (24 total)
- All 4 Flip*: 6 errors each when claimed true (24 rejected); true final comparison compiles

## apros gate (verify_apros_gate.py --dupes --strict)
- studies/.../README.md: 0 failure(s), 0 warning(s)
- studies/.../lean/README.md: 0 failure(s), 0 warning(s)
- pr_body.md (local): 0 failure(s), 0 warning(s)
- PR #36 live body: 0 failure(s), 0 warning(s)

## Staging hygiene
- .gitignore excludes .lake/, __pycache__/, *.pyc
- Zero .lake/ files committed
- Zero __pycache__ / .pyc in study directory
- Zero /home/<user> paths in committed files
- LEAN_RECEIPT.txt: zero /home/<user> paths

## Fresh-clone verification
- Clone of PR branch: zero .lake/ files, zero /home/ paths in study
- python3 -I -B verify_cuprate_ttprime_hubbard.py: rc=0
- Result: PASS: 5 certificates, 353 mutations rejected

## Cleanup
- Deleted ~/.cache/pr_stage/verify_cuprate_fresh
- Deleted ~/.cache/pr_stage/physics0_cuprate_ttprime

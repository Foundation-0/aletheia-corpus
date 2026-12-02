# EXT GROUND0 PUBLISH — receipt (2026-12-01)

- Repo: https://github.com/Foundation-0/ground0 (public, isPrivate=false)
- main commit: 355813ed6873c622f4e500f1fde7544fab2d086b (PR #1 squash-merged 2026-12-01T09:51:10Z; ledger base 062b11007968088952082814d1bbf6eedfdcf7c1)
- Entries: 77 across 11 topics; certified Lean theorems: 1000 (new pure-Init 230+266+292+212)
- 4 new anchors recorded (SHA + preserve/ground0/* tag + dual UTC): schur-steklov-galois d12fcf82f43f3469941b46ed742c32fb6355cc4a, kahler-schur-ptkrein 43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd, strassen-spectrum-dsi df559baf3167ea8a11d01676673445474a88f3d9, boltzmann-lumpability-metashield 6b1347dd72201e31c724f8684cba6c341bae793b
- Verifier: scripts/verify_ground0.py PASS, 0 findings / 0 warnings under python3 -I -B, -I -O -B, -I -B -W error (6841 checks)
- Leak scan: 0 private repos (52/52 origin repos public), 0 internal tracking IDs, 0 raw /home/ paths, 0 secrets
- CI: GitHub Actions `verify` on main = success (run 46620667317); fixed parity step to write outputs via mktemp -d outside repo root
- Identity: author/committer ahrazzle <38987266+ahrazzle@users.noreply.github.com>; PR approved as 43therean, merged as ahrazzle
- SHA256SUMS digest: 90a344d5fa5a7ac50a2ea640ee73c81dda7832b286e6d8245b3fef7abb6b6bb0 (29 files; remote == local)
- Cleanup: deleted ~/.cache/ground0-ship, ground0-work, ground0-build after remote main verified
# PR #2669 rebase receipt — PASS

Old fork SHA `90cf09f7ed5f2c1a3581b9b797f8cc100936cef3` | New rebased SHA `4279433330655f9382ceba141ce0da31d64d87d3` | Live `origin/main` SHA `00e9b321fe8326bb4977f6d5271360a1679f3f78` (remote refs rechecked, HEAD has one parent at main).
Only conflict resolved in `HISTORY.md`, retaining both upstream entries and the chronological threshold entry from the fork merger. Upstream touched 79 Lean paths (unrelated proofs and shared `lean/ProofAudit.lean`), zero of the PR’s ten Lean proof files or two result files. No Lean conflicts.
Clean `git status` and `git diff --check` RC=0 (also for the committed range). All 12 proof/result files byte-identical to the original contribution, entire rebased tree identical to old fork head, author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, message unchanged with zero `Co-Authored-By`, internal IDs or `/home/` paths. No push. Exact `git diff --stat origin/main..HEAD` below.

     CONTENTS.md                                        |  2 +-
     HISTORY.md                                         |  4 +
     README.md                                          |  2 +-
     docs/formalization.md                              |  2 +-
     docs/lean-status.md                                |  2 +-
     lean/Conjectures/SteinkeZakynthinou.lean           | 85 ++++++++++++++++------
     .../SteinkeZakynthinou/AdjacentInformation.lean    | 44 ++++++-----
     lean/Conjectures/SteinkeZakynthinou/Averaging.lean | 57 ++++++++++-----
     lean/Conjectures/SteinkeZakynthinou/Charges.lean   | 10 +--
     .../SteinkeZakynthinou/DecodedChannel.lean         |  4 +-
     lean/Conjectures/SteinkeZakynthinou/Geometric.lean | 39 +++++-----
     .../SteinkeZakynthinou/Properization.lean          |  2 +-
     lean/Conjectures/SteinkeZakynthinou/RankCode.lean  | 16 +++-
     .../SteinkeZakynthinou/SelectorAvoid.lean          | 70 +++++++++---------
     .../SteinkeZakynthinou/TreeStability.lean          |  6 +-
     lean/ProofAudit.lean                               |  6 ++
     .../steinke-zakynthinou-thresholds/LEAN_REVIEW.md  | 10 +--
     results/steinke-zakynthinou-thresholds/README.md   | 42 ++++++++++-
     18 files changed, 266 insertions(+), 137 deletions(-)

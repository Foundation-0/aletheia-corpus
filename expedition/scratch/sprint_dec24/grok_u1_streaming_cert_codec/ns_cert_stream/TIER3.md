# Tier 3: several tail zones, and a small port stack

Tier 1 is the range index of archive members. Tier 2 is a lossless `.nsz` frame for each member. Tier 3 checks that more than one tail level can be admitted, and it plans how many port files have to be live at once.

`tier3_stream.py` calls `tree_stack_planner.py` in the sibling directory `mech_a_pack`. The planner reads `cert_leaves.json`. Each row is `[level, i, j, port count]` for one cell of `alpha1/count/cells.json`. Port counts come from names in `alpha1/SHA256SUMS`.

## The stack

A check that opens every port file at once holds 75,799 files. That is the count of all port files, `75799/80670` of the data files, 93.96 percent. Interior cells hold 75,022 of them (98.97 percent of the port files). Cells that meet the disk `|y| = 165` hold 210 (0.28 percent). Strict exterior cells hold 567 (0.75 percent), on 27 cells.

The several-level check is for a later certificate. It does not remove the interior port files of alpha1, and it does not shrink that archive.

The mesh is a quadtree (four children), depth at most 15, with 2,548 leaves and 3,397 nodes. A heavy-child-first post-order walk keeps a stack whose peak `P(T)` is 125 port slots. Light-first peaks at 164. Geometric child order peaks at 130.

The unit-pebble peak is 12 and the Strahler number is 6. The heaviest cell has 119 port files, and 867 cells have at least one. `P(T)` counts live slots. The files stay on disk.

A balanced 8-ary tree of depth 4 and leaf weight 5 peaks at 33 port slots in both orders. Its Strahler number is 5 and its unit-pebble peak is 29. A skewed tree (one chain and seven leaves at each internal node) peaks at 12 when the heavy child goes first and at 33 when the light child goes first. Its Strahler number is 2 and its unit-pebble peak is 8.

## Names the other tiers can share

Port members are `count/ports/<band>/<level>_<i>_<j>.npz`, with band `000` through `118`. The leaf weight is how many of those members share one cell. All 867 cells that have a port file have at least 9, and one cell has 119. The cell id `(level, i, j)` does not name a single file.

A frame for one file needs the member name, or `(band, level, i, j)`. Cell `(14, 0, 10)` has 100 port members. Band `000` of that cell is one file. `ns_cert_stream/cert_leaves.json` matches `mech_a_pack/cert_leaves.json` byte for byte. SHA-256 `575894fa0013123a4936bc92d8e9178558fa1d05de0152a6f86fb97e64f6b15c`.

The Python change is `mech_a_pack/mech_a_j_relaxation.patch`. `MECH_A_TECHNICAL_NOTE.md` records the source lines and the fraction checks. One tail level keeps the old answers on 7,726 compared cases. The sample exterior multiplier gap, pairing 1 and energy 1 with no actuators, is `47/50`.

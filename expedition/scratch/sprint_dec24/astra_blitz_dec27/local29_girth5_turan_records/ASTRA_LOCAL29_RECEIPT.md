# Twenty-five improved lower bounds for graphs of girth five

Each count exceeds the highest explicit value found for that order by 27 December 2026. Entries run in increasing vertex order. Exact witness counts leave the global maxima open.

| Vertices | Prior counts | Certified counts |
| --- | --- | --- |
| 186–190 | 1088, 1095, 1102, 1108, 1115 | 1089, 1098, 1107, 1117, 1127 |
| 191–195 | 1122, 1130, 1138, 1148, 1158 | 1136, 1146, 1155, 1165, 1175 |
| 196–200 | 1168, 1178, 1188, 1198, 1208 | 1186, 1195, 1205, 1215, 1226 |
| 201–205 | 1218, 1228, 1238, 1248, 1258 | 1235, 1246, 1257, 1267, 1278 |
| 206–210 | 1268, 1278, 1288, 1298, 1271 | 1289, 1299, 1309, 1319, 1330 |

The [sources](deliverable/sources.json) give Goedgebeur et al. at 186, Pullagurla at 187–192 and 210, and Bong at 193–209. At 210 the archive gives 1271. Adding a leaf to Bong’s 209-vertex example gives 1299, still 31 short. The [comparison data](deliverable/baselines.json) include both.

Ten further graphs exceed the deletion ceilings from the 226-vertex regular graph. No direct entries surfaced for these orders, so they are separate.

| Vertices | Deletion ceilings | Certified counts |
| --- | --- | --- |
| 211–215 | 1300, 1310, 1321, 1331, 1342 | 1341, 1352, 1361, 1370, 1381 |
| 216–220 | 1354, 1364, 1375, 1386, 1397 | 1392, 1403, 1413, 1424, 1434 |

Lean 4.37.1 with Init alone verified 35 witnesses and one general theorem. All 36 public reports show zero axioms. The build with warnings as errors and the fresh kernel check both exited 0. Peak reported verification memory was 992,560 KiB.

The search reproduced all masks. Replay matched every edge list. C++17 and two Python readers in three modes agreed on 44,042 edges and 824,928 pentagons. All seven runs rejected all 280 corruptions. The strict README gate with duplicate checks reported zero failures and zero warnings.

All 61 checksums matched in place and after extraction. The SHA-256 digest of [SHA256SUMS](deliverable/SHA256SUMS) is `31164c90288a29154e8269d993b4c6b359831762fd2c7a0c2fdad33b5a27f2fe`.

[Archive](affine-girth-five.zip) · [Results](deliverable/README.md) · [Construction](deliverable/WHY_PEEL.md) · [Checks](deliverable/VERIFY.md)

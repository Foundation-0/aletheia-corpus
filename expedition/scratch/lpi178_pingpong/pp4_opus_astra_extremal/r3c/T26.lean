import EvenRowBipartiteRamsey
set_option maxRecDepth 60000
set_option maxHeartbeats 0
example : EvenRows.profile 7 26 6 0 ((([16256, 15968, 15640, 12536, 1016, 3044, 1882, 9670, 5782, 6710, 12590, 3246, 10334, 3257, 10645, 5333, 9013, 6733, 9805, 5421, 3427, 12515, 6483, 9779, 10891, 5003] : List Nat).map Nat.testBit)) = true := by decide +kernel

import PackingGyroFab.Checker
/- Written by python/test_packing_gyro_fab.py. The kernel recomputes every verdict. -/
namespace PackingGyroFab.Suite

/-! ### Genuine certificates -/

def lattice_square : LatticeCert 2 :=
  ⟨[[1, 0], [0, 1]], 1, [[-1, 0], [0, -1], [0, 1], [1, 0]], [1, 1], [[⟨1, [0, 1]⟩], [⟨1, [1, 0]⟩]], 1, 4, 1/16⟩
theorem lattice_square_verdict : lattice_square.faults = [] := by decide +kernel
theorem lattice_square_claim : lattice_square.Claim := lattice_square.sound (by decide) lattice_square_verdict

def lattice_hexagonal : LatticeCert 2 :=
  ⟨[[2, 1], [1, 2]], 2, [[-1, 0], [-1, 1], [0, -1], [0, 1], [1, -1], [1, 0]], [3/2, 3/2], [[⟨1/2, [1, 2]⟩],
     [⟨2, [1, 1/2]⟩]], 1, 6, 1/12⟩
theorem lattice_hexagonal_verdict : lattice_hexagonal.faults = [] := by decide +kernel
theorem lattice_hexagonal_claim : lattice_hexagonal.Claim := lattice_hexagonal.sound (by decide) lattice_hexagonal_verdict

def lattice_oblique : LatticeCert 2 :=
  ⟨[[5, 2], [2, 7]], 5, [[-1, 0], [1, 0]], [31/7, 31/5], [[⟨4/7, [1, 7/2]⟩], [⟨5, [1, 2/5]⟩]], 1, 2, 25/496⟩
theorem lattice_oblique_verdict : lattice_oblique.faults = [] := by decide +kernel
theorem lattice_oblique_claim : lattice_oblique.Claim := lattice_oblique.sound (by decide) lattice_oblique_verdict

def lattice_cubic : LatticeCert 3 :=
  ⟨[[1, 0, 0], [0, 1, 0], [0, 0, 1]], 1, [[-1, 0, 0], [0, -1, 0], [0, 0, -1], [0, 0, 1], [0, 1, 0], [1, 0, 0]],
     [1, 1, 1], [[⟨1, [0, 1, 0]⟩, ⟨1, [0, 0, 1]⟩], [⟨1, [1, 0, 0]⟩, ⟨1, [0, 0, 1]⟩], [⟨1, [1, 0, 0]⟩, ⟨1, [0,
     1, 0]⟩]], 1, 6, 1/64⟩
theorem lattice_cubic_verdict : lattice_cubic.faults = [] := by decide +kernel
theorem lattice_cubic_claim : lattice_cubic.Claim := lattice_cubic.sound (by decide) lattice_cubic_verdict

def lattice_face_centred : LatticeCert 3 :=
  ⟨[[2, 1, 1], [1, 2, 1], [1, 1, 2]], 2, [[-1, 0, 0], [-1, 0, 1], [-1, 1, 0], [0, -1, 0], [0, -1, 1], [0, 0,
     -1], [0, 0, 1], [0, 1, -1], [0, 1, 0], [1, -1, 0], [1, 0, -1], [1, 0, 0]], [4/3, 4/3, 4/3], [[⟨2/3, [1,
     3/2, 3/2]⟩, ⟨1/2, [0, 1, -1]⟩], [⟨2, [1, 1/2, 1/2]⟩, ⟨1/6, [0, 1, 3]⟩], [⟨2, [1, 1/2, 1/2]⟩, ⟨3/2, [0, 1,
     1/3]⟩]], 1, 12, 1/32⟩
theorem lattice_face_centred_verdict : lattice_face_centred.faults = [] := by decide +kernel
theorem lattice_face_centred_claim : lattice_face_centred.Claim := lattice_face_centred.sound (by decide) lattice_face_centred_verdict

def lattice_body_centred : LatticeCert 3 :=
  ⟨[[3, -1, -1], [-1, 3, -1], [-1, -1, 3]], 3, [[-1, -1, -1], [-1, 0, 0], [0, -1, 0], [0, 0, -1], [0, 0, 1],
     [0, 1, 0], [1, 0, 0], [1, 1, 1]], [2, 2, 2], [[⟨1, [1, -1, -1]⟩, ⟨2, [0, 1, -1]⟩], [⟨3, [1, -1/3, -1/3]⟩,
     ⟨2/3, [0, 1, -2]⟩], [⟨3, [1, -1/3, -1/3]⟩, ⟨8/3, [0, 1, -1/2]⟩]], 1, 8, 27/1024⟩
theorem lattice_body_centred_verdict : lattice_body_centred.faults = [] := by decide +kernel
theorem lattice_body_centred_claim : lattice_body_centred.Claim := lattice_body_centred.sound (by decide) lattice_body_centred_verdict

def lattice_stacked : LatticeCert 3 :=
  ⟨[[2, 1, 0], [1, 2, 0], [0, 0, 2]], 2, [[-1, 0, 0], [-1, 1, 0], [0, -1, 0], [0, 0, -1], [0, 0, 1], [0, 1, 0],
     [1, -1, 0], [1, 0, 0]], [3/2, 3/2, 2], [[⟨1/2, [1, 2, 0]⟩, ⟨2, [0, 0, 1]⟩], [⟨2, [1, 1/2, 0]⟩, ⟨2, [0, 0,
     1]⟩], [⟨2, [1, 1/2, 0]⟩, ⟨3/2, [0, 1, 0]⟩]], 1, 8, 1/48⟩
theorem lattice_stacked_verdict : lattice_stacked.faults = [] := by decide +kernel
theorem lattice_stacked_claim : lattice_stacked.Claim := lattice_stacked.sound (by decide) lattice_stacked_verdict

def lattice_loose : LatticeCert 3 :=
  ⟨[[20, 9, 9], [9, 20, 9], [9, 9, 20]], 20, [[-1, 0, 0], [0, -1, 0], [0, 0, -1], [0, 0, 1], [0, 1, 0], [1, 0,
     0]], [418/29, 418/29, 418/29], [[⟨162/29, [1, 29/18, 29/18]⟩, ⟨11/2, [0, 1, -1]⟩], [⟨20, [1, 9/20, 9/20]⟩,
     ⟨891/580, [0, 1, 29/9]⟩], [⟨20, [1, 9/20, 9/20]⟩, ⟨319/20, [0, 1, 9/29]⟩]], 1, 6, 125/4598⟩
theorem lattice_loose_verdict : lattice_loose.faults = [] := by decide +kernel
theorem lattice_loose_claim : lattice_loose.Claim := lattice_loose.sound (by decide) lattice_loose_verdict

def lattice_four : LatticeCert 4 :=
  ⟨[[2, -1, 0, 0], [-1, 2, -1, -1], [0, -1, 2, 0], [0, -1, 0, 2]], 2, [[-1, -2, -1, -1], [-1, -1, -1, -1], [-1,
     -1, -1, 0], [-1, -1, 0, -1], [-1, -1, 0, 0], [-1, 0, 0, 0], [0, -1, -1, -1], [0, -1, -1, 0], [0, -1, 0,
     -1], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, -1], [0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [0, 1, 0, 1],
     [0, 1, 1, 0], [0, 1, 1, 1], [1, 0, 0, 0], [1, 1, 0, 0], [1, 1, 0, 1], [1, 1, 1, 0], [1, 1, 1, 1], [1, 2,
     1, 1]], [1, 1/2, 1, 1], [[⟨1, [1, -1, 0, 0]⟩, ⟨1, [0, 1, -1, -1]⟩, ⟨1, [0, 0, 1, -1]⟩], [⟨2, [1, -1/2, 0,
     0]⟩, ⟨1, [0, 1, -1, -1]⟩, ⟨1, [0, 0, 1, -1]⟩], [⟨2, [1, -1/2, 0, 0]⟩, ⟨3/2, [0, 1, -2/3, -2/3]⟩, ⟨1/3, [0,
     0, 1, -2]⟩], [⟨2, [1, -1/2, 0, 0]⟩, ⟨3/2, [0, 1, -2/3, -2/3]⟩, ⟨4/3, [0, 0, 1, -1/2]⟩]], 2, 24, 1/64⟩
theorem lattice_four_verdict : lattice_four.faults = [] := by decide +kernel
theorem lattice_four_claim : lattice_four.Claim := lattice_four.sound (by decide) lattice_four_verdict

def contacts_hexagon : ContactsCert :=
  ⟨3, 4, [⟨2, 0⟩, ⟨1, 1⟩, ⟨-1, 1⟩, ⟨-2, 0⟩, ⟨-1, -1⟩, ⟨1, -1⟩], 6, true⟩
theorem contacts_hexagon_verdict : contacts_hexagon.faults = [] := by decide +kernel
theorem contacts_hexagon_claim : contacts_hexagon.Claim := contacts_hexagon.sound contacts_hexagon_verdict

def contacts_square : ContactsCert :=
  ⟨1, 1, [⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩], 4, false⟩
theorem contacts_square_verdict : contacts_square.faults = [] := by decide +kernel
theorem contacts_square_claim : contacts_square.Claim := contacts_square.sound contacts_square_verdict

def contacts_five : ContactsCert :=
  ⟨1, 1, [⟨1, 0⟩, ⟨7/25, 24/25⟩, ⟨-4/5, 3/5⟩, ⟨-4/5, -3/5⟩, ⟨5/13, -12/13⟩], 5, false⟩
theorem contacts_five_verdict : contacts_five.faults = [] := by decide +kernel
theorem contacts_five_claim : contacts_five.Claim := contacts_five.sound contacts_five_verdict

def bearing_fixed_outer : BearingCert :=
  ⟨2, 3, 5, 0, 2, -10⟩
theorem bearing_fixed_outer_verdict : bearing_fixed_outer.faults = [] := by decide +kernel
theorem bearing_fixed_outer_claim : bearing_fixed_outer.Claim := bearing_fixed_outer.sound bearing_fixed_outer_verdict

def bearing_still_cage : BearingCert :=
  ⟨3, 5, 5, -3, 0, -15⟩
theorem bearing_still_cage_verdict : bearing_still_cage.faults = [] := by decide +kernel
theorem bearing_still_cage_claim : bearing_still_cage.Claim := bearing_still_cage.sound bearing_still_cage_verdict

def bearing_both : BearingCert :=
  ⟨7/2, 5, 4, 1/2, 33/17, -23/3⟩
theorem bearing_both_verdict : bearing_both.faults = [] := by decide +kernel
theorem bearing_both_claim : bearing_both.Claim := bearing_both.sound bearing_both_verdict

def ring_three : RingCert :=
  ⟨5, 18/5, 28/27, 3, [⟨5, 0⟩, ⟨-3, 4⟩, ⟨-3, -4⟩], true⟩
theorem ring_three_verdict : ring_three.faults = [] := by decide +kernel
theorem ring_three_claim : ring_three.Claim := ring_three.sound ring_three_verdict

def ring_four : RingCert :=
  ⟨5, 7/2, 49/50, 4, [⟨5, 0⟩, ⟨0, 5⟩, ⟨-5, 0⟩, ⟨0, -5⟩], true⟩
theorem ring_four_verdict : ring_four.faults = [] := by decide +kernel
theorem ring_four_claim : ring_four.Claim := ring_four.sound ring_four_verdict

def ring_six : RingCert :=
  ⟨65, 32, 13/23, 6, [⟨65, 0⟩, ⟨33, 56⟩, ⟨-33, 56⟩, ⟨-65, 0⟩, ⟨-33, -56⟩, ⟨33, -56⟩], true⟩
theorem ring_six_verdict : ring_six.faults = [] := by decide +kernel
theorem ring_six_claim : ring_six.Claim := ring_six.sound ring_six_verdict

def ring_sparse : RingCert :=
  ⟨5, 2, 24/55, 7, [⟨5, 0⟩, ⟨3, 4⟩, ⟨-3, 4⟩, ⟨-5, 0⟩], false⟩
theorem ring_sparse_verdict : ring_sparse.faults = [] := by decide +kernel
theorem ring_sparse_claim : ring_sparse.Claim := ring_sparse.sound ring_sparse_verdict

def polygon_square : PolygonCert :=
  ⟨1, ⟨1, 0⟩, [⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩], [1/2, 1/2, 1/2, 1/2]⟩
theorem polygon_square_verdict : polygon_square.faults = [] := by decide +kernel
theorem polygon_square_claim : polygon_square.Claim := polygon_square.sound polygon_square_verdict

def polygon_twelve : PolygonCert :=
  ⟨5, ⟨5, 0⟩, [⟨4, 3⟩, ⟨3, 4⟩, ⟨0, 5⟩, ⟨-3, 4⟩, ⟨-4, 3⟩, ⟨-5, 0⟩, ⟨-4, -3⟩, ⟨-3, -4⟩, ⟨0, -5⟩, ⟨3, -4⟩, ⟨4,
     -3⟩], [5/2, 1/2, 5/2, 5/2, 1/2, 5/2, 5/2, 1/2, 5/2, 5/2, 1/2, 5/2]⟩
theorem polygon_twelve_verdict : polygon_twelve.faults = [] := by decide +kernel
theorem polygon_twelve_claim : polygon_twelve.Claim := polygon_twelve.sound polygon_twelve_verdict

def polygon_thirty_six : PolygonCert :=
  ⟨65, ⟨65, 0⟩, [⟨63, 16⟩, ⟨60, 25⟩, ⟨56, 33⟩, ⟨52, 39⟩, ⟨39, 52⟩, ⟨33, 56⟩, ⟨25, 60⟩, ⟨16, 63⟩, ⟨0, 65⟩, ⟨-16,
     63⟩, ⟨-25, 60⟩, ⟨-33, 56⟩, ⟨-39, 52⟩, ⟨-52, 39⟩, ⟨-56, 33⟩, ⟨-60, 25⟩, ⟨-63, 16⟩, ⟨-65, 0⟩, ⟨-63, -16⟩,
     ⟨-60, -25⟩, ⟨-56, -33⟩, ⟨-52, -39⟩, ⟨-39, -52⟩, ⟨-33, -56⟩, ⟨-25, -60⟩, ⟨-16, -63⟩, ⟨0, -65⟩, ⟨16, -63⟩,
     ⟨25, -60⟩, ⟨33, -56⟩, ⟨39, -52⟩, ⟨52, -39⟩, ⟨56, -33⟩, ⟨60, -25⟩, ⟨63, -16⟩], [65, 45/2, 20, 13, 169/2,
     13, 20, 45/2, 65, 65, 45/2, 20, 13, 169/2, 13, 20, 45/2, 65, 65, 45/2, 20, 13, 169/2, 13, 20, 45/2, 65,
     65, 45/2, 20, 13, 169/2, 13, 20, 45/2, 65]⟩
theorem polygon_thirty_six_verdict : polygon_thirty_six.faults = [] := by decide +kernel
theorem polygon_thirty_six_claim : polygon_thirty_six.Claim := polygon_thirty_six.sound polygon_thirty_six_verdict

/-! ### Tampered certificates -/

def bad_lattice_lopsided : LatticeCert 2 :=
  ⟨[[2, 2], [0, 2]], 2, [[-1, 0], [-1, 1], [0, -1], [0, 1], [1, -1], [1, 0]], [3/2, 3/2], [[⟨1/2, [1, 2]⟩],
     [⟨2, [1, 1/2]⟩]], 1, 6, 1/16⟩
theorem bad_lattice_lopsided_verdict : bad_lattice_lopsided.faults = [.gramNotSymmetric, .squaresMismatch] := by decide +kernel

def bad_lattice_zero_length : LatticeCert 2 :=
  ⟨[[2, 1], [1, 2]], 0, [], [3/2, 3/2], [[⟨1/2, [1, 2]⟩], [⟨2, [1, 1/2]⟩]], 1, 0, 0⟩
theorem bad_lattice_zero_length_verdict : bad_lattice_zero_length.faults = [.shortestNotPositive] := by decide +kernel

def bad_lattice_weight : LatticeCert 2 :=
  ⟨[[2, 1], [1, 2]], 2, [[-1, 0], [-1, 1], [0, -1], [0, 1], [1, -1], [1, 0]], [1/2, 3/2], [[⟨1/2, [1, 2]⟩, ⟨1,
     [1, 0]⟩], [⟨2, [1, 1/2]⟩]], 1, 6, 1/12⟩
theorem bad_lattice_weight_verdict : bad_lattice_weight.faults = [.weightTooSmall] := by decide +kernel

def bad_lattice_negative_square : LatticeCert 2 :=
  ⟨[[2, 1], [1, 2]], 2, [[-1, 0], [-1, 1], [0, -1], [0, 1], [1, -1], [1, 0]], [3/2, 3/2], [[⟨1/2, [1, 2]⟩, ⟨1,
     [1, 0]⟩, ⟨-1, [1, 0]⟩], [⟨2, [1, 1/2]⟩]], 1, 6, 1/12⟩
theorem bad_lattice_negative_square_verdict : bad_lattice_negative_square.faults = [.squareNegative] := by decide +kernel

def bad_lattice_squares : LatticeCert 2 :=
  ⟨[[2, 1], [1, 2]], 2, [[-1, 0], [-1, 1], [0, -1], [0, 1], [1, -1], [1, 0]], [3/2, 3/2], [[⟨3, [1, 2]⟩], [⟨2,
     [1, 1/2]⟩]], 1, 6, 1/12⟩
theorem bad_lattice_squares_verdict : bad_lattice_squares.faults = [.squaresMismatch] := by decide +kernel

def bad_lattice_five : LatticeCert 2 :=
  ⟨[[2, 1], [1, 2]], 2, [[-1, 0], [-1, 1], [0, -1], [0, 1], [1, -1]], [3/2, 3/2], [[⟨1/2, [1, 2]⟩], [⟨2, [1,
     1/2]⟩]], 1, 5, 1/12⟩
theorem bad_lattice_five_verdict : bad_lattice_five.faults = [.boxMismatch] := by decide +kernel

def bad_lattice_twice : LatticeCert 2 :=
  ⟨[[2, 1], [1, 2]], 2, [[-1, 0], [-1, 1], [0, -1], [0, 1], [1, -1], [1, 0], [1, 0]], [3/2, 3/2], [[⟨1/2, [1,
     2]⟩], [⟨2, [1, 1/2]⟩]], 1, 7, 1/12⟩
theorem bad_lattice_twice_verdict : bad_lattice_twice.faults = [.vectorRepeated] := by decide +kernel

def bad_lattice_origin : LatticeCert 2 :=
  ⟨[[2, 1], [1, 2]], 2, [[-1, 0], [-1, 1], [0, -1], [0, 1], [1, -1], [1, 0], [0, 0]], [3/2, 3/2], [[⟨1/2, [1,
     2]⟩], [⟨2, [1, 1/2]⟩]], 1, 7, 1/12⟩
theorem bad_lattice_origin_verdict : bad_lattice_origin.faults = [.zeroListed] := by decide +kernel

def bad_lattice_far : LatticeCert 2 :=
  ⟨[[2, 1], [1, 2]], 2, [[-1, 0], [-1, 1], [0, -1], [0, 1], [1, -1], [1, 0], [2, 0]], [3/2, 3/2], [[⟨1/2, [1,
     2]⟩], [⟨2, [1, 1/2]⟩]], 1, 7, 1/12⟩
theorem bad_lattice_far_verdict : bad_lattice_far.faults = [.vectorOutside] := by decide +kernel

def bad_lattice_contacts : LatticeCert 3 :=
  ⟨[[3, -1, -1], [-1, 3, -1], [-1, -1, 3]], 3, [[-1, -1, -1], [-1, 0, 0], [0, -1, 0], [0, 0, -1], [0, 0, 1],
     [0, 1, 0], [1, 0, 0], [1, 1, 1]], [2, 2, 2], [[⟨1, [1, -1, -1]⟩, ⟨2, [0, 1, -1]⟩], [⟨3, [1, -1/3, -1/3]⟩,
     ⟨2/3, [0, 1, -2]⟩], [⟨3, [1, -1/3, -1/3]⟩, ⟨8/3, [0, 1, -1/2]⟩]], 1, 12, 27/1024⟩
theorem bad_lattice_contacts_verdict : bad_lattice_contacts.faults = [.contactMismatch] := by decide +kernel

def bad_lattice_density : LatticeCert 3 :=
  ⟨[[3, -1, -1], [-1, 3, -1], [-1, -1, 3]], 3, [[-1, -1, -1], [-1, 0, 0], [0, -1, 0], [0, 0, -1], [0, 0, 1],
     [0, 1, 0], [1, 0, 0], [1, 1, 1]], [2, 2, 2], [[⟨1, [1, -1, -1]⟩, ⟨2, [0, 1, -1]⟩], [⟨3, [1, -1/3, -1/3]⟩,
     ⟨2/3, [0, 1, -2]⟩], [⟨3, [1, -1/3, -1/3]⟩, ⟨8/3, [0, 1, -1/2]⟩]], 1, 8, 1/32⟩
theorem bad_lattice_density_verdict : bad_lattice_density.faults = [.densityMismatch] := by decide +kernel

def bad_contacts_weight : ContactsCert :=
  ⟨-1, 1, [⟨1, 0⟩, ⟨-1, 0⟩], 2, false⟩
theorem bad_contacts_weight_verdict : bad_contacts_weight.faults = [.weightNegative] := by decide +kernel

def bad_contacts_length : ContactsCert :=
  ⟨1, 0, [], 0, false⟩
theorem bad_contacts_length_verdict : bad_contacts_length.faults = [.shortestNotPositive] := by decide +kernel

def bad_contacts_twice : ContactsCert :=
  ⟨1, 1, [⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩], 5, false⟩
theorem bad_contacts_twice_verdict : bad_contacts_twice.faults = [.vectorRepeated] := by decide +kernel

def bad_contacts_longer : ContactsCert :=
  ⟨1, 1, [⟨2, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩], 4, false⟩
theorem bad_contacts_longer_verdict : bad_contacts_longer.faults = [.lengthMismatch] := by decide +kernel

def bad_contacts_close : ContactsCert :=
  ⟨1, 1, [⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨3/5, 4/5⟩], 5, false⟩
theorem bad_contacts_close_verdict : bad_contacts_close.faults = [.tooClose] := by decide +kernel

def bad_contacts_count : ContactsCert :=
  ⟨1, 1, [⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩], 5, false⟩
theorem bad_contacts_count_verdict : bad_contacts_count.faults = [.contactMismatch] := by decide +kernel

def bad_contacts_verdict : ContactsCert :=
  ⟨1, 1, [⟨1, 0⟩, ⟨7/25, 24/25⟩, ⟨-4/5, 3/5⟩, ⟨-4/5, -3/5⟩, ⟨5/13, -12/13⟩], 5, true⟩
theorem bad_contacts_verdict_verdict : bad_contacts_verdict.faults = [.verdictMismatch] := by decide +kernel

def bad_bearing_radii : BearingCert :=
  ⟨3, 2, 0, 5, 2, -10⟩
theorem bad_bearing_radii_verdict : bad_bearing_radii.faults = [.radiiNotOrdered] := by decide +kernel

def bad_bearing_inner : BearingCert :=
  ⟨2, 3, 4, 0, 2, -10⟩
theorem bad_bearing_inner_verdict : bad_bearing_inner.faults = [.innerSlips] := by decide +kernel

def bad_bearing_outer : BearingCert :=
  ⟨2, 3, 5, 1, 2, -10⟩
theorem bad_bearing_outer_verdict : bad_bearing_outer.faults = [.outerSlips] := by decide +kernel

def bad_bearing_half : BearingCert :=
  ⟨2, 3, 5, 0, 5/2, -10⟩
theorem bad_bearing_half_verdict : bad_bearing_half.faults = [.innerSlips, .outerSlips] := by decide +kernel

def bad_ring_radii : RingCert :=
  ⟨5, 5, 49/50, 4, [⟨5, 0⟩], false⟩
theorem bad_ring_radii_verdict : bad_ring_radii.faults = [.radiiNotOrdered] := by decide +kernel

def bad_ring_flat : RingCert :=
  ⟨5, 7/2, 0, 4, [⟨5, 0⟩, ⟨0, 5⟩, ⟨-5, 0⟩, ⟨0, -5⟩], true⟩
theorem bad_ring_flat_verdict : bad_ring_flat.faults = [.slopeNotPositive, .markMissing] := by decide +kernel

def bad_ring_steep : RingCert :=
  ⟨5, 7/2, 99/100, 4, [⟨5, 0⟩, ⟨0, 5⟩, ⟨-5, 0⟩, ⟨0, -5⟩], true⟩
theorem bad_ring_steep_verdict : bad_ring_steep.faults = [.slopeTooLarge] := by decide +kernel

def bad_ring_five : RingCert :=
  ⟨5, 7/2, 49/50, 5, [⟨5, 0⟩, ⟨0, 5⟩, ⟨-5, 0⟩, ⟨0, -5⟩], false⟩
theorem bad_ring_five_verdict : bad_ring_five.faults = [.markPassed, .markMissing] := by decide +kernel

def bad_ring_only_three : RingCert :=
  ⟨5, 7/2, 49/50, 3, [⟨5, 0⟩, ⟨0, 5⟩, ⟨-5, 0⟩, ⟨0, -5⟩], false⟩
theorem bad_ring_only_three_verdict : bad_ring_only_three.faults = [.markMissing] := by decide +kernel

def bad_ring_twice : RingCert :=
  ⟨5, 7/2, 49/50, 4, [⟨5, 0⟩, ⟨0, 5⟩, ⟨-5, 0⟩, ⟨0, -5⟩, ⟨5, 0⟩], false⟩
theorem bad_ring_twice_verdict : bad_ring_twice.faults = [.centreRepeated] := by decide +kernel

def bad_ring_off_circle : RingCert :=
  ⟨5, 7/2, 49/50, 4, [⟨6, 0⟩, ⟨0, 5⟩, ⟨-5, 0⟩, ⟨0, -5⟩], true⟩
theorem bad_ring_off_circle_verdict : bad_ring_off_circle.faults = [.centreOffCircle] := by decide +kernel

def bad_ring_overlap : RingCert :=
  ⟨5, 7/2, 49/50, 4, [⟨4, 3⟩, ⟨0, 5⟩, ⟨-5, 0⟩, ⟨0, -5⟩], true⟩
theorem bad_ring_overlap_verdict : bad_ring_overlap.faults = [.ballsOverlap] := by decide +kernel

def bad_ring_verdict : RingCert :=
  ⟨5, 2, 24/55, 7, [⟨5, 0⟩, ⟨3, 4⟩, ⟨-3, 4⟩, ⟨-5, 0⟩], true⟩
theorem bad_ring_verdict_verdict : bad_ring_verdict.faults = [.verdictMismatch] := by decide +kernel

def bad_polygon_off : PolygonCert :=
  ⟨1, ⟨2, 0⟩, [⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩], [5/4, 1/2, 1/2, 5/4]⟩
theorem bad_polygon_off_verdict : bad_polygon_off.faults = [.cornerOffCircle] := by decide +kernel

def bad_polygon_twice : PolygonCert :=
  ⟨1, ⟨1, 0⟩, [⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩], [0, 1/2, 1/2, 1/2, 1/2]⟩
theorem bad_polygon_twice_verdict : bad_polygon_twice.faults = [.edgeEmpty] := by decide +kernel

def bad_polygon_smooth : PolygonCert :=
  ⟨1, ⟨1, 0⟩, [⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩], [0, 0, 0, 0]⟩
theorem bad_polygon_smooth_verdict : bad_polygon_smooth.faults = [.deficitMismatch] := by decide +kernel

end PackingGyroFab.Suite

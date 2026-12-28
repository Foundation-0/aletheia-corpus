import CodingHomology.Checker
/-
Named codes and complexes with their exact parameters, and examples that show where the bounds are sharp, where they
leave a gap, and where a common statement needs a condition.
-/
namespace CodingHomology

/-! ### The Hamming code and its relatives -/

/-- The check matrix of the Hamming code, with the numbers 1 to 7 in binary as columns, written as rows. -/
def hammingRows : List Nat := [85, 102, 120]
/-- Generators of the Hamming code. -/
def hammingWords : List Nat := [97, 82, 52, 120]

/-- A matrix is the grid of a list of rows if all entries agree. -/
theorem rows_agree {m n : Nat} {A : Mat F2 m n} (l : List Nat) (hl : l.length = m)
    (h : ∀ (i : Fin m) (j : Fin n), A i j = bits n (l.getD i.val 0) j) (i : Fin m) : A i = bits n (l[i.val]'(hl ▸ i.isLt)) := by
  funext j; rw [h, getD_lt _ (hl ▸ i.isLt)]

theorem hamming_grid : fanoMatrix F2 = (grid 7 hammingRows : Mat F2 3 7) :=
  funext (rows_agree (m := 3) (n := 7) (A := fanoMatrix F2) hammingRows rfl (by decide +kernel))

/-- The Hamming code is a `[7, 4, 3]` code. -/
theorem hamming_code : IsCode (Ker (fanoMatrix F2)) 4 3 := by
  rw [hamming_grid]; exact CodeCert.sound (c := ⟨7, hammingRows, 4, 3, 7⟩) (by decide +kernel)

/-- The Hamming code is perfect: every vector is within distance 1 of exactly one word. -/
theorem hamming_perfect (v : Vec F2 7) : ∃ w, (Ker (fanoMatrix F2) w ∧ dist v w ≤ 1) ∧
    ∀ w', Ker (fanoMatrix F2) w' → dist v w' ≤ 1 → w' = w := by
  rw [hamming_grid]; exact (PerfectCert.sound (c := ⟨7, hammingRows, 1⟩) (by decide +kernel)).2 v

theorem hamming_generated (v : Vec F2 7) : Span (grid 7 hammingWords) v ↔ Ker (fanoMatrix F2) v := by
  rw [hamming_grid]; exact DualCert.sound (c := ⟨7, hammingWords, hammingRows⟩) (by decide +kernel) v

/-- The dual of the Hamming code is the simplex code, a `[7, 3, 4]` code. -/
theorem simplex_code : IsCode (Dual (Ker (fanoMatrix F2))) 3 4 := by
  have h : Dual (Ker (fanoMatrix F2)) = Ker (grid 7 hammingWords) := funext fun v => propext (by
    rw [show Ker (fanoMatrix F2) = Span (grid 7 hammingWords) from funext fun v => propext (hamming_generated v).symm]
    exact dual_span _ v)
  rw [h]; exact CodeCert.sound (c := ⟨7, hammingWords, 3, 4, 85⟩) (by decide +kernel)

open Classical in
/-- The weights of the Hamming code are `1, 7, 7, 1` at 0, 3, 4, 7, and those of the simplex code are `1, 7` at 0, 4. The
second list follows from the first by the MacWilliams identity. -/
theorem hamming_simplex_weights (i : Nat) (hi : i ≤ 7) :
    weights (Span (grid 7 hammingWords)) i = [1, 0, 0, 7, 7, 0, 0, 1].getD i 0 ∧
      weights (Dual (Span (grid 7 hammingWords))) i = [1, 0, 0, 0, 7, 0, 0, 0].getD i 0 :=
  (WeightsCert.sound (c := ⟨7, hammingWords, [1, 0, 0, 7, 7, 0, 0, 1], [1, 0, 0, 0, 7, 0, 0, 0]⟩) (by decide +kernel)).2 i hi

/-- The rows of the extended Hamming code: all ones, and the binary digits of the places 0 to 7. This is the Reed-Muller
code of order 1 and length 8. -/
def extendedRows : List Nat := [255, 170, 204, 240]

/-- **The extended Hamming code is a self-dual `[8, 4, 4]` code.** -/
theorem extended_hamming : IsCode (Ker (grid 8 extendedRows)) 4 4 ∧ SelfDual (Ker (grid 8 extendedRows)) := by
  refine ⟨CodeCert.sound (c := ⟨8, extendedRows, 4, 4, 15⟩) (by decide +kernel), ?_⟩
  have h := SelfDualCert.sound (c := ⟨8, extendedRows⟩) (by decide +kernel)
  have e : Span (grid 8 extendedRows) = Ker (grid 8 extendedRows) := funext fun v => propext ((h v).trans (dual_span _ v))
  exact e ▸ h

open Classical in
/-- Its weights are `1, 14, 1` at 0, 4, 8, and the MacWilliams identity returns the same list. -/
theorem extended_weights (i : Nat) (hi : i ≤ 8) :
    weights (Span (grid 8 extendedRows)) i = [1, 0, 0, 0, 14, 0, 0, 0, 1].getD i 0 ∧
      weights (Dual (Span (grid 8 extendedRows))) i = [1, 0, 0, 0, 14, 0, 0, 0, 1].getD i 0 :=
  (WeightsCert.sound (c := ⟨8, extendedRows, [1, 0, 0, 0, 14, 0, 0, 0, 1], [1, 0, 0, 0, 14, 0, 0, 0, 1]⟩) (by decide +kernel)).2 i hi

/-- The Reed-Muller code of order 1 and length 16. -/
def reedMullerRows : List Nat := [65535, 43690, 52428, 61680, 65280]

/-- It is a self-orthogonal `[16, 5, 8]` code, and it is not self-dual. -/
theorem reed_muller : IsCode (Span (grid 16 reedMullerRows)) 5 8 ∧ SelfOrthogonal (Span (grid 16 reedMullerRows)) ∧
    ¬ SelfDual (Span (grid 16 reedMullerRows)) := by
  have hk : HasDim (Span (grid 16 reedMullerRows)) 5 := by
    have := rank_tr (rank_grid 16 reedMullerRows)
    rwa [show rank 16 reedMullerRows = 5 by decide +kernel] at this
  refine ⟨⟨im_subspace _, hk, span_distance (by decide +kernel), bits 16 255, ?_, by decide, by decide⟩,
    (selfOrthogonal_iff _).2 (orthogonal_iff.1 (by decide +kernel)), fun h => ?_⟩
  · exact inSpan_iff.1 (by decide +kernel)
  · have := ((selfDual_iff hk).1 h).2; omega

/-! ### The Golay code -/

/-- Checks of the binary Golay code. -/
def golayRows : List Nat :=
  [2422785, 4845570, 3610628, 7221256, 7903248, 5621792, 1009728, 2019456, 4038912, 8077824, 5405696]

theorem golay_claim : PerfectCert.Claim ⟨23, golayRows, 3⟩ :=
  PerfectCert.sound (c := ⟨23, golayRows, 3⟩) (by decide +kernel)

/-- The Golay code is a `[23, 12, 7]` code. -/
theorem golay_code : IsCode (Ker (grid 23 golayRows)) 12 7 := by
  have hk := ker_grid 23 golayRows
  rw [show 23 - rank 23 golayRows = 12 by decide +kernel] at hk
  exact ⟨ker_subspace _, hk, golay_claim.1, bits 23 3189, inKer_iff.1 (by decide +kernel), by decide, by decide⟩

/-- **The Golay code is perfect**: every vector of length 23 is within distance 3 of exactly one word. -/
theorem golay_perfect (v : Vec F2 23) : ∃ w, (Ker (grid 23 golayRows) w ∧ dist v w ≤ 3) ∧
    ∀ w', Ker (grid 23 golayRows) w' → dist v w' ≤ 3 → w' = w := golay_claim.2 v

/-- Generators of the extended Golay code. -/
def extendedGolayRows : List Nat :=
  [8391797, 8394986, 8401364, 8414120, 8439632, 8490656, 8592704, 8796800, 9204992, 10021376, 11654144, 14919680]

/-- The extended Golay code is a self-dual `[24, 12, 8]` code. -/
theorem extended_golay : IsCode (Span (grid 24 extendedGolayRows)) 12 8 ∧ SelfDual (Span (grid 24 extendedGolayRows)) := by
  have hk : HasDim (Span (grid 24 extendedGolayRows)) 12 := by
    have := rank_tr (rank_grid 24 extendedGolayRows)
    rwa [show rank 24 extendedGolayRows = 12 by decide +kernel] at this
  exact ⟨⟨im_subspace _, hk, span_distance (by decide +kernel), bits 24 8391797, inSpan_iff.1 (by decide +kernel), by decide, by decide⟩,
    SelfDualCert.sound (c := ⟨24, extendedGolayRows⟩) (by decide +kernel)⟩

/-! ### Where the bounds are sharp, and where they are not -/

/-- The Hamming bound is an equality for the `[7, 4, 3]` and the `[23, 12, 7]` code. -/
theorem hamming_sharp : 2 ^ 4 * ball 7 1 = 2 ^ 7 ∧ 2 ^ 12 * ball 23 3 = 2 ^ 23 := by
  rw [← ballOf_eq, ← ballOf_eq]; decide +kernel

/-- It is strict for the `[6, 3, 3]` and the `[8, 4, 4]` code. -/
theorem hamming_slack : (∃ C : Vec F2 6 → Prop, IsCode C 3 3) ∧ 2 ^ 3 * ball 6 1 < 2 ^ 6 ∧
    (∃ C : Vec F2 8 → Prop, IsCode C 4 4) ∧ 2 ^ 4 * ball 8 1 < 2 ^ 8 :=
  ⟨⟨_, CodeCert.sound (c := ⟨6, [11, 21, 38], 3, 3, 7⟩) (by decide +kernel)⟩, by decide, ⟨_, extended_hamming.1⟩, by decide⟩

/-- **The Plotkin bound is an equality** for the simplex code with 8 words and for the 12 words of length 11 and distance 6
from the Hadamard matrix of order 12. The second code has 12 words, so it is not linear. -/
theorem plotkin_sharp : 2 ^ 3 = 2 * (4 / (2 * 4 - 7)) ∧
    ∃ L : List (Vec F2 11), Separated 6 L ∧ L.length = 12 ∧ L.length = 2 * (6 / (2 * 6 - 11)) :=
  ⟨by decide, [0, 1477, 907, 1814, 1581, 1115, 183, 366, 732, 1464, 881, 1762].map (bits 11),
    apart_iff.1 (by decide +kernel), rfl, rfl⟩

/-- The Plotkin bound needs `d ≤ n`: a single word of length 1 has separation 5, and the formula gives 0. -/
theorem plotkin_needs_length : Separated 5 [(0 : Vec F2 1)] ∧ 1 < 2 * 5 ∧ ¬ [(0 : Vec F2 1)].length ≤ 2 * (5 / (2 * 5 - 1)) :=
  ⟨List.pairwise_singleton _ _, by decide, by decide⟩

/-- The parameters `[6, 3, 4]` pass the Singleton and the Hamming bound and fail the Plotkin bound. -/
theorem only_plotkin : 3 + 4 ≤ 6 + 1 ∧ 2 ^ 3 * ball 6 1 ≤ 2 ^ 6 ∧ ∀ C : Vec F2 6 → Prop, ¬ IsCode C 3 4 :=
  ⟨by decide, by decide, (ExcludedCert.sound (c := ⟨6, 3, 4, .plotkin⟩) (by decide +kernel)).2⟩

/-- The parameters `[7, 5, 3]` pass the Singleton bound, are outside the Plotkin range and fail the Hamming bound. -/
theorem only_hamming : 5 + 3 ≤ 7 + 1 ∧ ¬ 7 < 2 * 3 ∧ ∀ C : Vec F2 7 → Prop, ¬ IsCode C 5 3 :=
  ⟨by decide, by decide, (ExcludedCert.sound (c := ⟨7, 5, 3, .hamming⟩) (by decide +kernel)).2⟩

/-- **Guarantee and ceilings for length 7 and distance 3.** Gilbert and Varshamov promise 5 words, the greedy code has 16,
the Hamming bound allows 16 and the Singleton bound 32. -/
theorem greedy_seven : (2 ^ 7 + ball 7 2 - 1) / ball 7 2 = 5 ∧ (greedy 7 3).length = 16 ∧ 2 ^ 7 / ball 7 1 = 16 ∧
    2 ^ (7 + 1 - 3) = 32 := ⟨by decide, by decide +kernel, by decide, by decide⟩

/-- For length 6 and distance 4 the promise is 2 words, the greedy code has 4, and the Plotkin bound allows 4. -/
theorem greedy_six : (2 ^ 6 + ball 6 3 - 1) / ball 6 3 = 2 ∧ (greedy 6 4).length = 4 ∧ 2 * (4 / (2 * 4 - 6)) = 4 :=
  ⟨by decide, by decide +kernel, by decide⟩

/-! ### Complexes -/

/-- **The complex of the Hamming code** has the parameters `[[7, 1, 3]]`, and both distances are 3. -/
theorem steane : IsCss (fanoMatrix F2) (fanoMatrix F2) 1 3 ∧ CycleDist (fanoMatrix F2) (fanoMatrix F2) 3 := by
  rw [hamming_grid]
  have h := DistanceCert.sound (c := ⟨7, hammingRows, hammingRows, 1, 3, 3, 7, 7⟩) (by decide +kernel)
  exact ⟨DistanceCert.css _ h rfl, h.2.2.1⟩

/-- The checks of Shor's code: two of weight 6 and six of weight 2. -/
def shorX : List Nat := [63, 504]
def shorZ : List Nat := [3, 6, 24, 48, 192, 384]

/-- **Shor's code** has the parameters `[[9, 1, 3]]`, and both distances are 3. -/
theorem shor : IsCss (grid 9 shorX) (grid 9 shorZ) 1 3 ∧ CycleDist (grid 9 shorX) (grid 9 shorZ) 3 ∧
    CycleDist (grid 9 shorZ) (grid 9 shorX) 3 := by
  have h := DistanceCert.sound (c := ⟨9, shorX, shorZ, 1, 3, 3, 73, 7⟩) (by decide +kernel)
  exact ⟨DistanceCert.css _ h rfl, h.2.2.1, h.2.2.2⟩

/-- The edges and vertices of the torus with 2 by 2 squares: `[[8, 2, 2]]`. -/
theorem toric_two : IsCss (productX (ring F2 1) (ring F2 1)) (productZ (ring F2 1) (ring F2 1)) 2 2 := toric 1

/-- The torus with 3 by 3 squares: `[[18, 2, 3]]`. -/
theorem toric_three : IsCss (productX (ring F2 2) (ring F2 2)) (productZ (ring F2 2) (ring F2 2)) 2 3 := toric 2

def torusTwoX : List Nat := [53, 58, 197, 202]
def torusTwoZ : List Nat := [83, 163, 92, 172]
def torusThreeX : List Nat := [2569, 1554, 3108, 20552, 12432, 24864, 163905, 98434, 196868]
def torusThreeZ : List Nat := [33283, 66566, 133125, 4632, 9264, 18472, 37056, 74112, 147776]

theorem torus_two_grid : productX (ring F2 1) (ring F2 1) = (grid 8 torusTwoX : Mat F2 4 8) ∧
    productZ (ring F2 1) (ring F2 1) = (grid 8 torusTwoZ : Mat F2 4 8) :=
  ⟨funext (rows_agree (m := 4) (n := 8) torusTwoX rfl (by decide +kernel)),
    funext (rows_agree (m := 4) (n := 8) torusTwoZ rfl (by decide +kernel))⟩
theorem torus_three_grid : productX (ring F2 2) (ring F2 2) = (grid 18 torusThreeX : Mat F2 9 18) ∧
    productZ (ring F2 2) (ring F2 2) = (grid 18 torusThreeZ : Mat F2 9 18) :=
  ⟨funext (rows_agree (m := 9) (n := 18) torusThreeX rfl (by decide +kernel)),
    funext (rows_agree (m := 9) (n := 18) torusThreeZ rfl (by decide +kernel))⟩

/-- **A basis of cycles on the small torus**: the edge sets `{0, 2}` and `{4, 5}` run once around in the two directions. -/
theorem torus_two_basis : HomologyBasis (productX (ring F2 1) (ring F2 1)) (productZ (ring F2 1) (ring F2 1)) (grid 8 [5, 48]) := by
  rw [torus_two_grid.1, torus_two_grid.2]
  exact (BasisCert.sound (c := ⟨8, torusTwoX, torusTwoZ, [5, 48]⟩) (by decide +kernel)).2

/-- **A basis of cycles on the torus of size 3**: the edge sets `{0, 3, 6}` and `{9, 10, 11}`. -/
theorem torus_three_basis :
    HomologyBasis (productX (ring F2 2) (ring F2 2)) (productZ (ring F2 2) (ring F2 2)) (grid 18 [73, 3584]) := by
  rw [torus_three_grid.1, torus_three_grid.2]
  exact (BasisCert.sound (c := ⟨18, torusThreeX, torusThreeZ, [73, 3584]⟩) (by decide +kernel)).2

/-- **Weight does not make a cycle nontrivial.** On the torus of size 3 the sum of two neighbouring squares is a cycle of
weight 6, twice the distance, and it is a boundary. -/
theorem heavy_and_trivial : Cycle (grid 18 torusThreeX) (bits 18 99845) ∧ wt (bits 18 99845) = 6 ∧
    Boundary (grid 18 torusThreeZ) (bits 18 99845) ∧ ¬ Nontrivial (grid 18 torusThreeX) (grid 18 torusThreeZ) (bits 18 99845) := by
  have h := FillingCert.sound (c := ⟨18, torusThreeZ, 99845, 3⟩) (by decide +kernel)
  exact ⟨inKer_iff.1 (by decide +kernel), by decide, h.1, h.2 _ _⟩

/-- **Two good codes need not form a complex.** The check matrix of the Hamming code and the same matrix with the columns
in cyclic order 1, 2, 3, 4, 5, 6, 0 clash: a row of the second is a boundary that is not a cycle. -/
theorem shifted_hamming_clash : ¬ IsComplex (grid 7 hammingRows) (grid 7 [106, 51, 60]) ∧
    ∃ v, Boundary (grid 7 [106, 51, 60]) v ∧ ¬ Cycle (grid 7 hammingRows) v :=
  ClashCert.sound (c := ⟨7, hammingRows, [106, 51, 60], 0, 0⟩) (by decide +kernel)

/-- **Hamming code times repetition code**: `[[27, 4, 3]]`. -/
theorem hamming_times_repetition : IsCss (productX (fanoMatrix F2) (path F2 2)) (productZ (fanoMatrix F2) (path F2 2)) 4 3 := by
  refine times_path hamming_code ?_
  rw [hamming_grid]
  have := rank_grid 7 hammingRows
  rwa [show rank 7 hammingRows = 3 by decide +kernel] at this

/-- The product of the Hamming code with a ring of 3 places has homology of dimension 4 as well, on 30 places. -/
theorem hamming_times_ring : Homology (productX (fanoMatrix F2) (ring F2 2)) (productZ (fanoMatrix F2) (ring F2 2)) 4 := by
  have hr : Rank (fanoMatrix F2) 3 := by
    rw [hamming_grid]
    have := rank_grid 7 hammingRows
    rwa [show rank 7 hammingRows = 3 by decide +kernel] at this
  have h1 : HasDim (Ker (ring F2 2)) 1 := (HasDim.congr ring_ker).2 (repetition 3 (by omega)).dim
  have h2 : HasDim (Ker (tr (ring F2 2))) 1 := (HasDim.congr ring_tr_ker).2 (repetition 3 (by omega)).dim
  exact kunneth (ker_dim hr) h1 (ker_dim (rank_tr hr)) h2

/-! ### Bit flipping -/

/-- Nine checks on 12 places, every place in 4 checks. -/
def stallRows : List Nat := [3595, 427, 773, 1137, 2866, 1222, 728, 3476, 2156]

/-- **Flipping stalls on a cycle of length 4.** The code has the parameters `[12, 4, 5]`, so the syndrome determines
every error of weight 2. Two errors at the places 0 and 1, which share two checks, stop the flipping at once. A single error is corrected in one round. -/
theorem stall : IsCode (Ker (grid 12 stallRows)) 4 5 ∧ (∀ j, degree (grid 12 stallRows) j = 4) ∧
    FourCycle (grid 12 stallRows) ⟨0, by decide⟩ ⟨1, by decide⟩ 0 1 ∧ Stalled (grid 12 stallRows) (bits 12 3) ∧
    (∀ x, mv (grid 12 stallRows) x = mv (grid 12 stallRows) (bits 12 3) → wt x ≤ 2 → x = bits 12 3) ∧
    ∀ i, flip (grid 12 stallRows) (unit i) = 0 := by
  have h := StallCert.sound (c := ⟨12, stallRows, 5, 3⟩) (by decide +kernel)
  exact ⟨CodeCert.sound (c := ⟨12, stallRows, 4, 5, 566⟩) (by decide +kernel), by decide +kernel, by decide, h.2.1, h.2.2, by decide +kernel⟩

/-- The points and lines of the projective plane of order 4: line `i` contains the points `i + {0, 1, 4, 14, 16}`
modulo 21. -/
def planeFourRows : List Nat :=
  [81939, 163878, 327756, 655512, 1311024, 524897, 1049794, 2437, 4874, 9748, 19496, 38992, 77984, 155968, 311936,
   623872, 1247744, 398337, 796674, 1593348, 1089545]

/-- **Without cycles of length 4 flipping succeeds.** In the plane of order 4 one round corrects every pattern of at most 2
errors on 21 places. -/
theorem plane_recovers : GirthGe (grid 21 planeFourRows) 6 ∧ ∀ w e, Ker (grid 21 planeFourRows) w → wt e ≤ 2 →
    flip (grid 21 planeFourRows) (w + e) = w := OneRoundCert.sound (c := ⟨21, planeFourRows, 2⟩) (by decide +kernel)

/-- **Girth 6 alone is not enough.** The ring of 5 checks on 5 places has no cycle shorter than 10, and its code is the
repetition code with distance 5. Two neighbouring errors stall, because every place is in only 2 checks. -/
theorem girth_not_enough : GirthGe (grid 5 [3, 6, 12, 24, 17]) 6 ∧ IsCode (Ker (grid 5 [3, 6, 12, 24, 17])) 1 5 ∧
    Stalled (grid 5 [3, 6, 12, 24, 17]) (bits 5 6) :=
  ⟨linearRows_iff.1 (by decide +kernel), CodeCert.sound (c := ⟨5, [3, 6, 12, 24, 17], 1, 5, 31⟩) (by decide +kernel), by decide +kernel⟩

end CodingHomology

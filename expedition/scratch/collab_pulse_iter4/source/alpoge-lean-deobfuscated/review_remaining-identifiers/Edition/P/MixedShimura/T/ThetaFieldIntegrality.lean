/- Reading edition
Bounds upper coordinates of bounded Witt indices, reduces lattice points to a finite
representative box via theta shift rules, and describes Galois conjugates of truncated
theta values to prove theta-field integrality.
-/

import P.MixedShimura.I.IntegralThetaValueBounds

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.K
open Matrix Complex Siegel2
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit intToComplex IsCharacteristicCover)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel diagonalEqualizer HasPermutationExpansion Control encodedChartWitness one_le_two_pow2)
open Siegel2.uniformHeightOrSubspace.I (boundedPoly_prod)
open MvPolynomial (aeval)
variable {g r M m : ℕ}

theorem exists_covering_polynomial_relation {F : Type} [Field F] {I : RefinementWitness g r M m} {C X D : ℕ} {ξ : Fin m → F} {t : CaseIndex g r M} (h : Is I C X ξ t)
    {Q : MvPolynomial (Fin m) ℤ} (sQ : HasPermutationExpansion Q X (2 ^ X)) (hD : 2 * (X * X) + 2 * X + 1 + Fintype.card (PreservesUpper g r M) ≤ D)
    (b : Bool) : ∃ U, isCoveringSet U ∧ ∀ c ∈ U, ∃ f, HasPermutationExpansion f D (2 ^ D) ∧
      ξ (cond b I.u' I.u c) * aeval ξ f = cond t.isLeft 1 (ξ I.z * aeval ξ Q) ^ X := by
  classical
  have x := HasPermutationExpansion.X (σ := Fin m)
  rcases t with ⟨U, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, -⟩ := h
    refine ⟨U, h1, fun c hc => ⟨_, ((x (cond b I.χ' I.χ)).mul (boundedPoly_prod (U.erase c) (cond b I.u' I.u))).mono
      (by have := Finset.card_le_univ (U.erase c); omega) (by simpa using one_le_two_pow2 D), ?_⟩⟩
    simp only [map_mul, map_prod, MvPolynomial.aeval_X]
    rw [mul_left_comm, Finset.mul_prod_erase U (fun c => ξ (cond b I.u' I.u c)) hc]
    cases b
    exacts [h2.trans (one_pow X).symm, h3.trans (one_pow X).symm]
  · obtain ⟨-, h2, h3, -, h5, -, h7, ⟨U, hUSpec, hUProp⟩, -⟩ := h
    refine ⟨U, hUSpec, fun c hc => ?_⟩
    obtain ⟨e1, e2⟩ := h7 c (Finset.disjoint_left.1 hUProp hc)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (h3 c)
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h2.ne'
    have := h3 (none, c₁)
    refine ⟨_, (((((x (I.u c)).pow s).mul (x (I.ρ' c))).mul ((x I.z).pow k)).mul (sQ.pow X)).mono (by omega)
      (by simpa using ((Control.htPos2 X).pow (le_refl X)).le (b := D) (by omega)), ?_⟩
    have hCondEq : ξ (cond b I.u' I.u c) = ξ (I.u c) := by cases b; exacts [rfl, h5 c]
    simp only [map_mul, map_pow, MvPolynomial.aeval_X, hCondEq, Sum.isLeft_inr, cond_false, mul_pow]
    rw [hs, pow_succ] at e1
    have hPowSplit : ξ I.z ^ X = ξ I.z ^ a c * ξ I.z ^ k := by rw [← pow_add, ← hk]
    rw [hPowSplit]
    linear_combination ξ (I.ρ' c) * ξ I.z ^ k * aeval ξ Q ^ X * e1 + ξ I.z ^ a c * ξ I.z ^ k * aeval ξ Q ^ X * e2

theorem abs_upper_coord_le {L : ℕ} {a : AuxVar2 (g + r)} (h : BoundedWittIndex L a) (j : Fin r) : |a (.inr (Fin.natAdd g j))| ≤ 4 * L := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  have : b (.inr (Fin.natAdd g j)) = μ ∨ b (.inr (Fin.natAdd g j)) = 0 := by
    have h := h2 j
    have : pairIndicator o j = 1 ∨ pairIndicator o j = 0 := by
      cases o with
      | none => exact .inr rfl
      | some p => exact ite_eq_or_eq _ _ _
    rcases this with e | e <;> rw [e] at h
    exacts [.inl (by exact_mod_cast h.trans (mul_one _)), .inr (by exact_mod_cast h.trans (mul_zero _))]
  rw [h3, abs_mul]
  rcases this with e | e <;> rw [e]
  · exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  · simp
theorem sum_abs_upper_coord_le {L : ℕ} {a : AuxVar2 (g + r)} (h : BoundedWittIndex L a) : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r := by
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => abs_upper_coord_le h j
theorem bounded_witt_index_smul {L : ℕ} {a : AuxVar2 (g + r)} (h : BoundedWittIndex L a) (q : ℕ) : BoundedWittIndex (q * L) ((q : ℤ) • a) := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  refine ⟨(q : ℤ) • b, ⟨o, q * μ, ?_, fun j => by simp [h2, mul_assoc]⟩, fun j => by simp [h3, mul_left_comm]⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)

theorem shift {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : AuxVar2 (g + r) → F} (S : ThetaValueAxioms h ζ u) (d d' : ℤ)
    {a b : AuxVar2 (g + r)} (h1 : ∀ j, a (.inr (Fin.natAdd g j)) = b (.inr (Fin.natAdd g j)))
    (h2 : ∀ i, 2 * h * d' ∣ prob a i - prob b i) (h3 : ∀ j, d ∣ a (.inl (Fin.natAdd g j)) - b (.inl (Fin.natAdd g j))) :
    ∃ n n', u a = ζ (d * n + 2 * h * d' * n') * u b := by
  choose η hη using h2
  choose k hk using h3
  obtain ⟨n, hn⟩ := exists_phase_of_low_shift S d k (b + (2 * h) • toGeometricPoint3 (d' • η))
  refine ⟨n, 2 * h * d' * signMatrix η + toFamily2 (toGeometricPoint3 η) b, Eq.trans (congrArg u ?_) (hn.trans ?_)⟩
  · refine ext_of_four_parts (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i => by simp [low, h1]
    · simpa [prob, low, Pi.single_apply, cast_add_ne_nat_add3, mul_assoc, sub_eq_iff_eq_add'] using hη (.inl i)
    · simpa [prob, low, mul_assoc, sub_eq_iff_eq_add'] using hη (.inr i)
    · simpa [low, Pi.single_apply, sub_eq_iff_eq_add'] using hk i
  · rw [S.remaining_condition, ← mul_assoc, ← S.pure.map_add_mul2, ValuationGaloisDescent.signMatrix_smul, embed_zsmul, ValuationGaloisDescent.pairing_smul_left4]
    congr 2; ring

abbrev AuxBoxIndex (g r L : ℕ) := (SymplecticIndex g → Fin (4 * L)) × (Fin r → Fin (8 * L + 1))
def boxIndexToAuxVar {L : ℕ} (d : AuxBoxIndex g r L) : AuxVar2 (g + r) := up (fun j => (d.2 j : ℕ) - 4 * L) + toGeometricPoint3 fun i => ((d.1 i : ℕ) : ℤ)
theorem exists_box_representative2 {F : Type} [CommRing F] {L : ℕ} (hL : 0 < L) {ζ : ℤ → F} {u : AuxVar2 (g + r) → F} (S : ThetaValueAxioms (2 * (L : ℤ)) ζ u)
    {a : AuxVar2 (g + r)} (h : BoundedWittIndex L a) : ∃ (d : AuxBoxIndex g r L) (k : ℤ), BoundedWittIndex L (boxIndexToAuxVar d) ∧ u a = ζ k * u (boxIndexToAuxVar d) := by
  have h0 : (0 : ℤ) < 4 * L := by omega
  have : ∀ i, ∃ b : Fin (4 * L), 2 * (2 * (L : ℤ)) * 1 ∣ prob a i - (b : ℕ) := fun i => by
    have p := Int.emod_nonneg (prob a i) h0.ne'
    have q := Int.emod_lt_of_pos (prob a i) h0
    refine ⟨⟨(prob a i % (4 * L)).toNat, by omega⟩, prob a i / (4 * L), ?_⟩
    rw [Int.toNat_of_nonneg p]; linear_combination -Int.emod_add_mul_ediv (prob a i) (4 * L)
  choose b hb using this
  have : ∀ j, ∃ c : Fin (8 * L + 1), a (.inr (Fin.natAdd g j)) = (c : ℕ) - 4 * L := fun j => by
    have := abs_le.1 (abs_upper_coord_le h j)
    exact ⟨⟨(a (.inr (Fin.natAdd g j)) + 4 * L).toNat, by omega⟩, by simp only; omega⟩
  choose c hc using this
  have e : ∀ j, a (.inr (Fin.natAdd g j)) = boxIndexToAuxVar (b, c) (.inr (Fin.natAdd g j)) := fun j => by simp [boxIndexToAuxVar, up, hc]
  obtain ⟨n, n', hn⟩ := shift S 1 1 e (fun i => by have := hb i; cases i <;> simpa [boxIndexToAuxVar, up, prob] using this) fun _ => one_dvd _
  exact ⟨(b, c), _, h.imp fun _ h => ⟨h.1, fun j => e j ▸ h.2 j⟩, hn⟩

abbrev extendedDegree (g r M l : ℕ) := Fin (8 * M ^ 2) × (SymplecticIndex (g + r) × SymplecticIndex (g + r) → Fin (32 * l ^ 2))
open Classical in
def slotDegree {l : ℕ} (c₀ : LayeredIndex g M) (T : CoordinateFamily (g + r)) (d : extendedDegree g r M l) (a : AuxVar2 (g + r)) : ℂ := Special2.seq2 M ^ d.1.1 *
  hom_isSaturated_mono l c₀ T fun i => if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d.2 (i, j)).1 : ℤ)) *ᵥ a) i
theorem exists_galois_slot_formula (theta_values_galois_transform : GaloisThetaActionStatement) (hyPolar : ThetaTorsionAxiomsStatement) {l : ℕ} (lv : Lw g M) (relativeMass : 0 < l) {c₀ : LayeredIndex g M} {T : CoordinateFamily (g + r)}
    (h : T ∈ siegelBlockMatrices g r) (n0 : MixedShimura2.co M T (none, c₀) ≠ 0) {σ : ℂ ≃+* ℂ} (z : σ (Special2.seq2 M) = Special2.seq2 M)
    (hr : ∀ c, σ (F.embed2 (MixedShimura2.co M) (none, c₀) T c) = F.embed2 (MixedShimura2.co M) (none, c₀) T c) :
    ∃ d : extendedDegree g r M l, ∀ a, σ (hom_isSaturated_mono l c₀ T a) = slotDegree c₀ T d a := by
  classical
  have M0 := pos_of_level_witness lv
  have hExpPos : 0 < 8 * M ^ 2 := by positivity
  have hPlaceLPos : 0 < 32 * l ^ 2 := by positivity
  obtain ⟨u, mk, k, hk⟩ := theta_values_galois_transform g r M lv σ c₀ T h T h n0 z hr
  have hRootUnity : Special2.seq2 M ^ (8 * M ^ 2) = 1 := by rw [Special2.seq2]; exact_mod_cast (FrobeniusInputs.isPrimitiveRoot_ex_inv hExpPos).pow_eq_one
  replace hk := (hk l _ hPlaceLPos dvd_rfl).2
  have row := mk.row (32 * l ^ 2)
  generalize u _ = A at hk row
  have hEmodNonneg : ∀ x : ℤ, 0 ≤ x % (32 * l ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
  let d : SymplecticIndex (g + r) × SymplecticIndex (g + r) → Fin (32 * l ^ 2) := fun p => ⟨(A p.1 p.2 % (32 * l ^ 2 : ℕ)).toNat,
    (Int.toNat_lt (hEmodNonneg _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
  refine ⟨(⟨_, Nat.mod_lt k hExpPos⟩, d), fun a => ?_⟩
  rw [hk, slotDegree, ← pow_eq_pow_mod k hRootUnity]
  have cg := FrobeniusInputs.dvd_mulVec_sub_of_congr (K := 32 * l ^ 2) (A := A) (B := Matrix.of fun i j => ((d (i, j)).1 : ℤ)) (fun i j => by
    rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (hEmodNonneg _)]
    exact Int.dvd_self_sub_emod) a
  have e : 2 * (2 * (l : ℤ)) * (8 * l) = (32 * l ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨n, n', hn⟩ := shift (theta_axioms_of_mem hyPolar relativeMass c₀ h n0) (32 * l ^ 2 : ℕ) (8 * l) (a := A *ᵥ a)
    (b := fun i => if ∃ j, i = .inr (Fin.natAdd g j) then a i else ((Matrix.of fun i j => ((d (i, j)).1 : ℤ)) *ᵥ a) i)
    (fun j => by rw [if_pos ⟨j, rfl⟩]; change A _ ⬝ᵥ a = _; rw [row, single_dotProduct, one_mul])
    (fun i => by
      rw [e, prob, prob, Function.comp_apply, Function.comp_apply, if_neg (by cases i <;> simp [cast_add_ne_nat_add3])]; exact cg _)
    fun j => by rw [if_neg (by simp)]; exact cg _
  rw [hn, e, ← mul_add, ValuationGaloisDescent.char_natMul_eq_pow (theta_axioms_of_mem hyPolar relativeMass c₀ h n0).pure, root_of_unity_pow_eq_one2 relativeMass, one_mul]

theorem theta_field_integrality_holds (hyPolar : ThetaTorsionAxiomsStatement) (tr : HasPairedFlagTransfer) (theta_values_galois_transform : GaloisThetaActionStatement) (aut : F.domainAutomorphismProperties) : ThetaFieldIntegralityStatement := by
  intro g r M m n lv
  classical
  have M0 := pos_of_level_witness lv
  obtain ⟨E, hE⟩ := exists_integral_theta_bound hyPolar tr r
  let boundFn : ℕ → ℕ := fun X => (2 * (X * X) + 2 * X + 1 + Fintype.card (PreservesUpper g r M) + g + X) * E
  let q := Fintype.card (SymplecticIndex (g + r) × SymplecticIndex (g + r))
  have hEncoded : encodedChartWitness boundFn := ((((((((encodedChartWitness.const 2).mul (encodedChartWitness.id2.mul encodedChartWitness.id2)).add ((encodedChartWitness.const 2).mul encodedChartWitness.id2)).add (encodedChartWitness.const 1)).add
    (encodedChartWitness.const _)).add (encodedChartWitness.const g)).add encodedChartWitness.id2).mul (encodedChartWitness.const E))
  have b1 := (encodedChartWitness.const 32).mul (encodedChartWitness.id2.pow 2)
  have b2 := (encodedChartWitness.const (8 * M ^ 2)).mul (b1.pow q)
  obtain ⟨c, hc⟩ := (((((hEncoded.add (encodedChartWitness.const 1)).add (encodedChartWitness.id2.mul hEncoded)).add ((((encodedChartWitness.const 2).mul encodedChartWitness.id2).add (encodedChartWitness.const 3)).mul
    hEncoded)).add encodedChartWitness.id2).add (encodedChartWitness.id2.mul (b1.mul (b2.mul b2)))).add ((encodedChartWitness.const (m + 1)).add ((encodedChartWitness.const 2).mul
      ((((encodedChartWitness.const 4).mul encodedChartWitness.id2).pow (g + g)).mul ((((encodedChartWitness.const 8).mul encodedChartWitness.id2).add (encodedChartWitness.const 1)).pow r))))
  refine ⟨c, ?_⟩
  rintro L _ _ _ I c₀ C t S X Z T ξ ev N G l ⟨hTwoLeX, hNPos, ⟨Q, sQ, ratIntEquiv⟩, ty, -⟩ odd ⟨⟨s1, s2, n1, hSupMax, hSplit, hWeightedSum⟩, ok⟩
  have c1 := hc X hTwoLeX
  have c2 := hc (X + l) (by omega)
  beta_reduce at c1 c2
  have relativeMass := odd.pos
  obtain ⟨hOk, sU⟩ := ok l odd
  let w : L := cond t.isLeft 1 (T 0)
  have hWNeZero : w ≠ 0 ∧ diagonalEqualizer T w 1 1 := by
    simp only [w]; cases t.isLeft
    exacts [⟨hNPos.basis.1.ne_zero 0, diagonalEqualizer.coord3 0⟩, ⟨one_ne_zero, diagonalEqualizer.one2.mono zero_le_one le_rfl⟩]
  let U : Bool → AuxVar2 (g + r) → L := fun b => cond b (G.U' l) (G.U l)
  have hCondSpec : ∀ b, cond b G.T' G.T ∈ siegelBlockMatrices g r ∧ MixedShimura2.co M (cond b G.T' G.T) (none, c₀) ≠ 0 ∧
      (∀ c, G.j (ξ (cond b I.u' I.u c)) = F.embed2 (MixedShimura2.co M) (none, c₀) (cond b G.T' G.T) c) ∧
      ∀ a, G.j (U b a) = hom_isSaturated_mono l c₀ (cond b G.T' G.T) a := fun b => by
    cases b
    exacts [⟨s1, n1, fun c => (hWeightedSum c).1, fun a => (sU a).1⟩, ⟨s2, hSupMax, fun c => (hWeightedSum c).2, fun a => (sU a).2⟩]
  have hU := fun b a (ha : BoundedWittIndex l a) => hE g M m c₀ (Dvd.dvd.trans ⟨16, rfl⟩ lv.1) M0 _ (hCondSpec b).1 (hCondSpec b).2.1 _ L T ξ G.j
    _ w N X _ (boundFn X) (hCondSpec b).2.2.1 hNPos.pos hNPos.le hNPos.hs hWNeZero.1 hWNeZero.2 (by omega)
    (by simpa only [← ratIntEquiv] using exists_covering_polynomial_relation ty sQ le_rfl b) le_rfl l a _ relativeMass (sum_abs_upper_coord_le ha) ((hCondSpec b).2.2.2 a)
  generalize boundFn X = Y at hU c1
  have hZetaMem : ∀ k, G.ζ l k ∈ integralHull T := fun k => FrobeniusProjectiveFiltration.mem_integral_hull_iff.2 fun O _ => by
    obtain ⟨O, rfl⟩ := ValuationGaloisDescent.exists_valuationSubring_comap2 G.j O
    exact ValuationSubring.mem_comap.2 (hOk k ▸ root_of_unity_mem_valuation relativeMass k O)
  have int : ∀ b a, BoundedWittIndex l a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * U b a ∈ integralHull T := by
    intro b a ha e he
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show Y ≤ X ^ c by omega)
    obtain ⟨k', hk'⟩ : ∃ k', T 0 ^ e = w ^ Y * T 0 ^ k' := by
      simp only [w]
      cases h : t.isLeft
      · exact ⟨e - Y, by rw [cond_false, ← pow_add]; congr 1; simp [h] at he; omega⟩
      · exact ⟨e, by simp⟩
    have := mul_mem (hU b a ha).1 (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) k) (pow_mem (FrobeniusProjectiveFiltration.var_mem_integral_hull T 0) k'))
    convert this using 1
    rw [hk, hk']; ring
  have sub := fun l => IntermediateField.subset_adjoin (baseKernel T)
    (Set.range ξ ∪ Set.range (G.ζ l) ∪ G.U l '' {a | BoundedWittIndex l a} ∪ G.U' l '' {a | BoundedWittIndex l a})
  have hCountable4 : ∀ E : IntermediateField (baseKernel T) L, w * ((2 * N) ^ Y * w ^ Y) ∈ E := fun E => by
    have : w ∈ E := by
      simp only [w]; cases t.isLeft
      exacts [E.algebraMap_mem ⟨_, FrobeniusProjectiveFiltration.var_mem_adjoin T 0⟩, one_mem E]
    exact mul_mem this (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (natCast_mem _ N)) Y) (pow_mem this Y))
  have hNNeZero : (N : L) ≠ 0 := Nat.cast_ne_zero.2 hNPos.pos.ne'
  let x : (Fin m ⊕ Unit) ⊕ Bool × AuxBoxIndex g r l → L := Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ l 1) fun p =>
    if BoundedWittIndex l (boxIndexToAuxVar p.2) then w * ((2 * N) ^ Y * w ^ Y * U p.1 (boxIndexToAuxVar p.2)) else 0
  have eK : G.K l T ξ = IntermediateField.adjoin (baseKernel T) (Set.range x) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.2 ?_)
    · have hx : ∀ i, x i ∈ IntermediateField.adjoin (baseKernel T) (Set.range x) := fun i =>
        IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
      generalize IntermediateField.adjoin (baseKernel T) (Set.range x) = E at hx ⊢
      have d : ∀ k a : L, k ≠ 0 → k ∈ E → k * a ∈ E → a ∈ E := fun k a h0 hk h => by
        have := mul_mem (inv_mem hk) h
        rwa [inv_mul_cancel_left₀ h0] at this
      have a1 : ∀ k, G.ζ l k ∈ E := fun k => by
        rw [show G.ζ l k = G.ζ l 1 ^ k from G.j.injective (by rw [map_zpow₀, hOk, hOk, FrobeniusInputs.rootOfUnity_eq_ex_pow, FrobeniusInputs.rootOfUnity_eq_ex_pow, zpow_one])]
        exact zpow_mem (hx (.inl (.inr ()))) k
      have a2 : ∀ b a, BoundedWittIndex l a → U b a ∈ E := fun b a ha => by
        obtain ⟨p, k, h1, h2⟩ := exists_box_representative2 relativeMass (theta_axioms_of_mem hyPolar relativeMass c₀ (hCondSpec b).1 (hCondSpec b).2.1) ha
        rw [← hOk, ← (hCondSpec b).2.2.2, ← (hCondSpec b).2.2.2, ← map_mul] at h2
        have := hx (.inr (b, p))
        simp only [x, Sum.elim_inr, if_pos h1, ← mul_assoc w] at this
        rw [G.j.injective h2]
        exact mul_mem (a1 k) (d _ _ (mul_ne_zero (mul_ne_zero hWNeZero.1 (pow_ne_zero _ (mul_ne_zero two_ne_zero hNNeZero)))
          (pow_ne_zero _ hWNeZero.1)) (mul_assoc w _ _ ▸ hCountable4 E) this)
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
      exacts [d N _ hNNeZero (natCast_mem E N) (hx (.inl (.inl i))), a1 k, a2 false a ha, a2 true a ha]
    · rintro _ ⟨(i | i) | ⟨b, p⟩, rfl⟩
      · exact mul_mem (natCast_mem (G.K l T ξ) N) (sub l (.inl (.inl (.inl ⟨i, rfl⟩))))
      · exact sub l (.inl (.inl (.inr ⟨1, rfl⟩)))
      · simp only [x, Sum.elim_inr]
        split_ifs with h
        · rw [← mul_assoc]
          refine mul_mem (hCountable4 (G.K l T ξ)) ?_
          cases b
          exacts [sub l (.inl (.inr ⟨_, h, rfl⟩)), sub l (.inr ⟨_, h, rfl⟩)]
        · exact zero_mem (G.K l T ξ)
  have al : Algebra.IsAlgebraic (baseKernel T) L := hNPos.basis.isAlgebraic_field
  have fd : FiniteDimensional (baseKernel T) (G.K l T ξ) :=
    eK ▸ IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  refine ⟨hZetaMem, fun a ha e he => ⟨int false a ha e he, int true a ha e he⟩, fd, ?_, ?_, _, inferInstance, x, ?_, eK, ?_⟩
  · have hPlaceLPos : 0 < 32 * l ^ 2 := by positivity
    have : NeZero (32 * l ^ 2) := ⟨hPlaceLPos.ne'⟩
    have pr := FrobeniusInputs.isPrimitiveRoot_ex_inv hPlaceLPos
    have hCountable4 : Countable (baseKernel T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
    have hCountable : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (baseKernel T) L).trans
      (max_le Cardinal.mk_le_aleph0      le_rfl))
    let E := IntermediateField.adjoin    (baseKernel T) (Set.range ξ)
    let K := IntermediateField.adjoin    E (Set.range (G.ζ l) ∪ G.U l '' {a | BoundedWittIndex l a} ∪ G.U' l '' {a | BoundedWittIndex l a})
    have e : G.K l T ξ = K.restrictScalars (baseKernel T) := by
      rw [IntermediateField.adjoin_adjoin_left, PairedEvaluationData.K, ← Set.union_assoc, ← Set.union_assoc]
    rw [e] at fd ⊢
    have hFinDimBase : FiniteDimensional (baseKernel T) K := fd
    have hFinDim : FiniteDimensional E K := Module.Finite.right (baseKernel T) E K
    have rk := FrobeniusInputs.finrank_le_card_of_embedding_labels (D := Fin (32 * l ^ 2) × extendedDegree g r M l × extendedDegree g r M l) K (fun ι d =>
        (∀ k h, G.j (ι ⟨G.ζ l k, h⟩)     = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
        (∀ a h, G.j (ι ⟨G.U l a, h⟩)     = slotDegree c₀ G.T d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' l a, h⟩) = slotDegree c₀ G.T' d.2.2 a)
      (fun ι => by
        obtain ⟨s, hs⟩ := FrobeniusInputs.exists_complex_aut_extending aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
        replace hs : ∀ x h, G.j (ι ⟨x,   h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
        have fx : ∀ i, s (G.j (ξ i))     = G.j (ξ i) := fun i => by
          have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
          exact (hs _ (K.algebraMap_mem  ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
        obtain ⟨d, hd⟩ := exists_galois_slot_formula theta_values_galois_transform hyPolar lv relativeMass s1 n1 (σ := s) (hSplit ▸ fx _) fun c => (hWeightedSum c).1 ▸ fx _
        obtain ⟨d', hd'⟩ := exists_galois_slot_formula      theta_values_galois_transform hyPolar lv relativeMass s2 hSupMax (σ := s) (hSplit ▸ fx _) fun c => (hWeightedSum c).2 ▸ fx _
        obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
          rw [← map_pow, pr.pow_eq_one,  map_one])
        exact ⟨(⟨i, hi⟩, d, d'), fun     k h => by rw [hs, hOk, FrobeniusInputs.rootOfUnity_eq_ex_pow, map_zpow₀, e],
          fun a h => by rw [hs, (sU      a).1, hd], fun a h => by rw [hs, (sU a).2, hd']⟩)
      fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
        rintro _ ((⟨k, rfl⟩ | ⟨a, _,     rfl⟩) | ⟨a, _, rfl⟩)
        exacts [G.j.injective ((h.1      _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
          G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
    refine (Module.finrank_mul_finrank   (baseKernel T) E K).ge.trans (le_trans ?_ (((Nat.le_add_left _ _).trans
      (Nat.le_add_right _ _)).trans      c2))
    have b1 : 32 * l ^ 2 ≤ 32 * (X + l) ^ 2 := by gcongr; omega
    have b2 : Fintype.card (extendedDegree g r M l) ≤ 8 * M ^ 2 * (32 * (X + l) ^ 2) ^ q := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b1 _)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
    exact Nat.mul_le_mul (hNPos.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul b1 (Nat.mul_le_mul b2 b2)))
  · intro l' hl'
    obtain ⟨hOkLeft, hOkRight⟩ := ok l' (odd.of_dvd_nat hl')
    obtain ⟨p, rfl⟩ := exists_eq_mul_left_of_dvd hl'
    have p0 : 0 < p := Nat.pos_of_mul_pos_right relativeMass
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact sub _ (.inl (.inl (.inl ⟨i, rfl⟩)))
    · refine sub _ (.inl (.inl (.inr ⟨p ^ 2 * k, G.j.injective ?_⟩)))
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
      rw [hOk, hOkLeft, intToComplex, intToComplex]; congr 1; push_cast; field_simp
    · exact sub _ (.inl (.inr ⟨_, bounded_witt_index_smul ha p, G.j.injective (by rw [(sU _).1, (hOkRight _).1, truncated_theta_smul_eq p0])⟩))
    · exact sub _ (.inr ⟨_, bounded_witt_index_smul ha p, G.j.injective (by rw [(sU _).2, (hOkRight _).2, truncated_theta_smul_eq p0])⟩)
  · refine le_trans ?_ ((Nat.le_add_left _ _).trans c2)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    gcongr <;> omega
  · rintro ((i | i) | ⟨b, p⟩)
    · exact (hNPos.hs i).mono (by omega) ((Control.htPos2 X).le (by omega))
    · refine diagonalEqualizer.mono (D := 0) (B := 1) ⟨hZetaMem 1, fun φ ρ _ _ => ?_⟩ (Nat.zero_le _) (one_le_two_pow2 _)
      rw [pow_zero, mul_one]
      refine (norm_eq_one_of_pow_eq_one (n := 32 * l ^ 2) ?_ (by positivity)).le
      change val φ (G.ζ l 1) ^ _ = 1
      rw [← FrobeniusProjectiveFiltration.valuation_pow2 φ (FrobeniusProjectiveFiltration.rational_hull_of_integral (hZetaMem 1)), show G.ζ l 1 ^ (32 * l ^ 2) = 1 from G.j.injective (by
        rw [map_pow, hOk, root_of_unity_pow_eq_one2 relativeMass, map_one]), FrobeniusProjectiveFiltration.val_one2]
    · simp only [x, Sum.elim_inr]
      split_ifs with h
      · exact (hU b _ h).2.mono (by omega) ((Control.htPos2 _).le (by omega))
      · exact diagonalEqualizer.topPath (by positivity)

end MixedShimura2.Special2.K

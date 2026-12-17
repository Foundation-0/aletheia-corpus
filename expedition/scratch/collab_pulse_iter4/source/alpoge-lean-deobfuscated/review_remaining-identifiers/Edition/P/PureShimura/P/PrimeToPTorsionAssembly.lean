/- Reading edition
Combines a ground relation, bounded symplectic diagonalization, eventual periodicity and
bounded subdomain data to derive prime-to-p torsion generation for an iterated growth
function. A bilinear span lemma for adjoint actions is included.
-/

import P.SpecialPoints.K.KillingTraceAndProjectorBounds
import P.SpecialPoints.I.IntegerMatrixSpanAndBoundLemmas

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.GeneralPos
open Matrix PureShimura2.L PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds
open PureShimura2.Lattice3.Q (bounded_mul6)
open PureShimura2.LT.A (B)
open PureShimura2.LinearGroup (weights5 queryKey int_cast_mulVec_rat IsKilledByAd)
open PureShimura2.normProduct (isAdaptedTripleBlock ratMatrixToComplex)
open PureShimura2.Top.KernelBound (ker_ratCast_eq_bot)
variable {Φ : ℕ → ℕ} {S : Scheme2}
theorem chart_assembly_holds {n : ℕ} {L : LieLattice2 n} {s t : Set (Vec2 n ℚ)} {V : RationalSubspace n} (h : ∀ x ∈ s, ∀ y ∈ t, ad L ℚ x *ᵥ y ∈ V) {x y} (a : x ∈ Submodule.span ℚ s)
    (b : y ∈ Submodule.span ℚ t) : ad L ℚ x *ᵥ y ∈ V :=
  (Submodule.span_le (p := V.comap (ad L ℚ x).mulVecLin)).2 (fun y b => Set.mem_of_eq_of_mem (s := V) (ad_mul_vec_antisymm (L := L) x y) (V.neg_mem
    ((Submodule.span_le (p := V.comap (ad L ℚ y).mulVecLin)).2 (fun x c => Set.mem_of_eq_of_mem (s := V) (ad_mul_vec_antisymm (L := L) y x)
      (V.neg_mem (h x c y b))) a))) b
theorem primeToPTorsion_of_core_inputs (g : PureShimuraBounds2.MonotoneWithAckermannLowerBound Φ) (sp : LinearGroup.BoundedSymplecticDiagonalization) (hIdempotentExists : PureShimuraBounds2.M.AlgebraicIdempotentExists Φ) (sub : PureShimuraBounds2.M.ExistsBoundedSubdomainData Φ) : PureShimuraBounds2.M.PrimeToPTorsionGeneration (PureShimuraBounds2.hxPolar Φ) := fun D c 𝔱 R exists_model_with_given_periods => by
  have ch := g.selectCoordinateBlock exists_model_with_given_periods.1.1
  have nR : D.n ≤ R := exists_model_with_given_periods.1.2.1.1
  obtain ⟨W₀, G, w⟩ : ∃ W₀, Good c 𝔱 W₀ ∧ ∀ W, Good c 𝔱 W → W₀ ≤ W := ⟨sInf {W | Good c 𝔱 W}, ⟨fun x u y v => Submodule.mem_sInf.2 fun W k =>
    k.1 x (Submodule.mem_sInf.1 u W k) y (Submodule.mem_sInf.1 v W k), fun a u => Submodule.mem_sInf.2 fun W k => k.2.1 a u,
      fun U h x r u v => Submodule.mem_sInf.2 fun W k => k.2.2 U h x r u v⟩, fun W k => sInf_le k⟩
  let V (b : ℕ) : RationalSubspace D.n := .span ℚ (matrixCentralizer '' {a | a ∈ W₀ ∧ ∀ i, |a i| ≤ b})
  have hMono : Monotone V := fun a b l => Submodule.span_mono (Set.image_mono fun x h => ⟨h.1, fun i => (h.2 i).trans (Int.ofNat_le.2 l)⟩)
  have hAdMem : ∀ b : ℕ, R ≤ b → ∀ x y : Vec2 D.n ℤ, (∀ i, |x i| ≤ b) → (∀ i, |y i| ≤ b) → ad D.L ℤ x *ᵥ y ∈ W₀ → ad D.L ℚ (matrixCentralizer x) *ᵥ matrixCentralizer y ∈ V (b ^ 5) :=
    fun b l x y p q m => Submodule.subset_span ⟨_, ⟨m, PureShimuraBounds2.M.abs_structure_mulVec_le_pow_five (c := fun k => (D.L.c k).map Int.cast) (nR.trans l)
      (fun i j k => (exists_model_with_given_periods.1.2.1.2 i j k).trans (Int.ofNat_le.2 l)) p q⟩, cast_ad_mulVec x y⟩
  obtain ⟨k, l, st⟩ := PureShimuraBounds2.M.diagonal_equalizer_stable (fun k => V (Φ (Φ R) ^ 5 ^ k)) fun a b l =>
    hMono (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) l))
  have hPowR := g.pow R (a := 5) (c := k)
  have hPowPhi := g.pow (Φ (Φ R)) (a := Φ (Φ R)) (c := 5 ^ k)
  have hLeSelfPow := Nat.le_self_pow (pow_pos (show 0 < 5 by norm_num) k).ne' (Φ (Φ R))
  simp only [pow_succ 5, pow_mul] at st
  generalize Φ (Φ R) ^ 5 ^ k = b at st hPowPhi hLeSelfPow
  obtain ⟨e, hESpec⟩ := scaleFactor5.SpanProjection.ex D
  have q : ∀ x : Vec2 D.n ℚ, e *ᵥ countable_algebraicClosure_rat x = 0 ↔ ∀ y ∈ D.X, IsKilledByAd D y x := fun x =>
    ⟨fun h y m => by have := (hESpec.2 (countable_algebraicClosure_rat x)).2 y m; rwa [h, sub_zero] at this,
      fun h => scaleFactor5.SpanProjection.val hESpec (zero_mem _) fun y m => by rw [sub_zero]; exact h y m⟩
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℤ (Vec2 D.n ℤ), ∀ a, a ∈ W ↔ matrixCentralizer a ∈ V b :=
    ⟨((V b).restrictScalars ℤ).comap ((Algebra.linearMap ℤ ℚ).compLeft (Fin D.n)), fun _ => Iff.rfl⟩
  have hRank := (PureShimuraBounds2.K.everyAtom.bounded_integral_kernel (Fin D.n) (Φ R) (Set.range fun i j => (e i j : ℂ)) (ch.1.trans ch.2.1) ((Fintype.card_fin _).trans_le (by omega)) (by
    rintro _ ⟨i, rfl⟩ j; exact (hIdempotentExists D R e exists_model_with_given_periods.1 hESpec).1 i j.1)).1
  have t : Good c 𝔱 W := by
    refine ⟨fun x u y v => ?_, fun a h => ?_, fun U h x r u v => ?_⟩ <;> rw [hW]
    · rw [cast_ad_mulVec]
      refine chart_assembly_holds ?_ ((hW x).1 u) ((hW y).1 v)
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact st (hAdMem b (by omega) x y p.2 q.2 (G.1 x p.1 y q.1))
    · refine (AddSubgroup.closure_le (V b).toAddSubgroup).2 ?_ (hRank (matrixCentralizer a) ((PureShimuraBounds2.M.complex_rows_orthogonal_iff_mulVec_zero e _).2 ((q _).2 h)) fun i => Rat.den_intCast _)
      rintro x ⟨p, r⟩
      obtain ⟨x, rfl⟩ : ∃ y, x = matrixCentralizer y := ⟨fun i => (x i).num, funext fun i => (Rat.coe_int_num_of_den_eq_one (r i).1).symm⟩
      refine hMono ((g.iter_le_of_le_nine (j := 1)).trans hLeSelfPow) (Submodule.subset_span ⟨x, ⟨G.2.1 x ((q _).1 ((PureShimuraBounds2.M.complex_rows_orthogonal_iff_mulVec_zero e _).1 p)), fun i => ?_⟩, rfl⟩)
      exact_mod_cast (show |(x i : ℚ)| ≤ PureShimuraBounds2.A 1 (Φ R) from (r i).2)
    obtain ⟨D₁, hDOneSpec, φ, z, ignoreExtra, -, s, -⟩ := sub D c 𝔱 R exists_model_with_given_periods U r
    obtain ⟨x, rfl⟩ := (ignoreExtra.ignoreExtra.2.2 x).1 v
    rw [cast_ad_mulVec]
    refine chart_assembly_holds ?_ (exists_model_with_given_periods.2.2.2 u) (PureShimuraBounds2.M.mulVec_mem_span_columns φ x)
    rintro _ ⟨m, a, rfl, p⟩ _ ⟨j, rfl⟩
    refine hMono ((g.pow (Φ R) (a := Φ R) (c := 5)).trans hLeSelfPow) (hAdMem (Φ R) ch.2.1 a (φ *ᵥ Pi.single j 1) (fun i => (p i).trans (Int.ofNat_le.2 ch.2.1))
      (fun i => ?_) (G.2.2 U a _ r m ((ignoreExtra.ignoreExtra.2.2 _).2 ⟨_, rfl⟩)))
    rw [mulVec_single_one]
    exact ((PureShimuraBounds2.K.everyAtom.algebraic_height_properties _ _ (PureShimuraBounds2.M.rat_cast_complex (s i j))).2.2.2.2.2.2 _ rfl).2
  obtain ⟨d, d0, hDProp⟩ := gen sp exists_model_with_given_periods.2.1
  let E : Matrix {a : Vec2 D.n ℤ // a ∈ W₀ ∧ ∀ i, |a i| ≤ b} (Fin D.n) ℤ := of fun a => a.1
  obtain ⟨r, l, f, k, z, u⟩ := PureShimuraBounds2.LinearSystem.exists_minor_detecting_kernel (PureShimuraBounds2.LinearSystem.rank_le_card_cols (Fintype.card_fin D.n).le E)
  refine ⟨_, (PureShimuraBounds2.M.natAbs_det_le_of_entry_bound g (R := Φ (Φ (Φ R))) (show 65536 ≤ _ by omega) (by omega) (E := E.submatrix f k) fun i j =>
    ((f i).2.2 _).trans (Int.ofNat_le.2 hPowPhi)).trans (by omega), Int.natAbs_pos.2 z, fun W' m i => w W' m ((Submodule.span_le (p := W₀)).2
      (by rintro _ ⟨a, rfl⟩; exact a.2.1) (PureShimuraBounds2.M.det_smul_single_mem_span_rows E f k (fun y h => funext fun j => ?_) i))⟩
  exact PureShimuraBounds2.M.traceOrthogonal d0 (s := {a | a ∈ W₀ ∧ ∀ i, |a i| ≤ b}) (fun a p => congrFun (u y h) ⟨a, p⟩) ((hW _).1 (hDProp _ t j))

end PureShimura2.Lattice3.GeneralPos

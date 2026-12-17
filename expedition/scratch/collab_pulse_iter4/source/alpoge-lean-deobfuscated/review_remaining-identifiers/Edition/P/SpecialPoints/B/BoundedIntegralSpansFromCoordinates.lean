/- Reading edition
Clears rational denominators and enlarges spanning bounds to obtain bounded integral
generators for the associated subspace under the vanishing hypothesis.
-/

import Mathlib
import P.SpecialPoints.I.IntegralDescentBoundStatements
import P.PureShimura.H.HeightBoundedSubspaceDescent
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Ackermann2
open PureShimura2 PureShimura2.L Matrix

theorem integral_span_bound_mono {n : ℕ} {U : RationalSubspace n} {X X' : ℕ} (h : LinearGroup.SpannedByBounded U X) (l : X ≤ X') : LinearGroup.SpannedByBounded U X' :=
  h.trans (Submodule.span_mono (by
    rintro _ ⟨m, a, rfl, b⟩
    exact ⟨m, a, rfl, fun i => (b i).trans (by exact_mod_cast l)⟩))

theorem shifted_ack_pow_le_ack_nine {R c : ℕ} (B : ScaleAtLeast65536 R) (hc : c ≤ A 3 R) : (A 1 R + 2) ^ c ≤ A 9 R := by
  have p : A 1 R + 2 ≤ A 3 R := by
    have h1 : A 1 R + 2 ≤ A 2 R := by
      rw [Setup6.A_succ_eq (j := 1)]
      have := add_lt_ack 6 (A 1 R)
      omega
    exact h1.trans (Setup6.ack_iterate_mono_index (by norm_num))
  exact (Setup6.scale2 B p hc).trans (Setup6.ack_iterate_mono_index (by norm_num))

theorem prod_den_mul_eq_int {n : ℕ} (r : Fin n → ℚ) (i : Fin n) :
    ∃ m : ℤ, ((∏ j, (r j).den : ℕ) : ℚ) * r i = m := by
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (r j).den) (Finset.mem_univ i)
  refine ⟨k * (r i).num, ?_⟩
  rw [hk]
  push_cast
  rw [show ((r i).den : ℚ) * k * r i = k * (r i * (r i).den) by ring, Rat.mul_den_eq_num]

theorem bounded_integral_span_of_coords : MinimalSubspaceSpanBound := by
  intro D R z hB hn hz hab
  have hTagsBounded : hasBoundedCoords ℂ R (permutationTags z) := fun j => by
    have h0 : flagWeightsSatisfy R (z j.1) := hz (j.1, ())
    exact PureShimuraBounds2.K.EqualityExpansion.height_bound_map Complex.ofRealHom h0
  obtain ⟨hL, -⟩ := PureShimuraBounds2.K.everyAtom.bounded_integral_kernel (Fin D.n) R {permutationTags z} hB (by simpa using hn) (by
    rintro l rfl
    exact hTagsBounded)
  let SizeAtMost2 : Set (Vec2 D.n ℤ) := {a | (∀ i, |a i| ≤ (A 1 R : ℤ)) ∧ ∑ i, (a i : ℝ) * z i = 0}
  obtain ⟨T, hT⟩ : ∃ T : RationalSubspace D.n, ∀ w, w ∈ T ↔ ∀ a ∈ SizeAtMost2, matrixCentralizer a ⬝ᵥ w = 0 :=
    ⟨⨅ a ∈ SizeAtMost2, LinearGroup.HeightBoundedSubspaces.ofReal_dotProduct (matrixCentralizer a), fun w => by simp only [Submodule.mem_iInf]; rfl⟩
  have hTAProp : LinearGroup.HeightBoundedSubspaces.CutOutInWeight2 T (A 1 R) := ⟨SizeAtMost2, fun s hs i => hs.1 i, fun x =>
    (hT x).trans (forall₂_congr fun a _ => by rw [dotProduct_comm])⟩
  obtain ⟨c, hc, hk⟩ := LinearGroup.HeightBoundedSubspaces.span_bound_of_cutout_bound hB hn
  have hkTA := hk T (A 1 R) hTAProp
  have hMemPartner : z ∈ project2 (D.partner z) := mem_realSpan_sInf_iff.2 fun _ h => h.2
  have hTm : T ≤ D.partner z := by
    intro x hx
    by_contra hxn
    obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxn inferInstance
    have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
    set r : Vec2 D.n ℚ := fun i => f fun j => if i = j then 1 else 0 with hr
    have hr0 : ∀ u ∈ D.partner z, u ⬝ᵥ r = 0 := fun u hu =>
      (e u).trans ((Submodule.mem_bot ℚ).1 (f2.le (Submodule.mem_map_of_mem hu)))
    have hW : project2 (D.partner z) ≤ LinearMap.ker (dotProductBilin ℝ ℝ (countable_algebraicClosure_rat r)) := realSpan_le_iff.2 fun u hu => by
      show countable_algebraicClosure_rat r ⬝ᵥ countable_algebraicClosure_rat u = 0
      have h1 : countable_algebraicClosure_rat r ⬝ᵥ countable_algebraicClosure_rat u = ((u ⬝ᵥ r : ℚ) : ℝ) := by
        simp only [countable_algebraicClosure_rat, dotProduct]
        push_cast
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h1, hr0 u hu, Rat.cast_zero]
    have hDotZZero : countable_algebraicClosure_rat r ⬝ᵥ z = 0 := hW hMemPartner
    set d : ℕ := ∏ j, (r j).den with hd
    have d0 : (d : ℚ) ≠ 0 := by
      exact Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => (r j).den_nz)
    choose m hm using prod_den_mul_eq_int r
    have hxU : ((d : ℚ) • r) ∈ {x : Fin D.n → ℚ | ∀ l ∈ ({permutationTags z} : Set (Fin D.n → ℂ)), l ⬝ᵥ (fun i => (x i : ℂ)) = 0} := by
      rintro l rfl
      have h2 : ((countable_algebraicClosure_rat r ⬝ᵥ z : ℝ) : ℂ) = 0 := by rw [hDotZZero, Complex.ofReal_zero]
      have h3 : permutationTags z ⬝ᵥ (fun i => (((d : ℚ) • r) i : ℂ)) = (d : ℂ) * ((countable_algebraicClosure_rat r ⬝ᵥ z : ℝ) : ℂ) := by
        simp only [permutationTags, countable_algebraicClosure_rat, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [h3, h2, mul_zero]
    have hden : ∀ i, (((d : ℚ) • r) i).den = 1 := fun i => by
      rw [Pi.smul_apply, smul_eq_mul, hm i]
      simp
    have hMemClosure := hL _ hxU hden
    have hScaledDotXZero : ((d : ℚ) • r) ⬝ᵥ x = 0 := by
      refine AddSubgroup.closure_induction (p := fun y _ => y ⬝ᵥ x = 0) ?_ ?_ ?_ ?_ hMemClosure
      · intro s hs
        obtain ⟨hsU, hsCond⟩ := hs
        have hsa : s = matrixCentralizer (fun i => (s i).num) := funext fun i => by
          simp only [matrixCentralizer]
          exact ((Rat.den_eq_one_iff _).1 (hsCond i).1).symm
        have h5 : ∑ i, (z i : ℂ) * ((s i : ℚ) : ℂ) = 0 := by simpa [permutationTags, dotProduct] using hsU (permutationTags z) rfl
        have ha : (fun i => (s i).num) ∈ SizeAtMost2 := by
          refine ⟨fun i => ?_, ?_⟩
          · have h4 := (hsCond i).2
            rw [← (Rat.den_eq_one_iff _).1 (hsCond i).1] at h4
            exact_mod_cast h4
          · apply Complex.ofReal_injective
            push_cast
            rw [← h5]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hq : ((s i : ℚ) : ℂ) = ((s i).num : ℂ) := by
              rw [← Rat.cast_intCast (α := ℂ)]
              exact congrArg _ ((Rat.den_eq_one_iff _).1 (hsCond i).1).symm
            rw [hq]
            ring
        show s ⬝ᵥ x = 0
        rw [hsa]
        exact (hT x).1 hx _ ha
      · exact zero_dotProduct _
      · intro a b _ _ ha hb
        show (a + b) ⬝ᵥ x = 0
        rw [add_dotProduct, ha, hb, add_zero]
      · intro a _ ha
        show (-a) ⬝ᵥ x = 0
        rw [neg_dotProduct, ha, neg_zero]
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm, e x] at hScaledDotXZero
    exact f1 ((mul_eq_zero.1 hScaledDotXZero).resolve_left d0)
  have hsub : D.Sub T := fun x hx x' hx' => by
    have h7 : ad D.L ℚ x *ᵥ x' ∈ D.shiftDerivation (D.partner z) := Submodule.subset_span ⟨x, hTm hx, x', hTm hx', rfl⟩
    rw [hab, Submodule.mem_bot] at h7
    rw [h7]
    exact T.zero_mem
  have hzMemT : z ∈ project2 T := mem_real_span_iff_rho_add_central.2 fun φ => (hT _).2 fun a ha => by
    have h1 : ∑ i, ((a i : ℚ)) • z i = 0 := by
      rw [← ha.2]
      exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def, Rat.cast_intCast]
    calc matrixCentralizer a ⬝ᵥ (φ ∘ z) = φ (∑ i, ((a i : ℚ)) • z i) := by
          simp only [matrixCentralizer, dotProduct, Function.comp_apply, map_sum, map_smul, smul_eq_mul]
      _ = 0 := by rw [h1, map_zero]
  have e : D.partner z = T := le_antisymm (sInf_le ⟨hsub, hzMemT⟩) hTm
  rw [e]
  exact integral_span_bound_mono hkTA (shifted_ack_pow_le_ack_nine hB hc)

end PureShimuraBounds2.Ackermann2

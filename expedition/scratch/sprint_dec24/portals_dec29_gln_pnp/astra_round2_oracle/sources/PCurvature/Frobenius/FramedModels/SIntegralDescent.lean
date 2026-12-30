import PCurvature.Frobenius.FramedModels.FuchsRelation
import PCurvature.Frobenius.Basic

noncomputable section
namespace PCurvatureTheory.Frob.Modelling
open Polynomial Matrix Filter
open scoped PowerSeries LaurentSeries Nat
variable {F ι κ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] [Fintype κ] {m b : ℕ}

theorem eventually_mem (x : F) : ∀ᶠ n in atTop, x ∈ away F n ! := by
  obtain ⟨d, d0, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  filter_upwards [eventually_ge_atTop d.natAbs] with n l
  obtain ⟨c, e⟩ : d ∣ (n ! : ℤ) := Int.dvd_natCast.2 (Nat.dvd_factorial (by omega) l)
  have := h.zsmul c
  rw [smul_smul, mul_comm, ← e] at this
  exact ⟨1, by simpa using this⟩

theorem eventually_isUnit {x : F} (h : IsUnit x) : ∀ᶠ n in atTop, ∀ y : away F n !, y = x → IsUnit y :=
  (eventually_mem x⁻¹).mono fun _ k y e => .of_mul_eq_one ⟨_, k⟩ (Subtype.ext (by simp [e, h.ne_zero]))

theorem eventually_lifts (P : F[X]) : ∀ᶠ n in atTop, ∃ Q : (away F n !)[X], Q.map (Subring.subtype _) = P := by
  induction P using Polynomial.induction_on' with
  | add _ _ h k => filter_upwards [h, k] with n ⟨P, e⟩ ⟨Q, f⟩ using ⟨P + Q, by simp [e, f]⟩
  | monomial k c => exact (eventually_mem c).mono fun _ h => ⟨monomial k ⟨c, h⟩, by simp⟩

variable (F) in
def tidy : Subfield F⸨X⸩ where
  carrier := {f | ∀ᶠ n in atTop, f ∈ (lmap (away F n !).subtype).range}
  one_mem' := .of_forall fun _ => one_mem _
  zero_mem' := .of_forall fun _ => zero_mem _
  mul_mem' h k := (Eventually.and h k).mono fun _ h => mul_mem h.1 h.2
  add_mem' h k := (Eventually.and h k).mono fun _ h => add_mem h.1 h.2
  neg_mem' h := Eventually.mono h fun _ => neg_mem
  inv_mem' f h := by
    obtain rfl | f0 := eq_or_ne f 0
    · rwa [_root_.inv_zero]
    have c := HahnSeries.coeff_order_eq_zero.not.2 f0
    filter_upwards [h, eventually_isUnit (Ne.isUnit c)] with n ⟨g, e⟩ k
    have e' (i : ℤ) : (g.coeff i : F) = f.coeff i := congr(($e).coeff i)
    have o : g.order = f.order := order_eq (fun i l => Subtype.ext ((e' i).trans (Ord.order f i l))) fun z => c (by simp [← e', z])
    obtain ⟨w, hw⟩ := ((HahnSeries.isUnit_iff (x := g)).2 (k _ (by rw [HahnSeries.leadingCoeff_eq, o, e']))).exists_left_inv
    exact ⟨w, eq_inv_of_mul_eq_one_left (by rw [← e, ← map_mul, hw, map_one])⟩

theorem single_mem (k : ℤ) (c : F) : .single k c ∈ tidy F := (eventually_mem c).mono fun _ h => ⟨.single k ⟨c, h⟩, by simp⟩

theorem theta_mem {f : F⸨X⸩} (h : f ∈ tidy F) : theta f ∈ tidy F := Eventually.mono h fun _ ⟨g, e⟩ => ⟨theta g, by rw [lmap_theta, e]⟩

theorem loc_mem (a : Option F) (P : F[X]) : loc a P ∈ tidy F := by
  rw [loc, coe_eval₂RingHom, eval₂_eq_sum_range]
  refine sum_mem fun i _ => mul_mem (single_mem _ _) (pow_mem ?_ _)
  cases a
  exacts [single_mem _ _, add_mem (single_mem _ _) (single_mem _ _)]

theorem eventually_matrices {H : Option κ → Matrix ι ι F⸨X⸩} (h : ∀ a i j, H a i j ∈ tidy F) :
    ∀ᶠ n in atTop, ∃ G : Option κ → Matrix ι ι (away F n !)⸨X⸩, ∀ a, (G a).map (lmap (Subring.subtype _)) = H a := by
  filter_upwards [eventually_all.2 fun a => eventually_all.2 fun i => eventually_all.2 (h a i)] with n k
  choose G e using k
  exact ⟨G, fun a => Matrix.ext (e a)⟩

theorem eventually_framed (T : Framed F ι κ m b) (hH : ∀ a i j, T.H a i j ∈ tidy F) (hI : ∀ a i j, T.Hinv a i j ∈ tidy F)
    (hB : ∀ a i j, T.B a i j ∈ tidy F) :
    ∀ᶠ n in atTop, ∃ U : Framed (away F n !) ι κ m b, U.toSys.map (Subring.subtype _) = T.toSys ∧ ∀ a, U.pt a = T.pt a := by
  obtain ⟨c, k, hc, hk, fac⟩ := T.factor
  obtain ⟨u, v, N, ⟨w, hw⟩, wr⟩ := T.wronskian
  filter_upwards [eventually_matrices hH, eventually_matrices hI, eventually_matrices hB, eventually_lifts u, eventually_lifts v,
    eventually_lifts w, eventually_lifts T.q, eventually_all.2 fun i => eventually_all.2 fun j => eventually_lifts (T.A i j),
    eventually_all.2 fun a => eventually_mem (T.pt a), eventually_mem c, eventually_isUnit hc, eventually_isUnit T.unit, eventually_isUnit T.unit_m,
    eventually_all.2 fun a => eventually_all.2 fun a' => eventually_all.2 fun h : a ≠ a' => eventually_isUnit (T.apart h)] with n
  generalize away F n ! = O
  rintro ⟨H, eH⟩ ⟨I, eI⟩ ⟨B, eB⟩ ⟨u, rfl⟩ ⟨v, rfl⟩ ⟨w, rfl⟩ ⟨q, eq⟩ hA pt mc uc uq um up
  obtain ⟨A, eA⟩ : ∃ A : Matrix ι ι O[X], A.map (Polynomial.map O.subtype) = T.A := by choose A e using hA; exact ⟨A, Matrix.ext e⟩
  have pi := Polynomial.map_injective O.subtype O.subtype_injective
  have li : Function.Injective (lmap O.subtype) := fun f g e => by ext i; exact congr(($e).coeff i)
  have ord {r : ℚ} {f : O⸨X⸩} (h : Ord r (lmap O.subtype f)) : Ord r f := fun i l => Subtype.ext (h i l)
  refine ⟨{
    q, A, H, B, Hinv := I, e := T.e, e_lt := T.e_lt, m_pos := T.m_pos
    unit := uq _ (by simp [← eq])
    pt a := ⟨_, pt a⟩
    apart a a' h := up a a' h _ rfl
    factor := ⟨⟨c, mc⟩, k, uc _ rfl, hk, pi (by simpa [eq, Polynomial.map_prod] using fac)⟩
    degree_q := by simpa [← eq, natDegree_map_eq_of_injective O.subtype_injective] using T.degree_q
    degree_A i j := by simpa [← eA, natDegree_map_eq_of_injective O.subtype_injective] using T.degree_A i j
    unit_m := um _ rfl
    mul_inverse_at a := Matrix.map_injective li (by simpa [eH, eI] using T.mul_inverse_at a)
    ord_H a i j := ord (by simpa [← eH] using T.ord_H a i j)
    order_inverse_entry a i j := ord (by simpa [← eI] using T.order_inverse_entry a i j)
    ord_B a i j := ord (by simpa [← eB] using T.ord_B a i j)
    eq a := ?_
    fuchs := ?_
    wronskian := ⟨u, v, N, ⟨w, pi (by simpa [eq] using hw)⟩, pi (by simpa [← eq, ← eA, Matrix.trace, Polynomial.map_sum] using wr)⟩ },
    by simp only [Sys.map, eq, eA], fun _ => rfl⟩
  · ext1 i j
    apply li
    simpa [← eq, ← eA, ← eH, ← eB, Matrix.mul_apply, lmap_loc, lmap_theta, Function.comp_def, diagonal_apply, apply_ite (lmap O.subtype)]
      using congr($(T.eq a) i j)
  · obtain ⟨d, h, e⟩ := T.fuchs
    exact ⟨d, fun a => ⟨ord (by simpa [RingHom.map_det, eH] using (h a).1), ord (by simpa [RingHom.map_det, eI] using (h a).2)⟩, e⟩

end PCurvatureTheory.Frob.Modelling

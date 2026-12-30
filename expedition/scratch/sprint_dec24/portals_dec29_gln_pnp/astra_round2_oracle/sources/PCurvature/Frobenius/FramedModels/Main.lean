import PCurvature.Frobenius.FramedModels.Shearing

namespace PCurvatureTheory.Frob
open Polynomial Filter Modelling
open scoped LaurentSeries Nat
variable {F ι Γ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

theorem Modelling.exists_roots {q : F[X]} (h0 : q ≠ 0) (h : q.Splits) : ∃ (n : ℕ) (pt : Fin n → F), pt.Injective ∧ (∀ s, q.IsRoot s ↔ s ∈ Set.range pt) ∧
    ∃ (c : F) (k : Fin n → ℕ), IsUnit c ∧ (∀ a, 0 < k a) ∧ q = C c * ∏ a, (X - C (pt a)) ^ k a := by
  classical
  let e := q.roots.toFinset.equivFin.symm
  have r (s : F) : q.IsRoot s ↔ s ∈ Set.range (Subtype.val ∘ e) := by rw [e.surjective.range_comp]; simp [h0]
  refine ⟨_, _, Subtype.val_injective.comp e.injective, r, q.leadingCoeff, fun a => q.rootMultiplicity (e a).1, by simpa,
    fun a => (rootMultiplicity_pos h0).2 ((r _).2 ⟨a, rfl⟩), h.eq_prod_roots.trans ?_⟩
  rw [prod_multiset_root_eq_finset_root, ← Finset.prod_coe_sort, ← e.prod_comp]; rfl

theorem Modelling.eventually_ord (f : F⸨X⸩) : ∀ᶠ b : ℕ in atTop, Ord (-b) f :=
  (eventually_ge_atTop f.order.natAbs).mono fun b l => (Ord.order f).mono (by exact_mod_cast (by omega : -(b : ℤ) ≤ f.order))

theorem nonempty_model [Finite Γ] {V : Γ → Sys F ι} (tame : ∀ σ, (V σ).Tame) (hq : ∀ σ τ, (V σ).q = (V τ).q) : Nonempty (Model V) := by
  obtain _ | ⟨⟨τ⟩⟩ := isEmpty_or_nonempty Γ
  · exact ⟨1, 0, 0, 0, one_pos, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  obtain ⟨n, pt, inj, roots, factor⟩ := exists_roots (V τ).q_ne_zero (tame τ).1
  obtain ⟨m, h⟩ := (eventually_all.2 fun σ => eventually_all.2 fun a : Option (Fin n) => exists_frame (tame σ) (a.map pt)).exists
  choose H B e H0 lt ord tH tB eq using h
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ∀ σ, (V σ).deg ≤ b ∧ ∀ a i j, Ord (-b) (H σ a i j) ∧ Ord (-b) ((H σ a)⁻¹ i j) :=
    Eventually.exists (f := atTop) (by simp only [eventually_all, eventually_and, eventually_ord, eventually_ge_atTop, implies_true, and_self])
  have log (σ : Γ) := exists_log (w := (m ! : F[X]) * (V σ).A.trace) (r := fun a => m ! * (H σ a).det.order + ∑ i, (e σ a i : ℤ))
    (V σ).q_ne_zero (tame σ).1 inj (hq τ σ ▸ roots) fun a => by
      convert starts_trace (H0 σ a) (ord σ a) (eq σ a) using 1
      rw [pulled, Matrix.trace_smul, ← AddMonoidHom.map_trace, map_mul, map_natCast, smul_eq_mul]
      ring
  let T (σ : Γ) : Framed F ι (Fin n) m ! b := {
    toSys := V σ, pt, e := e σ, H := H σ, B := B σ, e_lt := lt σ, ord_B := ord σ, m_pos := m.factorial_pos
    Hinv a := (H σ a)⁻¹
    apart _ _ h := (sub_ne_zero.2 (inj.ne h)).isUnit
    factor := hq τ σ ▸ factor
    degree_q := (V σ).natDegree_q_lt.le.trans (hb σ).1
    degree_A i j := ((V σ).natDegree_A_lt i j).le.trans (hb σ).1
    unit_m := by simp [m.factorial_ne_zero]
    mul_inverse_at a := Matrix.mul_nonsing_inv _ (H0 σ a).isUnit
    ord_H a i j := ((hb σ).2 a i j).1
    order_inverse_entry a i j := ((hb σ).2 a i j).2
    eq a := by rw [eq, pulled, Matrix.smul_mul, smul_smul, smul_smul, mul_assoc, mul_left_comm, mul_div_cancel₀ _ (loc_ne_zero _ (V σ).q_ne_zero)]
    fuchs := ⟨fun a => (H σ a).det.order, fun a => ⟨Ord.order _, by simpa using ord_inv (H σ a).det⟩, (log σ).1⟩
    wronskian := (log σ).2 }
  obtain ⟨M, h⟩ := (eventually_all.2 fun σ => eventually_framed (T σ) (tH σ) (fun a => inv_mem_tidy (tH σ a)) (tB σ)).exists
  choose U hU hp using h
  exact ⟨M !, n, m !, b, M.factorial_pos, U, hU, fun σ τ => funext fun a => Subtype.ext ((hp σ a).trans (hp τ a).symm), fun σ τ =>
    map_injective _ (Subring.subtype_injective _) ((congrArg Sys.q (hU σ)).trans ((hq σ τ).trans (congrArg Sys.q (hU τ)).symm))⟩

end PCurvatureTheory.Frob

import ZilberPink.Siegel.AuxiliaryFunction.Steps.Part05

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ScaleAuxiliaryFunction
open Polynomial

theorem hs_mprod {σ L : Type} [Field L] {T : σ → L} {D n : ℕ} {B : ℝ} (hB : 1 ≤ B) (s : Multiset L) (f : L → L)
    (h : ∀ x ∈ s, HasPolyHouseBound T (f x) D B) (hn : s.card ≤ n) : HasPolyHouseBound T (s.map f).prod (n * D) (B ^ n) := by
  refine HasPolyHouseBound.mono (D := s.card * D) (B := B ^ s.card) ?_ (Nat.mul_le_mul_right _ hn) (pow_le_pow_right₀ hB hn)
  clear hn
  induction s using Multiset.induction_on with
  | empty => simpa using (HasPolyHouseBound.one : HasPolyHouseBound T 1 0 1)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_mul, one_mul, add_comm, pow_succ']
    exact (h a (Multiset.mem_cons_self _ _)).mul (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem disc_of (h3 : H3) (h4 : H4) : DiscriminantAsResultant := by
  intro σ L _ _ _ _ T hT u D B hB hu
  classical
  haveI := hT.isAlgebraic_field
  haveI : Normal (K0 T) L := normalL
  have hi : IsIntegral (K0 T) u := Algebra.IsIntegral.isIntegral u
  obtain ⟨p, -, pd, pe, -⟩ := h3 σ L T hT u hu.1
  obtain ⟨P, hP⟩ : ∃ P, P = (minpoly (K0 T) u).map (algebraMap (K0 T) L) := ⟨_, rfl⟩
  have Pm : P.Monic := hP ▸ (minpoly.monic hi).map _
  have Ps : P.Splits := IsAlgClosed.splits P
  have Pd : P.natDegree = deg T u := by rw [hP, natDegree_map]; rfl
  have Pc : P.roots.card ≤ deg T u := Pd ▸ card_roots' P
  have Psep : P.Separable := hP ▸ (minpoly.irreducible hi).separable.map
  have hur : u ∈ P.roots := (mem_roots Pm.ne_zero).2 (by rw [hP, IsRoot, eval_map_algebraMap]; exact minpoly.aeval _ _)
  have hr : ∀ x ∈ P.roots, HasPolyHouseBound T x D B := fun x hx => by
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (K := K0 T) (x := x) hi.isAlgebraic (by
      have := (mem_roots Pm.ne_zero).1 hx
      rwa [hP, IsRoot, eval_map_algebraMap] at this)
    exact hu.aut g
  have h2B : (1 : ℝ) ≤ 2 * B := by linarith
  have hd : ∀ x ∈ P.roots, HasPolyHouseBound T (P.derivative.eval x) (deg T u * D) ((2 * B) ^ deg T u) := fun x hx => by
    rw [Ps.eval_root_derivative Pm hx]
    exact hs_mprod h2B _ _ (fun y hy => two_mul B ▸ (hr x hx).sub (hr y (Multiset.mem_of_mem_erase hy)))
      (Multiset.card_erase_le.trans Pc)
  have hdif : dif T u = P.derivative.eval u := by rw [hP, derivative_map, eval_map_algebraMap]; rfl
  have hm : ∀ s ≤ P.roots, HasPolyHouseBound T (s.map P.derivative.eval).prod (deg T u ^ 2 * D) ((2 * B) ^ deg T u ^ 2) := by
    intro s hs
    have := hs_mprod (one_le_pow₀ h2B) s _ (fun x hx => hd x (Multiset.mem_of_le hs hx))
      ((Multiset.card_le_card hs).trans Pc)
    rwa [← mul_assoc, ← pow_mul, ← sq] at this
  have hΔ : intPolyEval T (resultant p p.derivative (deg T u) (deg T u)) = (P.roots.map P.derivative.eval).prod := by
    have := resultant_eq_prod_eval P P.derivative (deg T u) ((natDegree_derivative_le P).trans (by omega)) Ps
    rw [Pm.leadingCoeff, one_pow, one_mul, Pd] at this
    rw [← resultant_map_map, ← derivative_map, pe, ← hP, this]
  refine ⟨hdif ▸ hd u hur, resultant p p.derivative (deg T u) (deg T u), fun h0 => ?_, ?_,
    ⟨_, hm _ (Multiset.erase_le u _), ?_⟩, fun q hq => ?_⟩
  · rw [h0, map_zero] at hΔ
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hΔ.symm)
    exact Psep.eval₂_derivative_ne_zero (RingHom.id L) ((mem_roots Pm.ne_zero).1 hx) e
  · obtain ⟨f, e, hf⟩ := (h4 σ L T hT _ _ _ (one_le_pow₀ h2B)).1 (hΔ ▸ aeval_mem (K0 T) (T_K0 T) _) (hm _ le_rfl)
    rwa [← jZ_injective hT.1 (e.trans hΔ.symm)]
  · rw [hdif]
    exact (Multiset.prod_map_erase (f := fun x => P.derivative.eval x) hur).trans hΔ.symm
  · obtain rfl : q = p := map_injective _ (jZ_injective hT.1) (hq.trans pe.symm)
    obtain ⟨a, b, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant q q.derivative pd.le
      ((natDegree_derivative_le q).trans (by omega : q.natDegree - 1 ≤ deg T u)) (Or.inl (minpoly.natDegree_pos hi).ne')
    exact ⟨a, b, by rw [mul_comm a, mul_comm b, e]⟩

end SiegelZilberPink.ScaleAuxiliaryFunction

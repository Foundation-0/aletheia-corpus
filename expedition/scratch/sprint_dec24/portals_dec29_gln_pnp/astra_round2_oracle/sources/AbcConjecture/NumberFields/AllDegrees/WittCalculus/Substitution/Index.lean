import AbcConjecture.NumberFields.AllDegrees.WittCalculus.Substitution.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.GridVanishing.Substitution

noncomputable section
namespace AbcNumberFields.DegreeFree.Calc.GridSub
open AbcFoundations AbcFoundations.WittJets.WittPolynomials AbcFoundations.WittJets.WittPolynomials.GridSpan MvPolynomial WittJetsTheory

namespace Index

section witt
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : Fil S} {m : ℕ} {σ : Type}

theorem wittWeight_zero_eval {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {c : σ → WittVector p S}
    (hc : ∀ i, ComponentsInFiltration Φ 0 m (c i)) (P : MvPolynomial σ (WittVector p A)) :
    ComponentsInFiltration Φ 0 m (eval₂ (WittVector.map f) c P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    intro j _
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  | add P Q hP hQ => rw [eval₂_add]; exact hP.add hQ
  | mul_X P i hP => rw [eval₂_mul, eval₂_X]; exact (hP.mul (hc i)).of_eq (add_zero 0)

theorem wittWeight_eval_map_sub_eval_map (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {u c : σ → WittVector p S}
    {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, ComponentsInFiltration Φ 0 m (c i)) (hu : ∀ i, ComponentsInFiltration Φ γ m (u i - c i))
    (P : MvPolynomial σ (WittVector p A)) :
    ComponentsInFiltration Φ γ m (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) := by
  have hu0 : ∀ i, ComponentsInFiltration Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using ComponentsInFiltration.zero
  | add P Q hP hQ =>
    have e : eval₂ (WittVector.map f) u (P + Q) - eval₂ (WittVector.map f) c (P + Q) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) +
          (eval₂ (WittVector.map f) u Q - eval₂ (WittVector.map f) c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ (WittVector.map f) u (P * X i) - eval₂ (WittVector.map f) c (P * X i) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) * u i +
          eval₂ (WittVector.map f) c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    rw [e]
    exact ((hP.mul (hu0 i)).of_eq (add_zero γ)).add (((wittWeight_zero_eval hf hc P).mul (hu i)).of_eq (zero_add γ))
end witt

theorem frob_map {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p] [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : Pt p ι S) : Pt.frob k (Pt.map f z) = Pt.map f (Pt.frob k z) := by
  funext l
  ext j
  simp only [coeff_frob, Pt.map, WittVector.map_coeff, map_pow]

theorem eval₂_map_C {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S] (f : K →+* S) {d : ℕ}
    (y : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    eval₂ (WittVector.map f) (Pt.map f y) P = WittVector.map f (eval y P) := by
  rw [MvPolynomial.eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  rfl

end Index

open Index in
theorem substIndex : SubstIndex := by
  intro p _ K _ _ ι _ _ dep d n Ξ y θ R hn hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := indFil (fun _ : Fin d => n) K n Finset.univ y with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => filLe_mono _ hxy hQ
  have hK : ∀ c : K, algebraMap K (O K fun _ : Fin d => n) c ∈ Φ.F 0 := fun c => by
    change tr _ K y (algebraMap K _ c) ∈ (filLe K _).F 0
    rw [AlgHom.commutes]
    exact C_mem_filLe _ c
  have hC : ∀ c : K, (C c : O K fun _ : Fin d => n) ∈ Φ.F 0 := hK
  set η : Pt p ι (O K fun _ : Fin d => n) := Pt.frob (fun l => n - dep l)
    ((fun l => eval₂ (WittVector.map C) (uni p (fun _ : Fin d => n) K) (Ξ l)) -
      fun l => eval₂ (WittVector.map C) (Pt.map C y) (Ξ l)) with hη
  have e1 : (fun l => eval₂ (WittVector.map C) (Pt.map C y) (Ξ l)) =
      Pt.map (algebraMap K (O K fun _ : Fin d => n)) fun l => eval y (Ξ l) := by
    funext l
    rw [eval₂_map_C]
    rfl
  have e : substPoint p n K dep Ξ =
      Pt.map (algebraMap K _) (Pt.frob (fun l => n - dep l) fun l => eval y (Ξ l)) + η := by
    rw [hη, frob_sub, e1, frob_map, add_sub_cancel]
    rfl
  have h : ev K dep η (tr dep K (Pt.frob (fun l => n - dep l) fun l => eval y (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine ev_mem_fil Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine frob_mem (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply]
      refine wittWeight_eval_map_sub_eval_map hm hC (by norm_num) (fun i k _ => ?_) (fun i => ?_) _
      · rw [Pt.map, WittVector.map_coeff, zero_mul]
        exact hC _
      · have := uni_sub_isobaric_indFil (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ y i
          (hj.trans_le (hn l))
        rwa [ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sum_tw hn]
      exact mul_lt_mul_of_pos_right (mem_dGt.1 hR a ha) (by positivity)
  rw [ev_tr, ← e] at h
  refine mem_dGt.2 fun a ha => ?_
  have h1 := mem_filLe.1 h a ha
  have h2 : Finsupp.weight (fun v => -(wtN p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (wtN p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← weight_cast]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast, weight_top] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end AbcNumberFields.DegreeFree.Calc.GridSub

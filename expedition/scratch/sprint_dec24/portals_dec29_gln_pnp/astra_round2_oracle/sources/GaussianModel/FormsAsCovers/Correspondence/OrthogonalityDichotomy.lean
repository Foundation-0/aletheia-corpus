import GaussianModel.FormsAsCovers.Correspondence.Defs
import GaussianModel.FormsAsCovers.Correspondence.RankinSelberg
import GaussianModel.FormsAsCovers.Correspondence.GraphAverage
import GaussianModel.FormsAsCovers.Correspondence.Irreducible
import GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.Main

noncomputable section
namespace FormsAsCovers.Close
open Filter Topology ComplexConjugate Automorphic Automorphic.Primes
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (DegOne)
open LanglandsGroupTheory (Represents Equipped)
open AutomorphicGLn.Statement (Forms IsImaginaryQuadratic)
variable {k : Type} [Field k] [NumberField k] {L : Lin} [World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {α : Place k → Multiset ℂ}
  {F : Forms k} {σ : F.Form}

theorem Tempered.bounded (h : Tempered α) {d : ℕ} (card : ∀ᶠ v in cofinite, (α v).card = d) : ∃ C, ∀ v, ‖(α v).sum‖ ≤ C :=
  (IsBoundedUnder.bddAbove_range_of_cofinite (f := fun v => ‖(α v).sum‖) ⟨d, eventually_map.2 <| (h.and card).mono fun v h => by
    simpa [h.2] using norm_powerSum_le (fun z m => (h.1 z m).le) 1⟩).imp fun _ h v => h ⟨v, rfl⟩

theorem tempered_of_represents (h : Represents Θ α) : Tempered α ∧ ∃ C, ∀ v, ‖(α v).sum‖ ≤ C := by
  obtain ⟨Z, N, Λ, h⟩ := h
  obtain ⟨e, s, h⟩ := LanglandsGroupTheory.Forms.represents_iff.1 h
  obtain ⟨d, card⟩ := s.card
  have t : Tempered α := (Λ.eventually_exists.and h).mono fun v ⟨⟨u, f⟩, e⟩ _ => e u f ▸ s.norm_eq
  exact ⟨t, t.bounded ((Λ.eventually_exists.and h).mono fun v ⟨⟨u, f⟩, e⟩ => e u f ▸ card u)⟩

omit [GaussianFoundations.Integers.Large L] in
theorem represents_map_mul_osc (h : Represents Θ α) (t : ℝ) : Represents Θ fun v => (α v).map (· * osc t v) := by
  obtain ⟨Z, N, Λ, h⟩ := h
  obtain ⟨e, s, h⟩ := LanglandsGroupTheory.Forms.represents_iff.1 h
  exact ⟨Z, N, Λ, LanglandsGroupTheory.Forms.represents_iff.2 ⟨_, s.twist ((LanglandsGroupTheory.Forms.isChar_exp Z t).comp Λ.group.subtype continuous_subtype_val),
    h.mono fun v e u f => by simp only [e u f, Function.comp, Subgroup.coe_subtype, f.pos, osc_eq_exp_log_pnorm_mul_I, Complex.ofReal_mul]⟩⟩

theorem Persists.congr {b c : Place k → ℝ} (e : b =ᶠ[cofinite] c) : Persists b → Persists c := fun ⟨y, m, ne, t⟩ => ⟨y, m, ne, fun u cont compact => by
  have e := window_congr (g := fun v : DegOne k => b v) (h := fun v => c v) compact ((Subtype.val_injective.tendsto_cofinite.eventually e).mono fun _ => congrArg _)
  exact (t cont compact).congr' (e.add (e.comp_tendsto (tendsto_atTop_add_const_right _ y tendsto_id)))⟩

theorem persists_square (P : F.ImaginaryQuadraticCuspFormHypotheses) (t : Tempered (F.α σ)) : Persists fun v => (F.α σ v).sum.re ^ 2 := by
  obtain ⟨C, le⟩ := t.bounded (.of_forall (P.card_α σ))
  obtain ⟨τ, -, dual, -⟩ := P.dual σ
  have one := windows_of_mean (mean_square P t) fun v => norm_mul_le_of_le (le v) ((RCLike.norm_conj _).trans_le (le v))
  have simple {m : ℝ} (ge : 1 ≤ m + m) (h : Windows (fun v : DegOne k => ((F.α σ v).sum.re ^ 2 : ℝ)) m) : Persists fun v => (F.α σ v).sum.re ^ 2 :=
    ⟨0, m + m, ge, fun u c k => by simpa only [add_zero, Complex.ofReal_add, add_mul] using (h c k).add (h c k)⟩
  have square (z : ℂ) : (z.re ^ 2 : ℝ) = 2⁻¹ * (z * conj z) + 4⁻¹ * (z * z + conj (z * z)) := by
    rw [Complex.ofReal_pow, Complex.re_eq_add_conj, map_mul]; ring
  obtain h | ⟨s, e⟩ := rankin P t (τ := τ) (t.mono fun v => by simp [dual])
  · simp only [dual, ← map_multiset_sum, Complex.conj_conj] at h
    have le v := norm_mul_le_of_le (le v) (le v)
    exact simple (m := 2⁻¹) (by norm_num) (((one.mul _).add (((windows_of_mean h le).add
      (windows_of_mean h.star fun v => (RCLike.norm_conj _).trans_le (le v))).mul _)).congr (.of_forall fun v => (square _).symm) (by simp))
  replace e v : (F.α σ v).sum * (F.α σ v).sum = osc s v * ((F.α σ v).sum * conj (F.α σ v).sum) := by
    nth_rw 2 [e]; rw [Multiset.sum_map_mul_right, Multiset.map_id', dual, ← map_multiset_sum]; ring
  replace square v := square (F.α σ v).sum
  simp only [e, map_mul, ← oscillation_neg₂, Complex.conj_conj, mul_comm (conj _)] at square
  obtain rfl | ne := eq_or_ne s 0
  · exact simple (m := 1) (by simp) (one.congr (.of_forall fun v => by simp only [square, neg_zero, oscillation_zero]; ring) rfl)
  refine ⟨Real.pi / s, 1, le_rfl, fun u c k => ?_⟩
  convert (((one c k).add ((one c k).comp (tendsto_atTop_add_const_right _ (Real.pi / s) tendsto_id))).const_mul 2⁻¹).add
    (((one.cancel (τ := s) (y := Real.pi / s) (by simp [mul_div_cancel₀ _ ne]) c k).add
      (one.cancel (τ := -s) (y := Real.pi / s) (by simp [mul_div_cancel₀ _ ne]) c k)).const_mul 4⁻¹) using 2
  · simp only [square, window_add k, window_mul, Function.comp, id]; ring
  · push_cast; ring

variable [IsImaginaryQuadratic k] (h : Equipped L) (K : F.SatisfiesClassicalTheorems) (t : Tempered (F.α σ))
include h K t

theorem orthogonal_or (r : Represents Θ α) : Mean (fun v => (F.α σ v).sum * conj (α v).sum) 0 ∨
    Represents Θ (F.α σ) ∧ ∀ᶠ v in cofinite, (F.α σ v).card ≤ (α v).card := by
  obtain ⟨l, each, e⟩ := exists_forms h K r
  refine or_iff_not_imp_right.2 fun no => ?_
  have zero τ (m : τ ∈ l) := (rankin K.1.some t (tempered_of_represents (each τ m)).1).resolve_right fun ⟨s, eq⟩ =>
    no ⟨funext eq ▸ represents_map_mul_osc (each τ m) s, e.mono fun v e => by
      rw [eq, e, Multiset.card_map]; exact Multiset.card_le_card (Multiset.le_bind (f := (F.α · v)) l m)⟩
  suffices Mean (fun v => (F.α σ v).sum * conj (l.bind (F.α · v)).sum) 0 from fun s =>
    residue_congr (this s) (eventually_degOne.2 (e.mono fun v e _ => by simp only [e])) rfl
  clear e each
  induction l using Multiset.induction with
  | empty => simpa using (mean_one (F := k)).mul 0
  | cons τ l ih => exact ((zero τ (by simp)).add (ih fun τ m => zero τ (by simp [m]))).congr (by simp [mul_add]) (add_zero 0)

theorem isSimple_form : IsSimple Θ (F.α σ) := fun β γ p q e => by
  have zero {β γ} (p : Represents Θ β) (e : ∀ᶠ v in cofinite, γ v ≠ 0 ∧ F.α σ v = β v + (γ : Place k → Multiset ℂ) v) :=
    (orthogonal_or h K t p).resolve_right fun ⟨_, le⟩ => have ⟨v, le, ne, e⟩ := (le.and e).exists; by simp [e, ne] at le
  have := (((zero p (e.mono fun _ e => e.2)).add (zero q (e.mono fun _ e => ⟨e.1, e.2.2.trans (add_comm ..)⟩))).add ((mean_square K.1.some t).mul (-1))) 0
  have := (residue_congr (g' := 0) this (eventually_degOne.2 (e.mono fun v e _ => by simp [e.2.2]; ring)) rfl).nonneg fun _ => le_rfl
  norm_num at this

theorem uncorrelated (no : ¬Represents Θ (F.α σ)) {L' : Lin} [World L'] {Θ' : GaussianFoundations.Integers.Theta L'}
    (back : ∀ {α : Place k → Multiset ℂ}, Represents Θ' α → Represents Θ α) {b : Place k → ℝ} {B} (le : ∀ v, |b v| ≤ B)
    (z : ℂ) (e : ∀ᶠ v in cofinite, b v = (z * (F.α σ v).sum).re) : Uncorrelated Θ' b := fun Z Fr belongs => spreads_of_windows belongs.pos le <| by
  rintro _ ⟨ρ, -, rfl⟩
  have both {d χ} (c : IsChar d χ) : Windows (fun v => (F.α σ v.1).sum * conj (χ (Fr v))) 0 ∧ Windows (fun v => conj (F.α σ v.1).sum * χ (Fr v)) 0 := by
    obtain ⟨α, r, e⟩ := belongs.char c
    obtain ⟨C, p⟩ := t.bounded (.of_forall (K.1.some.card_α σ))
    obtain ⟨-, D, q⟩ := tempered_of_represents (back r)
    have le v := norm_mul_le_of_le (p v) ((RCLike.norm_conj _).trans_le (q v))
    have m := (orthogonal_or h K t (back r)).resolve_right (no ·.1)
    exact ⟨(windows_of_mean m le).congr (e.mono fun v e => by rw [e]) rfl,
      (windows_of_mean m.star fun v => (RCLike.norm_conj _).trans_le (le v)).congr (e.mono fun v e => by simp [e]) (map_zero _)⟩
  have c : IsChar _ ρ.char := isChar_trace ρ.hom ρ.continuous ρ.mem_unitary
  refine ((((both c.star).1.mul z).add ((both c).2.mul (conj z))).mul 2⁻¹).congr ((Subtype.val_injective.tendsto_cofinite.eventually e).mono fun v e => ?_) (by simp)
  rw [e, Complex.re_eq_add_conj]; simp; ring

end FormsAsCovers.Close

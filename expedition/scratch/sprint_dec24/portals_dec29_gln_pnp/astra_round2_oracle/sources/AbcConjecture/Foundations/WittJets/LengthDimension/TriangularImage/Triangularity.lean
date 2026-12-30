module

public import AbcConjecture.Foundations.WittJets.LengthDimension.TriangularImage.ExponentCounts

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.TriangularImage
open FiniteLengthSystem PP

section Len
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem gc_mapMat (t : Matrix κ ι M.toPP.defEnd) :
    GaloisConnection (Sub.mapMat t : M.Sub ι → M.Sub κ) (Sub.comapMat t) :=
  fun _ _ => Submodule.map_le_iff_le_comap

theorem length_mapEnd_add_le_length_sup (f : M.toPP.defEnd) {A F : M.Sub ι} (h : F ≤ Sub.comapEnd f ⊥) :
    lg (A.mapEnd f : M.Sub ι) + lg F ≤ lg (A ⊔ F) := by
  rw [length_eq_mapEnd_add_inf_ker f (A ⊔ F)]
  exact add_le_add (length_strictMono.monotone ((Sub.gc_mapEnd f).monotone_l le_sup_left))
    (length_strictMono.monotone (le_inf le_sup_right h))

theorem length_mapMat_exchange (t : Matrix κ ι M.toPP.defEnd) (A : M.Sub ι) (B : M.Sub κ) :
    lg (A.mapMat t ⊔ B : M.Sub κ) - lg B = lg A - lg (A ⊓ B.comapMat t) := by
  have h := congrArg ENNReal.toReal (M.rel_mapMat t A B)
  rw [toReal_rel, toReal_rel, ValLat.rel, ValLat.rel, inf_eq_right.2 le_sup_right] at h
  exact h

theorem mapEnd_le_mapMat (t : Matrix Unit ι M.toPP.defEnd) (U : M.Sub Unit) (i : ι) :
    U.mapEnd (t () i) ≤ (U.pow ι).mapMat t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.mem_pow.2 fun k => ?_, funext fun _ => ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · simpa using hx
    · rw [Pi.single_eq_of_ne hk]
      exact U.1.zero_mem
  · rw [actEnd_apply, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]) (by simp),
      Pi.single_eq_same]
    rfl
end Len

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : BlockActionData dep) (t : WittPolynomials.Var dep → ℕ)

theorem cell_mapEnd (f : S.m.N.toPP.defEnd) :
    (S.cell t).mapEnd f = Sub.mapEnd (f * S.m.a.G.pr (S.cs t)) ⊤ := (Sub.mapEnd_mul _ _ _).symm

theorem lead_one {a : WittPolynomials.Mon dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.DegreeCeiling) :
    lg (S.cell t) - lg (S.cell t ⊓ S.ker) ≤
      lg (((S.cell t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1))).mapEnd (S.m.a.G.pr (S.cs (t + a)))) := by
  rw [← Sub.mapEnd_mul, cell_mapEnd, S.proj_mul_rho_monomial_mul_proj_self, ← cell_mapEnd]
  have h₁ := length_eq_mapEnd_add_inf_ker (S.h.μ (MvPolynomial.monomial a 1)) (S.cell t)
  have h₂ := length_strictMono.monotone (inf_le_inf_left (S.cell t) (S.ker_μ_le h))
  linarith

theorem lead_le (𝒜 : Finset (WittPolynomials.Mon dep)) (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.DegreeCeiling) :
    𝒜.card * (lg (S.cell t) - lg (S.cell t ⊓ S.ker)) ≤
      lg (𝒜.sup fun a => (S.cell t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (WittPolynomials.hgt (dep := dep) S.p) with
  | empty => simp [length_bot₂]
  | insert a s has hmin ih =>
    have kill : (s.sup fun a' => (S.cell t).mapEnd (S.h.ϱ (MvPolynomial.monomial a' 1))) ≤
        Sub.comapEnd (S.m.a.G.pr (S.cs (t + a))) ⊥ := Finset.sup_le fun a' ha' => (Sub.gc_mapEnd _ _ _).1 <| by
      rw [← Sub.mapEnd_mul, cell_mapEnd, S.proj_mul_rho_monomial_mul_proj_eq_zero (ne_of_mem_of_not_mem ha' has) (hmin a' ha'), Sub.mapEnd_zero]
    have h₁ := length_mapEnd_add_le_length_sup (A := (S.cell t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1))) _ kill
    have h₂ := lead_one S t (h a (Finset.mem_insert_self a s))
    have h₃ := ih fun a' ha' => h a' (Finset.mem_insert_of_mem ha')
    rw [Finset.sup_insert, Finset.card_insert_of_notMem has, Nat.cast_succ]
    linarith

theorem image_le_near (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : WittPolynomials.Mon dep}
    (ha : WittPolynomials.generatorDegree₂ S.p 1 a < S.P.N - 4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ) :
    (S.cell t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.sub {d | ∑ β, S.dr d β < S.P.N - 2 * Fintype.card (WittPolynomials.Var dep)} := by
  refine (S.map_ϱ a t).trans (S.m.a.G.sub_mono ?_)
  rintro d ⟨s, hs, hd⟩ -
  have one : ∀ β, S.dr d β ≤ s β / (S.p : ℝ) ^ β.1.2 + (3 * S.P.Δ + 1) := fun β => by
    have h₁ := (S.mem_cs.1 hd β).2
    have h₂ : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_self zero_le_one (one_le_pow S β)
    rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
    linarith [ht β]
  have sum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, ← bdeg_one_eq_sum_div_pow, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  have hb : (Fintype.card (WittPolynomials.Var dep) : ℝ) * 8 ≤ Fintype.card (WittPolynomials.Var dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left S.Δ_ge (Nat.cast_nonneg _)
  have hb0 : (0 : ℝ) ≤ Fintype.card (WittPolynomials.Var dep) := Nat.cast_nonneg _
  show ∑ β, S.dr d β < _
  linarith

theorem count_le_image (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (pts (fun β : WittPolynomials.Var dep => (S.p : ℝ) ^ β.1.2) 0 0 (S.P.N - 4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ)).ncard *
        (lg (S.cell t) - lg (S.cell t ⊓ S.ker)) + lg (S.m.lift (S.X.O S.P)) ≤
      lg (((S.cell t).pow _).mapMat S.Ψ ⊔ S.m.lift (S.X.O S.P) : S.m.N.Sub Unit) := by
  have fin := finite_pts (one_le_pow S) 0 0 (S.P.N - 4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ)
  have layer : 0 ≤ 4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ := by have := S.Δ_ge; positivity
  have small : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.DegreeCeiling := fun a ha β => by
    have h₁ := (reg_subset _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    rw [div_le_iff₀' (zero_lt_one.trans_le (one_le_pow S β))] at h₁
    have h₂ : S.P.N - 4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ ≤ S.DegreeCeiling := (sub_le_self _ layer).trans (Nat.le_ceil _)
    exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (one_le_pow S β)))
  have lead := lead_le S t _ small
  set F := fin.toFinset.sup fun a => (S.cell t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.cell t).pow _).mapMat S.Ψ := Finset.sup_le fun a ha =>
    mapEnd_le_mapMat S.Ψ _ ⟨a, (mem_pts.1 (fin.mem_toFinset.1 ha)).trans_le (by linarith)⟩
  have near := Finset.sup_le fun a ha => image_le_near S t ht (mem_pts.1 (fin.mem_toFinset.1 ha))
  have apart : F ⊓ S.m.lift (S.X.O S.P) = ⊥ := bot_unique <| by
    refine (inf_le_inf near S.O_le_far).trans ?_
    rw [← Grd.sub_inter, ← S.m.a.G.sub_empty]
    exact S.m.a.G.sub_mono fun d hd _ => lt_irrefl _ (lt_of_lt_of_le (α := ℝ) hd.1 hd.2)
  have add := length_modular₂ F (S.m.lift (S.X.O S.P))
  have mono := length_strictMono.monotone (sup_le_sup_right inside (S.m.lift (S.X.O S.P)))
  rw [apart, length_bot₂] at add
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith

end AbcFoundations.WittJets.AutomorphicFormDictionary.TriangularImage

module

public import AbcConjecture.Foundations.Tiling.ProductRealization.Subquotient

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.ProductColumnRowCalculus
open PP.Sub LengthRealization

variable {C R : Type} {r r' : HeightedRankFunction C R} {ρ : LengthRealization r} {ρ' : LengthRealization r'} {k₀ : Tag R}
  {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def Same (k₀ : Tag R) (W : Window ρ.M A B) (W' : Window ρ'.M A' B') (ι : Type) [Fintype ι] (S : W.N.Sub ι)
    (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', RealizationWordCorrespondence ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem low_unit (ρ : LengthRealization r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ :=
  le_antisymm (low_le ρ (fun _ : Unit => k₀) ()) (Finset.le_inf fun _ _ => le_rfl)

variable {W : Window ρ.M A B} {W' : Window ρ'.M A' B'}

namespace Same

theorem lg_eq (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      r'.N b a m = r.N b a m) {S S' T T'} (h : Same k₀ W W' ι S S') (h₀ : Same k₀ W W' ι T T') :
    W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', h₄', rfl⟩ := h₀
  rw [W.rel_read ι _ _ h₁ h₂ h₃ h₄, W'.rel_read ι _ _ h₁' h₂' h₃' h₄',
    RealizationWordCorrespondence.rel_eq (c := 1) (fun b a m => by rw [hN, one_mul]) hX hY, ENNReal.coe_one, one_mul]

theorem sup {S S' T T'} (h : Same k₀ W W' ι S S') (h₀ : Same k₀ W W' ι T T') : Same k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', h₄', rfl⟩ := h₀
  exact ⟨X ⊔ Y, X' ⊔ Y', hX.sup hY, ⟨le_sup_of_le_left h₁, sup_le h₂ h₄, W.read_sup ι _ _ h₁ h₂ h₃ h₄⟩,
    le_sup_of_le_left h₁', sup_le h₂' h₄', W'.read_sup ι _ _ h₁' h₂' h₃' h₄'⟩

theorem inf {S S' T T'} (h : Same k₀ W W' ι S S') (h₀ : Same k₀ W W' ι T T') : Same k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', h₄', rfl⟩ := h₀
  exact ⟨X ⊓ Y, X' ⊓ Y', hX.inf hY, ⟨le_inf h₁ h₃, inf_le_of_left_le h₂, W.read_inf ι _ _ h₁ h₂ h₃ h₄⟩,
    le_inf h₁' h₃', inf_le_of_left_le h₂', W'.read_inf ι _ _ h₁' h₂' h₃' h₄'⟩
end Same

structure Link (c₀ : Tag C) (k₀ : Tag R) (A B : ρ.Sub Unit) (A' B' : ρ'.Sub Unit) : Prop where
  hA : A = ρ.U c₀ ⊔ ρ.K k₀
  hB : B = ρ.K k₀
  hA' : A' = ρ'.U c₀ ⊔ ρ'.K k₀
  hB' : B' = ρ'.K k₀
  hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N b a m

namespace Link
variable {c₀ : Tag C} (L : Link c₀ k₀ A B A' B')
include L

theorem le : B ≤ A := by rw [L.hA, L.hB]; exact le_sup_right
theorem le' : B' ≤ A' := by rw [L.hA', L.hB']; exact le_sup_right

theorem map (t : Matrix κ ι ℚ) {S S'} (h : Same k₀ W W' ι S S') : Same k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, rfl⟩, h₁', h₂', rfl⟩ := h
  have hc := hX.map t
  rw [low_unit, low_unit, ← L.hB, ← L.hB'] at hc
  exact ⟨_, _, hc, ⟨le_sup_right, sup_le ((map_mono t h₂).trans (map_pow_le t A)) (pow_mono L.le),
    W.read_map t X h₁ h₂⟩, le_sup_right, sup_le ((map_mono t h₂').trans (map_pow_le t A')) (pow_mono L.le'),
    W'.read_map t X' h₁' h₂'⟩

theorem top_unit : Same k₀ W W' Unit ⊤ ⊤ := by
  have hc := RealizationWordCorrespondence.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀) (Empty.elim : Empty → _)
    (1 : Matrix Unit Unit ℚ) 0 (1 : Matrix Unit Unit ℚ)
  have e : ∀ {s : HeightedRankFunction C R} (σ : LengthRealization s), σ.U ∘ (fun _ : Unit => c₀) = fun _ => σ.U c₀ := fun _ => rfl
  simp only [rows_isEmpty, inf_top_eq, PP.Sub.map_one, low_unit, pow_unit, e, cols_one, rows_one] at hc
  rw [← L.hA, ← L.hA'] at hc
  exact ⟨_, _, hc, ⟨(pow_unit B).le.trans L.le, (pow_unit A).ge, (congrArg _ (pow_unit A).symm).trans (W.read_top _)⟩,
    (pow_unit B').le.trans L.le', (pow_unit A').ge, (congrArg _ (pow_unit A').symm).trans (W'.read_top _)⟩

theorem bot (ι : Type) [Fintype ι] : Same k₀ W W' ι ⊥ ⊥ := by
  have h := L.map (W := W) (W' := W') (0 : Matrix ι Unit ℚ) L.top_unit
  have e : ∀ (M : PP.{0} ℚ), (⊤ : M.Sub Unit).map (0 : Matrix ι Unit ℚ) = ⊥ := fun M =>
    le_bot_iff.1 (map_le_iff_le_comap.2 (comap_zero _).ge)
  rwa [e, e] at h

theorem finset_sup {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, Same k₀ W W' ι (S j) (S' j)) : Same k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.bot ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).sup ih

theorem cols (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, Same k₀ W W' Unit (U i) (U' i)) : Same k₀ W W' μ (cols q U) (cols q U') :=
  L.finset_sup univ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : Same k₀ W W' ι ⊤ ⊤ := by
  classical
  have h := L.cols (W := W) (W' := W') (1 : Matrix ι ι ℚ) fun _ => L.top_unit
  rwa [cols_one, cols_one, rows_one, rows_one, pow_top, pow_top] at h

theorem comap (t : Matrix κ ι ℚ) {T T'} (h : Same k₀ W W' κ T T') : Same k₀ W W' ι (T.comap t) (T'.comap t) := by
  obtain ⟨X, X', hX, ⟨h₁, h₂, e⟩, h₁', h₂', e'⟩ := L.top (W := W) (W' := W') ι
  obtain rfl : X = pow ι A := h₂.antisymm (ρ.M.strict (by
    rw [← W.rel_read ι _ _ (pow_mono L.le) le_rfl h₁ h₂, e]; exact W.N.rel_of_le le_top))
  obtain rfl : X' = pow ι A' := h₂'.antisymm (ρ'.M.strict (by
    rw [← W'.rel_read ι _ _ (pow_mono L.le') le_rfl h₁' h₂', e']; exact W'.N.rel_of_le le_top))
  obtain ⟨Y, Y', hY, ⟨h₃, h₄, rfl⟩, h₃', h₄', rfl⟩ := h
  exact ⟨_, _, hX.comap t hY,
    ⟨le_inf h₁ (map_le_iff_le_comap.1 ((map_pow_le t B).trans h₃)), inf_le_left, W.read_comap t Y h₃ h₄⟩,
    le_inf h₁' (map_le_iff_le_comap.1 ((map_pow_le t B').trans h₃')), inf_le_left, W'.read_comap t Y' h₃' h₄'⟩

theorem finset_inf {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, Same k₀ W W' ι (S j) (S' j)) : Same k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).inf ih

theorem rows (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, Same k₀ W W' Unit (K k) (K' k)) : Same k₀ W W' μ (rows p K) (rows p K') :=
  L.finset_inf univ fun k => L.comap _ (h k)

theorem tens {S S' T T'} (hS : Same k₀ W W' ι S S') (hT : Same k₀ W W' κ T T') :
    Same k₀ W W' (ι × κ) (S.tens T) (S'.tens T') := by
  rw [tens_eq, tens_eq]
  exact (L.finset_inf univ fun _ => L.comap _ hS).inf (L.finset_inf univ fun _ => L.comap _ hT)

theorem lg_eq {S S'} (h : Same k₀ W W' ι S S') : FiniteLengthSystem.lg S = FiniteLengthSystem.lg S' := by
  rw [FiniteLengthSystem.lg, FiniteLengthSystem.lg, h.lg_eq L.hN (L.bot ι)]

theorem basic {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', Same k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : Basic 𝒰 ι S) :
    ∃ S', Same k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit), (∀ k, Q (U' k)) ∧
      ((∃ q, S' = Tiling.cols q U') ∨ ∃ p, S' = Tiling.rows p U') := by
  obtain ⟨κ, _, U, hU, hform⟩ := basic_normal hS
  have : ∀ k, ∃ U', Same k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    · exact h𝒰 _ h
    · exact ⟨⊤, h ▸ L.top_unit, ht⟩
    · exact ⟨⊥, h ▸ L.bot Unit, hb⟩
  choose U' hU' hQ using this
  rcases hform with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨_, L.cols q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩
  · exact ⟨_, L.rows p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩
end Link

theorem cut_bounds (ρ : LengthRealization r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.cut k₀ γ c b ∧ ρ.cut k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ :=
  ⟨(ρ.isGLB_cut k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right,
    (ρ.isGLB_cut k₀ γ c b).1 ⟨0, le_rfl, by rw [zero_mul, sub_zero]⟩⟩

theorem Link.cut {γ : ℝ → C} {c : ℝ} (L : Link ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    Same k₀ W W' Unit (W.read Unit (ρ.cut k₀ γ c b)) (W'.read Unit (ρ'.cut k₀ γ c b)) := by
  refine ⟨_, _, ρ.realizationWordCorrespondence_cut ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;> rw [pow_unit]
  · rw [L.hB]; exact (cut_bounds ρ k₀ γ c b).1
  · rw [L.hA]; exact (cut_bounds ρ k₀ γ c b).2
  · rw [L.hB']; exact (cut_bounds ρ' k₀ γ c b).1
  · rw [L.hA']; exact (cut_bounds ρ' k₀ γ c b).2

end AbcFoundations.Tiling.ProductColumnRowCalculus

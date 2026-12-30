module

public import AbcConjecture.Foundations.Places.Degree
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Elements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace Arith
open PP.Sub
variable {A : Arith} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem mem_perm {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (perm e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, AbcFoundations.act A.M.W (bijectionMatrix ℚ e) z = fun k => z (e.symm k) :=
    act_pick e.symm _ (by simp [bijectionMatrix]) fun k i hi => by simpa [bijectionMatrix, ← Equiv.eq_symm_apply] using hi
  refine ⟨fun ⟨z, hz, e'⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
  · rw [← e', key]; simpa using hz
  · rw [key]; simp

private theorem mem_flat {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  have key : AbcFoundations.act A.M.W (intCastMatrix₂ ℚ (inrMatrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
    classical
    ext (j | j) <;> simp [act_apply, inrMatrix, Sum.inr.injEq]
  rw [mem_comap, key]

private theorem mem_sharp {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (sharp S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  have key : ∀ z : ι ⊕ κ → A.M.W, AbcFoundations.act A.M.W (intCastMatrix₂ ℚ (fstProjMatrix ι κ)) z = fun i => z (.inl i) :=
    act_pick Sum.inl _ (by simp [fstProjMatrix]) (by simp +contextual [fstProjMatrix])
  simp only [mem_map, key]

private def graphM [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def pullbackMatrix [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem graphM_injective [DecidableEq ι] (t : Matrix κ ι ℤ) : Function.Injective (graphM t).mulVec := by
  intro x y h
  funext i
  simpa [graphM, Matrix.fromRows_mulVec] using congrFun h (.inr i)

private theorem pullbackMatrix_injective [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (pullbackMatrix t).mulVec := by
  intro x y h
  have h₁ : x ∘ Sum.inl = y ∘ Sum.inl := funext fun i => by
    simpa [pullbackMatrix, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have h₂ : x ∘ Sum.inr = y ∘ Sum.inr := funext fun k => by
    simpa [pullbackMatrix, Matrix.fromBlocks_mulVec, h₁, Matrix.neg_mulVec] using congrFun h (.inl k)
  rw [← Sum.elim_comp_inl_inr x, h₁, h₂, Sum.elim_comp_inl_inr]

omit [Fintype ι] in
private theorem castMatrix_one [DecidableEq ι] : intCastMatrix₂ ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

omit [Fintype κ] in
private theorem act_graphM [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    AbcFoundations.act A.M.W (intCastMatrix₂ ℚ (graphM t)) x = Sum.elim (AbcFoundations.act A.M.W (intCastMatrix₂ ℚ t) x) x := by
  rw [graphM, intCastMatrix₂, Matrix.fromRows_map, act_fromRows, ← intCastMatrix₂, ← intCastMatrix₂, castMatrix_one, act_one]

private theorem act_pullbackMatrix [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    AbcFoundations.act A.M.W (intCastMatrix₂ ℚ (pullbackMatrix t)) x =
      Sum.elim (AbcFoundations.act A.M.W (intCastMatrix₂ ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k)) fun i => x (.inl i) := by
  have e : intCastMatrix₂ ℚ (pullbackMatrix t) = Matrix.fromBlocks (intCastMatrix₂ ℚ t) (-1) 1 0 := by
    ext (k | i) (i' | k') <;> simp [pullbackMatrix, Matrix.one_apply]
  rw [e, act_fromBlocks, act_neg, act_one, act_one, act_zero, add_zero, sub_eq_add_neg]

private theorem sharp_graph [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    sharp (img (graphM t) S) = img t S := by
  refine ext_mem fun y => ?_
  rw [mem_sharp]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, by rw [← e', ← e, act_graphM]; rfl⟩,
    fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, by rw [act_graphM, e]; rfl⟩⟩

private theorem flat_pull [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    flat (img (pullbackMatrix t) (subDirectSum S S')) = S ⊓ PP.Sub.comap (intCastMatrix₂ ℚ t) S' := by
  refine ext_mem fun x => ?_
  rw [mem_flat, mem_inf, mem_comap, mem_map]
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, e⟩
    rw [act_pullbackMatrix] at e
    have e₁ : (fun i => z (.inl i)) = x := funext fun i => congrFun e (.inr i)
    have e₂ : AbcFoundations.act A.M.W (intCastMatrix₂ ℚ t) (fun i => z (.inl i)) = fun k => z (.inr k) :=
      sub_eq_zero.1 (funext fun k => congrFun e (.inl k))
    rw [← e₁, e₂]
    exact ⟨hz, hz'⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨Sum.elim x (AbcFoundations.act A.M.W (intCastMatrix₂ ℚ t) x), ⟨hx, hx'⟩, ?_⟩
    rw [act_pullbackMatrix]
    simp

private theorem img_sum [DecidableEq ι] (S S' : A.M.Sub ι) :
    img (Matrix.fromCols 1 1) (subDirectSum S S') = S ⊔ S' := by
  have key : ∀ z : ι ⊕ ι → A.M.W, AbcFoundations.act A.M.W (intCastMatrix₂ ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := fun z => by
    rw [intCastMatrix₂, Matrix.fromCols_map, act_fromCols, ← intCastMatrix₂, castMatrix_one, act_one, act_one]
  refine ext_mem fun x => ?_
  rw [mem_sup, mem_map]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨_, hz.1, _, hz.2, by rw [← e, key]; rfl⟩,
    fun ⟨y, hy, y', hy', e⟩ => ⟨Sum.elim y y', ⟨hy, hy'⟩, by rw [key, ← e]; rfl⟩⟩

private theorem exists_eq_smul_castMatrix (t : Matrix κ ι ℚ) : ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • intCastMatrix₂ ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

structure CutClosed (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' →
    Q (ι ⊕ κ) (subDirectSum S S')
  perm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (perm e S)
  img : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι},
    Function.Injective g.mulVec → Q ι S → Q κ (img g S)
  flat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S)
  sharp : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q ι (sharp S)

namespace CutClosed
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : CutClosed Q)
include hQ

theorem of_isEmpty [IsEmpty κ] (S : A.M.Sub κ) : Q κ S := by
  have := hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  rwa [eq_of_isEmpty (Arith.flat _) S] at this

theorem bot_mem (ι : Type) [Fintype ι] : Q ι ⊥ := by
  have := hQ.img (0 : Matrix ι Empty ℤ) (Function.injective_of_subsingleton _) (hQ.of_isEmpty ⊥)
  rwa [Arith.img, PP.Sub.map_bot] at this

theorem top_of_equiv (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  have e' : Arith.perm e (⊤ : A.M.Sub ι) = ⊤ := ext_mem fun x => iff_of_true (mem_perm.2 (mem_top _)) (mem_top x)
  exact e' ▸ hQ.perm e h

theorem top_mem (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine Fintype.induction_empty_option (P := fun ι _ => Q ι ⊤)
    (fun α β _ e h => @top_of_equiv _ _ _ (Fintype.ofEquiv β e.symm) _ _ hQ e h) (hQ.of_isEmpty ⊤)
    (fun α _ h => ?_) ι
  have := hQ.sum h hQ.top
  rw [subDirectSum, oplus_top] at this
  exact hQ.top_of_equiv (Equiv.optionEquivSumPUnit α).symm this

theorem img_mem (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (Arith.img t S) := by
  classical
  exact sharp_graph t S ▸ hQ.sharp (hQ.img _ (graphM_injective t) h)

theorem inf_comap_mem (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S) (h' : Q κ S') :
    Q ι (S ⊓ PP.Sub.comap (intCastMatrix₂ ℚ t) S') := by
  classical
  exact flat_pull t S S' ▸ hQ.flat (hQ.img _ (pullbackMatrix_injective t) (hQ.sum h h'))

theorem of_word {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι} (h : PP.Word 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen h => exact h𝒰 _ h
  | bot ι => exact hQ.bot_mem ι
  | inf _ _ h h' =>
    have := hQ.inf_comap_mem 1 h h'
    rwa [castMatrix_one, comap_one] at this
  | sup _ _ h h' =>
    rw [← img_sum]
    exact hQ.img_mem _ (hQ.sum h h')
  | map t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := exists_eq_smul_castMatrix t
    rw [map_smul_of_isUnit hc]
    exact hQ.img_mem t' h
  | comap t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := exists_eq_smul_castMatrix t
    have := hQ.inf_comap_mem t' (hQ.top_mem _) h
    rwa [top_inf_eq, ← comap_smul_of_isUnit hc] at this
end CutClosed

end Arith
end AbcFoundations

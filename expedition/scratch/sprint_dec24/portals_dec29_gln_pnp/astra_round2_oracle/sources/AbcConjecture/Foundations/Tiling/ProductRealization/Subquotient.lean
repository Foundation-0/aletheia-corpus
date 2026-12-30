module

public import AbcConjecture.Foundations.Tiling.ProductRealization.ColumnRowCalculus
public import AbcConjecture.Foundations.Tiling.IntrinsicCalculus

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.ProductColumnRowCalculus
open PP.Sub

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section window
variable {M : Len.{0} ℚ} {A B : M.toPP.Sub Unit} (W : Window M A B) (hBA : B ≤ A)
include hBA

theorem length_read_eq_rel_toReal {S : M.toPP.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    FiniteLengthSystem.lg (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [FiniteLengthSystem.lg, ← W.read_bot, W.rel_read μ S _ hB hA le_rfl (pow_mono hBA)]

theorem read_col (v : μ → ℚ) {U : M.toPP.Sub Unit} (hU : U ≤ A) :
    W.read μ (col v U ⊔ pow μ B) = col v (W.read Unit (U ⊔ B)) := by
  have h := W.read_map (fun i (_ : Unit) => v i) (U ⊔ B) ((pow_unit B).le.trans le_sup_right)
    ((sup_le hU hBA).trans (pow_unit A).ge)
  have e : col v (U ⊔ B) ⊔ pow μ B = col v U ⊔ pow μ B := by
    rw [col_sup, sup_assoc, sup_eq_right.2 (col_le_pow v B)]
  exact (congrArg _ e.symm).trans h

theorem read_cols (q : Matrix μ ι ℚ) {U : ι → M.toPP.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (cols q U ⊔ pow μ B) = cols q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hle : ∀ i, col (fun m => q m i) (U i) ≤ pow μ A := fun i => (col_le_pow _ _).trans (pow_mono (hU i))
  unfold cols
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa using W.read_bot μ
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.read_sup μ _ _ le_sup_right
      (sup_le (hle i) (pow_mono hBA)) le_sup_right (sup_le (Finset.sup_le fun j _ => hle j) (pow_mono hBA)), ih,
      read_col W hBA _ (hU i)]

theorem read_rows (p : Matrix κ μ ℚ) {K : κ → M.toPP.Sub Unit} (hB : ∀ k, B ≤ K k) (hA : ∀ k, K k ≤ A) :
    W.read μ (pow μ A ⊓ rows p K) = rows p fun k => W.read Unit (K k) := by
  classical
  have hle : ∀ k, pow μ B ≤ (K k).comap fun _ m => p k m := fun k =>
    map_le_iff_le_comap.1 ((map_pow_le _ B).trans ((pow_unit B).le.trans (hB k)))
  unfold rows
  induction (univ : Finset κ) using Finset.induction_on with
  | empty => simpa using W.read_top μ
  | insert k s hk ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.read_inf μ _ _
      (le_inf (pow_mono hBA) (hle k)) inf_le_left (le_inf (pow_mono hBA) (Finset.le_inf fun j _ => hle j))
      inf_le_left, ih]
    exact congrArg (· ⊓ _) (W.read_comap _ _ ((pow_unit B).le.trans (hB k)) ((hA k).trans (pow_unit A).ge))
end window

def lev {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section WindowRealization
variable {C R : Type} {r : HeightedRankFunction C R} (ρ : LengthRealization r) {c₀ : C} {r₀ : R}

theorem belowC_refl (u : C) : r.BelowC u u := fun _ _ _ _ => le_rfl
theorem belowR_refl (τ : R) : r.BelowR τ τ := fun _ _ _ _ => le_rfl

theorem rel_cols [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (cols q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rwa [Matrix.one_mul, show ρ.K ∘ (fun _ : μ => k₀) = fun _ => ρ.K k₀ from rfl, rows_one] at h

theorem le_high (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem low_le (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem le_sup_of_belowC {u : C} (h : r.BelowC u c₀) (c : ℝ) (k₀ : Tag R) : ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.le_of_belowC h c fun _ : Unit => k₀).trans (sup_le_sup_left (low_le ρ (fun _ : Unit => k₀) ()) _)

theorem row_mem_high (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (cols q (ρ.U ∘ a)).1) : (fun _ => act _ p x k) ∈ (ρ.high a).1 :=
  mem_pow.1 (map_pow_le p _ ⟨x, cols_le_pow q (le_high ρ a) hx, rfl⟩) k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.BelowC (a i) c₀) (hb : ∀ k, r.BelowR (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem cols_inf_pow_le :
    cols q (ρ.U ∘ lev 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ rows p (ρ.K ∘ lev 0 b) := fun x hx =>
  mem_rows.2 fun k => ρ.le_of_belowR (hb k) 0 (lev 0 a)
    ⟨mem_pow.1 (map_pow_le p _ ⟨x, hx.2, rfl⟩) k, row_mem_high ρ _ q p k hx.1⟩

include hb in
theorem rel_cols_inf_rows [DecidableEq μ] :
    r.N (lev 0 b) (lev 0 a) (p * q) +
      ρ.M.rel (cols q (ρ.U ∘ lev 0 a) ⊓ rows p (ρ.K ∘ lev 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (lev 0 fun _ => r₀) (lev 0 a) q := by
  have h₀ := cols_inf_pow_le ρ (a := a) hb q p
  rw [← ρ.rel_eq, show lev 0 (fun _ : μ => r₀) = fun _ => ⟨r₀, 0⟩ from rfl, ← rel_cols ρ,
    ← ρ.M.rel_inf (cols q _) (pow μ _), ρ.M.rel_add (le_inf inf_le_left h₀) inf_le_left, ρ.M.rel_inf]
  congr 1
  refine ρ.M.rel_congr (le_antisymm ?_ (inf_le_inf_left _ inf_le_right))
  exact le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)

include ha hb in
theorem cols_inf_rows_mod :
    (cols q (ρ.U ∘ lev 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓ rows p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      cols q (ρ.U ∘ lev 0 a) ⊓ rows p (ρ.K ∘ lev 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ rows p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    mem_rows.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (mem_pow.1 (map_pow_le p _ ⟨x, hx, rfl⟩) k)
  rw [sup_comm, sup_inf_assoc_of_le _ hK, sup_comm]
  congr 1
  refine ext_mem fun x => and_congr_right fun hx => mem_rows.trans (Iff.trans (forall_congr' fun k => ?_) mem_rows.symm)
  have hy := row_mem_high ρ _ q p k hx
  revert hy
  generalize (fun _ : Unit => act _ p x k) = y
  intro hy
  constructor
  · intro h
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_sup.1 h
    refine (ρ.K ⟨b k, 0⟩).1.add_mem hu.2
      (ρ.le_of_belowR (hb k) 0 (fun o : Option ι => o.elim ⟨c₀, 0⟩ (lev 0 a)) ⟨hz, ?_⟩)
    have h₁ : ρ.high (lev 0 a) ≤ ρ.high fun o : Option ι => o.elim ⟨c₀, 0⟩ (lev 0 a) :=
      Finset.sup_le fun i _ => le_high ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (lev 0 a)) (some i)
    have h₂ := le_high ρ (fun o : Option ι => o.elim ⟨c₀, 0⟩ (lev 0 a)) none hu.1
    simpa using Submodule.sub_mem _ (h₁ hy) h₂
  · intro h
    let β : Bool → Tag R := fun o => if o then ⟨r₀, 0⟩ else ⟨b k, 0⟩
    have h₁ : ρ.high (lev 0 a) ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.low β := Finset.sup_le fun i _ => ρ.le_of_belowC (ha i) 0 β
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_sup.1 (h₁ hy)
    refine mem_sup.2 ⟨u, ⟨hu, ?_⟩, z, low_le ρ β true hz, rfl⟩
    simpa using Submodule.sub_mem (ρ.K ⟨b k, 0⟩).1 h (low_le ρ β false hz)

abbrev RealizationSubquotient (c₀ : C) (r₀ : R) := Window ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : RealizationSubquotient ρ c₀ r₀)

def img (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def ker (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem img_plain : img W c₀ = ⊤ := by rw [img, ← W.read_top Unit, pow_unit]

theorem ker_plain : ker W r₀ = ⊥ := 
  (congrArg _ ((sup_eq_right.2 inf_le_right).trans (pow_unit _).symm)).trans (W.read_bot Unit)

include ha hb in
theorem length_image_inf_kernel :
    FiniteLengthSystem.lg (M := W.N) (cols q (fun i => img W (a i)) ⊓ rows p fun k => ker W (b k)) =
      r.N (lev 0 fun _ => r₀) (lev 0 a) q - r.N (lev 0 b) (lev 0 a) (p * q) := by
  classical
  have hU : ∀ i, (ρ.U ∘ lev 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun i => le_sup_of_belowC ρ (ha i) 0 _
  have hX := sup_le (cols_le_pow q hU) (pow_mono le_sup_right)
  have hK : pow μ (ρ.K ⟨r₀, 0⟩) ≤ rows p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    mem_rows.2 fun k => (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ _) (mem_pow.1 (map_pow_le p _ ⟨x, hx, rfl⟩) k)
  have h₁ := read_cols W le_sup_right q hU
  have h₂ := read_rows W le_sup_right p (K := fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
    (fun _ => le_sup_right) fun _ => sup_le_sup_right inf_le_left _
  have h₃ := rel_cols_inf_rows ρ (a := a) hb q p
  unfold img ker
  erw [← h₁]
  rw [← h₂, ← W.read_inf μ _ _ le_sup_right hX (le_inf (pow_mono le_sup_right) hK) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hX, cols_inf_rows_mod ρ ha hb, length_read_eq_rel_toReal W le_sup_right le_sup_right
      ((sup_le_sup_right inf_le_left _).trans hX), ρ.M.rel_sup_left, eq_sub_iff_add_eq']
  have hfin := (ENNReal.add_ne_top.1 (h₃.trans_ne ENNReal.coe_ne_top)).2
  rw [← ENNReal.coe_toReal, ← ENNReal.coe_toReal, ← h₃, ENNReal.toReal_add ENNReal.coe_ne_top hfin]

include ha in
theorem subquotient_length_cols : FiniteLengthSystem.lg (M := W.N) (cols q fun i => img W (a i)) = r.N (lev 0 fun _ => r₀) (lev 0 a) q := by
  have h := length_image_inf_kernel (b := (Empty.elim : Empty → R)) ha (fun k => k.elim) q 0 W
  rwa [rows_isEmpty, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem subquotient_length_rows [DecidableEq μ] : FiniteLengthSystem.lg (M := W.N) (rows p fun k => ker W (b k)) =
    r.N (lev 0 fun _ => r₀) (lev 0 fun _ => c₀) (1 : Matrix μ μ ℚ) - r.N (lev 0 b) (lev 0 fun _ => c₀) p := by
  have h := length_image_inf_kernel (a := fun _ : μ => c₀) (fun _ => belowC_refl c₀) hb 1 p W
  rwa [img_plain, cols_one, rows_one, pow_top, top_inf_eq, Matrix.mul_one] at h
end WindowRealization

end AbcFoundations.Tiling.ProductColumnRowCalculus

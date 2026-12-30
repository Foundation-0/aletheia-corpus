import PCurvature.ConjugateConnections.GeometricSpaces.GFunctionSpaces
import PCurvature.ConjugateConnections.GeometricSpaces.FrameOperations
import PCurvature.ConjugateConnections.GeometricSpaces.Defs

noncomputable section
namespace PCurvatureTheory.Conjugate.Geometric
open Polynomial Matrix
open scoped PowerSeries Kronecker

variable {F R R' ι κ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {e : F →+* ℂ} {q : ℂ[X]} {c : ℂ → ℂ → Matrix ι ι F}

variable (κ) in
def copies [Zero R] (U : Matrix ι ι R) : Matrix (ι × ι × κ) κ R := .of fun x t => if x.2.2 = t then U x.1 x.2.1 else 0

theorem copies_map [CommRing R] [CommRing R'] (f : R →+* R') (U : Matrix ι ι R) : (copies κ U).map f = copies κ (U.map f) := by
  ext; simp [copies, apply_ite f]

theorem rowAt_copies [Field R] (U : Matrix ι ι R⟦X⟧) (h t) : rowAt 0 (copies κ U) h t = pair (.of fun i j => h (j, i, t)) U := by
  simpa [rowAt_apply, copies, pair, trace, Matrix.mul_apply, Fintype.sum_prod_type] using Finset.sum_comm

variable (κ) in
def left (B : Matrix ι ι ℂ) : Matrix (ι × κ) (ι × κ) ℂ := B⁻¹ᵀ ⊗ₖ 1

theorem isUnit_left {B : Matrix ι ι ℂ} (h : IsUnit B) : IsUnit (left κ B) := IsUnit.kronecker (by simpa) isUnit_one

theorem output_eq {Y : ℂ → Matrix ι ι ℂ} {S : Sys ℂ ι} {B : Matrix ι ι ℂ} (hB : IsUnit B) (τ : F ≃ₐ[ℚ] F)
    (h : ∀ h0, expansion Y 0 = (S.shift 0 h0).fund * B.map (PowerSeries.C (R := ℂ))) :
    expansion (fun x => Y x ⊗ₖ left κ B) 0 * (copies κ (1 : Matrix ι ι F)).map (fun x => PowerSeries.C (e (τ x))) = copies κ S.fund := by
  have : S.fund = expansion Y 0 * B⁻¹.map (PowerSeries.C (R := ℂ)) := by
    rw [h (coeff_zero_eq_eval_zero S.q ▸ S.unit), Matrix.mul_assoc, ← Matrix.map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB)]
    simp [Sys.shift]
  rw [expansion_kronecker, this]
  refine Matrix.ext fun x t => ?_
  by_cases h : x.2.2 = t <;> simp [copies, left, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, apply_ite τ, apply_ite e, apply_ite PowerSeries.C, h]

theorem conj_kronecker (τ) : conj e τ (fun a z => c a z ⊗ₖ (1 : Matrix κ κ F)) = fun a z => conj e τ c a z ⊗ₖ 1 := by
  ext a z i j; by_cases h : i.2 = j.2 <;> simp [conj, Matrix.one_apply, h]

theorem conj_blocks (τ) (c' : ℂ → ℂ → Matrix κ κ F) :
    conj e τ (fun a z => fromBlocks (c a z) 0 0 (c' a z)) = fun a z => fromBlocks (conj e τ c a z) 0 0 (conj e τ c' a z) := by
  ext a z : 2; simp [conj, fromBlocks_map]

theorem presented_solutions {S : (F ≃ₐ[ℚ] F) → Sys ℂ ι} (h : ∀ τ, Has (S τ) q (conj e τ c)) :
    Presented (κ := Empty) e q 0 (fun τ => copies Unit (S τ).fund) fun _ => 0 := by
  refine ⟨(h 1).1, (h 1).1, fun a z => c a z ⊗ₖ 1, copies Unit 1, 0, fun τ => ?_⟩
  obtain ⟨h0, Y, hY, sol⟩ := h τ
  obtain ⟨an, unit, -⟩ := hY 0 h0
  rw [conj_kronecker]
  exact ⟨_, 1, realises_kronecker hY (isUnit_left unit), isUnit_one, output_eq unit τ (expansion_eq an (sol 0 h0).2), by simp⟩

theorem map_shift (S : Sys F ι) {α : F} (h) (e : F →+* ℂ) : ∃ h', (S.shift α h).fund.map (PowerSeries.map e) = ((S.map e).shift (e α) h').fund :=
  ⟨by simpa [Sys.map] using h, by rw [← Sys.fund_map]; simp [Sys.map, Sys.shift, Function.comp_def]⟩

theorem map_expand (S : Sys F ι) (Q hQ) : (S.expand Q hQ).map e = (S.map e).expand Q hQ := by
  simp only [Sys.map, Sys.expand, Sys.mk.injEq, Polynomial.map_expand, true_and]
  exact Matrix.ext (by simp [Polynomial.map_expand])

variable (κ) in
def differences [CommRing R] (U V : Matrix ι ι R) : Matrix (ι × ι × κ ⊕ ι × ι × κ) (ι × ι × κ) R := fromRows (U ⊗ₖ 1) (-(V ⊗ₖ 1))

theorem differences_map [CommRing R] [CommRing R'] (f : R →+* R') (U V : Matrix ι ι R) :
    (differences κ U V).map f = differences κ (U.map f) (V.map f) := by
  ext (i | i) j <;> simp [differences, Matrix.one_apply, apply_ite f]

theorem presented_pairs {S : (F ≃ₐ[ℚ] F) → Sys F ι} (h : ∀ τ, Has ((S τ).map e) q (conj e τ c)) {α : F} {Q : ℕ} (hQ : Q ≠ 0) (fix : α ^ Q = α)
    (hα : q.eval (e α) ≠ 0) (hS : ∀ τ, IsUnit ((S τ).q.eval α)) (hT : ∀ τ, IsUnit (((S τ).expand Q hQ).q.eval α)) :
    Presented e (q * expand ℂ Q q) (e α) (fun τ => (fromBlocks (copies κ (S τ).fund) 0 0 (copies κ ((S τ).expand Q hQ).fund)).map (PowerSeries.map e))
      fun τ => (differences κ ((S τ).shift α (hS τ)).fund (((S τ).expand Q hQ).shift α (hT τ)).fund).map (PowerSeries.map e) := by
  replace fix : e α ^ Q = e α := by rw [← map_pow, fix]
  refine ⟨by simp [hQ, (h 1).1], by simp [fix, hα], fun a z => fromBlocks (c a z ⊗ₖ 1) 0 0 (c (a ^ Q) (z ^ Q) ⊗ₖ 1),
    fromBlocks (copies κ 1) 0 0 (copies κ 1), fromRows 1 (-1), fun τ => ?_⟩
  obtain ⟨h0, Y, hY, sol⟩ := h τ
  obtain ⟨an, unit, -⟩ := hY 0 h0
  obtain ⟨an', unit', -⟩ := hY _ hα
  have hD := isUnit_left (κ := κ) unit
  rw [conj_blocks, conj_kronecker, conj_kronecker]
  refine ⟨_, _, realises_blocks (realises_kronecker hY hD) (realises_kronecker (realises_pow hY Q) hD), IsUnit.kronecker unit' hD, ?_, ?_⟩
  · rw [expansion_blocks, fromBlocks_map, fromBlocks_multiply]
    simp [fromBlocks_map, hQ, output_eq unit τ (expansion_eq an (sol 0 h0).2),
      output_eq unit τ (expansion_pow hQ (zero_pow hQ) an (sol 0 h0).2), copies_map, ← Sys.fund_map, map_expand]
  obtain ⟨h₁, e₁⟩ := map_shift _ (hS τ) e
  obtain ⟨h₂, e₂⟩ := map_expand (e := e) (S τ) Q hQ ▸ map_shift _ (hT τ) e
  simp [expansion_blocks, expansion_kronecker, differences_map, e₁, e₂, fix, expansion_eq an' (sol _ hα).2 h₁, expansion_pow hQ fix an' (sol _ hα).2 h₂]
  have : (Y (e α) (e α) ⊗ₖ left κ (Y 0 0)).map (PowerSeries.C (R := ℂ)) =
    (Y (e α) (e α)).map (PowerSeries.C (R := ℂ)) ⊗ₖ (left κ (Y 0 0)).map (PowerSeries.C (R := ℂ)) := Matrix.ext (by simp)
  simp [this, differences, fromRows_map, fromBlocks_mul_fromRows, Matrix.map_neg, ← mul_kronecker_mul]

theorem copies_mem {S : Sys F ι} (h : S.IsG) (i j) : copies κ S.fund i j ∈ gSeries F := ite_mem.2 ⟨fun _ => fund_mem h .., fun _ => zero_mem _⟩

theorem good_solutions {S : Sys F ι} (h : S.IsG) : Good (κ := Empty) (copies Unit S.fund) 0 := ⟨copies_mem h, by simp, 0, by simp, Subsingleton.elim ..⟩

theorem good_pairs {S T U V : Sys F ι} (hS : S.IsG) (hT : T.IsG) (hU : U.IsG) (hV : V.IsG) :
    Good (fromBlocks (copies κ S.fund) 0 0 (copies κ T.fund)) (differences κ U.fund V.fund) := by
  have mem {S : Sys F ι} (h : S.IsG) (i j) : (S.fund ⊗ₖ (1 : Matrix (ι × κ) (ι × κ) F⟦X⟧)) i j ∈ gSeries F :=
    mul_mem (fund_mem h ..) (ite_mem.2 ⟨fun _ => one_mem _, fun _ => zero_mem _⟩)
  refine ⟨by simp [copies_mem, hS, hT], Sum.rec (mem hU) fun i j => neg_mem (mem hV i j), fromCols (U.dual.fund ⊗ₖ 1)ᵀ 0,
    by rintro i (j | j); exacts [mem hU.dual j i, zero_mem _], ?_⟩
  simp [differences, fromCols_mul_fromRows, Sys.fund_dual, ← kroneckerMap_transpose, ← mul_kronecker_mul,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 U.isUnit_fund)]

theorem solutions_eq (U : Matrix ι ι F⟦X⟧) (N W) : solutions U N W = space (κ := Empty) 0 (copies Unit U) 0 N W := by
  refine congrArg _ (Set.ext fun v => ⟨fun ⟨h, deg, eq⟩ => ?_, fun ⟨h, deg, _, eq⟩ => ?_⟩)
  · exact ⟨fun x => h x.2.1 x.1, fun _ => deg .., Subsingleton.elim .., funext fun k => by rw [eq, cut_apply, rowAt_copies]; rfl⟩
  · exact ⟨.of fun i j => h (j, i, ()), fun _ _ => deg _, by simp [eq, rowAt_copies]⟩

theorem pairs_eq {S T : Sys F ι} {α : F} (hS hT N W) : pairs κ S T α N W =
    space α (fromBlocks (copies κ S.fund) 0 0 (copies κ T.fund)) (differences κ (S.shift α hS).fund (T.shift α hT).fund) N W := by
  have out (h) : rowAt 0 (fromBlocks (copies κ S.fund) 0 0 (copies κ T.fund)) h =
      Sum.elim (rowAt 0 (copies κ S.fund) (h ∘ .inl)) (rowAt 0 (copies κ T.fund) (h ∘ .inr)) := by
    simp [rowAt_eq, vecMul_fromBlocks, Function.comp_def]
  have cond (h x) : rowAt α (differences κ (S.shift α hS).fund (T.shift α hT).fund) h x =
      flatAt S α hS (.of fun i j => h (.inl (j, i, x.2.2))) x.2.1 x.1 - flatAt T α hT (.of fun i j => h (.inr (j, i, x.2.2))) x.2.1 x.1 := by
    simp [rowAt_apply, differences, flatAt, Matrix.mul_apply, Fintype.sum_prod_type (α₂ := ι × κ), Matrix.one_apply, sub_eq_add_neg]
  refine congrArg _ (Set.ext fun v => ⟨fun ⟨_, _, H⟩ => ?_, fun ⟨h, deg, van, eq⟩ => ⟨hS, hT, fun t => ?_⟩⟩)
  · choose h h' H eq using H
    refine ⟨Sum.elim (fun x => h x.2.2 x.2.1 x.1) fun x => h' x.2.2 x.2.1 x.1, by simp [H], cut_eq_zero.2 fun x => by rw [cond]; exact (H ..).2.2, ?_⟩
    ext ⟨t | t, k⟩ <;> simp [out, rowAt_copies, eq] <;> rfl
  · exact ⟨.of fun i j => h (.inl (j, i, t)), .of fun i j => h (.inr (j, i, t)),
      fun i j => ⟨deg _, deg _, cond h (j, i, t) ▸ cut_eq_zero.1 van _⟩, by simp [eq, out, rowAt_copies]⟩

end PCurvatureTheory.Conjugate.Geometric

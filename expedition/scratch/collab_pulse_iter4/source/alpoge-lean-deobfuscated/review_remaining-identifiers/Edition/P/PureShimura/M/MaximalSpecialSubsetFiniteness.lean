/- Reading edition
Develops monotonicity and projective-equivalence lemmas for closed sets, homogeneous forms
and graded translations, then reduces finiteness of maximal special subsets to irreducible
pieces, finite covers and coarser families.
-/

import P.Siegel.C.CountableSubfieldClosure
import P.PureShimura.B.BihomogeneousSeparatedExpansion
import P.SpecialSubvarieties.F.FiniteIndexClosedSetTransfer

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ZilberPinkStatement2
open MvPolynomial Set
open Siegel2.F hiding Closed2 Subvariety2 dim sectionMassDefect Optimal2 chains2
open Siegel2 (NonzeroScalarProportional)
open Siegel4.FiniteIndexZilberPink (closed_iff2 PeriodRepresentation)
variable {A κ : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} {SpecialSet2 isSpecial : Set A → Prop} {V S : Set A}

abbrev MaximalSpecial (SpecialSet2 : Set A → Prop) (V : Set A) : Set A → Prop := Maximal fun S => SpecialSet2 S ∧ S ⊆ V
theorem closed_mono_family (h : 𝓕 ⊆ 𝓕') (c : Siegel2.F.Closed2 X 𝓕 V) : Siegel2.F.Closed2 X 𝓕' V := c.imp fun _ a => ⟨a.1.trans h, a.2⟩
theorem span_mono2 (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') : formsOver θ K ⊆ formsOver θ K' :=
  fun _ ⟨k, P, a, b, c⟩ => ⟨k, P, a, fun m => h (b m), c⟩
section
variable (n1 : hNPos4) (n : NoetherianClosedSystem X 𝓕)
include n1 n
theorem eq_of_subset_dim_le2 {W W'} (a : Siegel2.F.Subvariety2 X 𝓕 W) (b : Siegel2.F.Subvariety2 X 𝓕 W') (l : W ⊆ W') (d : Siegel2.F.dim X 𝓕 W' ≤ Siegel2.F.dim X 𝓕 W) : W = W' :=
  by_contra fun e => (((n1 _ _ _ n).2.2.2.2 W a).2 W' b (l.ssubset_of_ne e)).not_ge d
theorem optimal_of_maximal_special (s : hasSpecialClosure X 𝓕 SpecialSet2) (h : MaximalSpecial SpecialSet2 V S) : Siegel2.F.Optimal2 X 𝓕 SpecialSet2 V S := ⟨s.1 S h.1.1, h.1.2, fun W w l u => by
  have a : sInf {m | ∃ T, SpecialSet2 T ∧ S ⊆ T ∧ Siegel2.F.dim X 𝓕 T = m} ≤ Siegel2.F.dim X 𝓕 S := Nat.sInf_le ⟨S, h.1.1, subset_rfl, rfl⟩
  obtain ⟨T₀, t₀, -⟩ := s.2 W w
  obtain ⟨T, t1, t2, hDimEqInf⟩ := Nat.sInf_mem (s := {m | ∃ T, SpecialSet2 T ∧ W ⊆ T ∧ Siegel2.F.dim X 𝓕 T = m}) ⟨_, T₀, t₀.1, t₀.2, rfl⟩
  have : Siegel2.F.dim X 𝓕 W < Siegel2.F.dim X 𝓕 T := not_le.1 fun d => l.2 (h.2 ⟨eq_of_subset_dim_le2 n1 n w (s.1 T t1) t2 d ▸ t1, u⟩ l.1)
  unfold Siegel2.F.sectionMassDefect
  omega⟩
theorem exists_maximal_special (s : ∀ S, SpecialSet2 S → Siegel2.F.Subvariety2 X 𝓕 S) (h : SpecialSet2 S) (l : S ⊆ V) : ∃ Q, MaximalSpecial SpecialSet2 V Q ∧ S ⊆ Q := by
  have hDimsBddAbove : BddAbove (Siegel2.F.dim X 𝓕 '' {T | (SpecialSet2 T ∧ T ⊆ V) ∧ S ⊆ T}) :=
    ⟨Siegel2.F.dim X 𝓕 X, forall_mem_image.2 fun T t => (n1 _ _ _ n).2.2.2.1 _ _ (closed_iff2.1 (s T t.1.1).1).1⟩
  obtain ⟨Q, ⟨a, b⟩, e⟩ := Nat.sSup_mem ⟨_, mem_image_of_mem _ (show S ∈ {T | (SpecialSet2 T ∧ T ⊆ V) ∧ S ⊆ T} from ⟨⟨h, l⟩, subset_rfl⟩)⟩ hDimsBddAbove
  exact ⟨Q, ⟨a, fun T t u => (eq_of_subset_dim_le2 n1 n (s Q a.1) (s T t.1) u ((le_csSup hDimsBddAbove ⟨T, ⟨t, b.trans u⟩, rfl⟩).trans e.ge)).ge⟩, b⟩
theorem maximal_finite_of_finite_cover (s : ∀ S, SpecialSet2 S → Siegel2.F.Subvariety2 X 𝓕 S) {𝒞 : Set (Set A)} (f : 𝒞.Finite) (c : ∀ Y ∈ 𝒞, Siegel2.F.Closed2 X 𝓕 Y ∧ Y ⊆ V)
    (h : ∀ Y ∈ 𝒞, {S | MaximalSpecial SpecialSet2 Y S}.Finite) (u : ∀ S, SpecialSet2 S → S ⊆ V → S ⊆ ⋃₀ 𝒞) : {S | MaximalSpecial SpecialSet2 V S}.Finite :=
  (f.biUnion h).subset fun S a =>
    let ⟨Y, y, l⟩ := ((n1 _ _ _ n).2.2.1 𝒞 f fun Y y => (c Y y).1).2 S (s S a.1.1) (u S a.1.1 a.1.2)
    mem_biUnion y ⟨⟨a.1.1, l⟩, fun _ t => a.2 ⟨t.1, t.2.trans (c Y y).2⟩⟩
theorem maximal_finite_of_irreducible (s : ∀ S, SpecialSet2 S → Siegel2.F.Subvariety2 X 𝓕 S) (v : Siegel2.F.Closed2 X 𝓕 V)
    (h : ∀ Y, Siegel2.F.Subvariety2 X 𝓕 Y → Y ⊆ V → {S | MaximalSpecial SpecialSet2 Y S}.Finite) : {S | MaximalSpecial SpecialSet2 V S}.Finite :=
  maximal_finite_of_finite_cover n1 n s ((n1 _ _ _ n).2.1 V v).1 (fun _ y => ⟨y.1.1.1, y.1.2⟩) (fun Y y => h Y y.1.1 y.1.2)
    fun _ _ l => l.trans ((n1 _ _ _ n).2.1 V v).2.le
variable {G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} (c : PeriodRepresentation a Λ X 𝓕 𝓕') (s : ∀ S, SpecialSet2 S → Siegel2.F.Subvariety2 X 𝓕 S)
  (s2 : ∀ S', isSpecial S' ↔ ∃ S, SpecialSet2 S ∧ S' = hom_isSaturated a ⊤ S)
include c s s2
theorem maximal_finite_of_image_transfer (n' : NoetherianClosedSystem X 𝓕') (s1 : ∀ S, SpecialSet2 S → ∀ γ, SpecialSet2 (a γ '' S))
    (h : ∀ V, Siegel2.F.Subvariety2 X 𝓕' V → {S | MaximalSpecial isSpecial V S}.Finite) (V₀) (v₀ : Siegel2.F.Subvariety2 X 𝓕 V₀) : {S | MaximalSpecial SpecialSet2 V₀ S}.Finite := by
  by_contra hVZero3
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | Siegel2.F.Subvariety2 X 𝓕 V ∧ ¬ {S | MaximalSpecial SpecialSet2 V S}.Finite} ⟨V₀, v₀, hVZero3⟩ fun _ u => u.1.1
  choose! f f1 f2 using fun S' => (s2 S').1
  have i := (n1 _ _ _ n).1
  have hActionOnW := fun {W} (w : Siegel2.F.Subvariety2 X 𝓕 W) => Siegel4.FiniteIndexZilberPink.subset_saturate c.act (closed_iff2.1 w.1).1
  refine hV (maximal_finite_of_finite_cover n1 n s (((h _ (c.sub2 v)).biUnion fun S' u => (c.finite_top _ (s _ (f1 S' u.1.1)).1).1).image (V ∩ ·)) ?_ ?_ ?_)
  · rintro _ ⟨T, t, rfl⟩
    obtain ⟨S', u, γ, -, rfl⟩ := mem_iUnion₂.1 t
    exact ⟨i _ _ v.1 (s _ (s1 _ (f1 S' u.1.1) γ)).1, inter_subset_left⟩
  · rintro _ ⟨T, t, rfl⟩
    obtain ⟨S', u, γ, -, rfl⟩ := mem_iUnion₂.1 t
    have w := s1 _ (f1 S' u.1.1) γ
    refine maximal_finite_of_irreducible n1 n s (i _ _ v.1 (s _ w).1) fun Y y l => by_contra fun z => hV ?_
    have l' := (m ⟨y, z⟩ (l.trans inter_subset_left)).trans (l.trans inter_subset_right)
    have := c.strict n.wf v.1 (s _ w) l' (fun _ ⟨x, x1, hImageEq⟩ => u.1.2 ((f2 S' u.1.1).ge ⟨γ, trivial, x, x1, hImageEq.symm⟩))
    exact (finite_singleton _).subset fun S b => (b.1.2.trans l').antisymm (b.2 ⟨w, this⟩ (b.1.2.trans l'))
  · intro S b l x u
    obtain ⟨Q, q, l'⟩ := exists_maximal_special n1 n' (SpecialSet2 := isSpecial) (fun S' t => (f2 S' t).symm ▸ c.sub2 (s _ (f1 S' t))) ((s2 _).2 ⟨S, b, rfl⟩)
      (Siegel4.FiniteIndexZilberPink.saturate_mono l)
    obtain ⟨γ, -, y, hyMem, y2⟩ := (f2 Q q.1.1).le (l' (hActionOnW (s S b) u))
    exact ⟨_, ⟨_, mem_biUnion q ⟨γ, trivial, rfl⟩, rfl⟩, l u, y, hyMem, y2.symm⟩
theorem maximal_finite_of_coarser_family (h : ∀ V, Siegel2.F.Subvariety2 X 𝓕 V → {S | MaximalSpecial SpecialSet2 V S}.Finite) (v : Siegel2.F.Closed2 X 𝓕' V) : {S | MaximalSpecial isSpecial V S}.Finite :=
  ((maximal_finite_of_irreducible n1 n s ((c.cl V).1 v).1 fun Y y _ => h Y y).image (hom_isSaturated a ⊤)).subset fun S' b => by
    obtain ⟨S, u, rfl⟩ := (s2 S').1 b.1.1
    obtain ⟨Q, q, l⟩ := exists_maximal_special n1 n s u ((Siegel4.FiniteIndexZilberPink.subset_saturate c.act (closed_iff2.1 (s S u).1).1).trans b.1.2)
    exact ⟨Q, q, (b.2 ⟨(s2 _).2 ⟨Q, q.1.1, rfl⟩, (Siegel4.FiniteIndexZilberPink.saturate_mono q.1.2).trans ((c.cl V).1 v).2.le⟩ (Siegel4.FiniteIndexZilberPink.saturate_mono l)).antisymm
      (Siegel4.FiniteIndexZilberPink.saturate_mono l)⟩
end

theorem pow_bound_le_counting_bound (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ, (d : ℝ) ≤ C * ((c * d ^ k + 1 : ℕ) : ℝ) ^ ((k + 1 + 1 : ℕ) : ℝ)⁻¹ → d ≤ D := by
  refine ⟨⌈C⌉₊ ^ (k + 1 + 1) * (c + 1), fun d h => ?_⟩
  obtain rfl | d0 := d.eq_zero_or_pos
  · exact Nat.zero_le _
  have := pow_le_pow_left₀ d.cast_nonneg (h.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))) (k + 1 + 1)
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) (by omega)] at this
  have t : d ^ (k + 1 + 1) ≤ ⌈C⌉₊ ^ (k + 1 + 1) * (c * d ^ k + 1) := by exact_mod_cast this
  have p := pow_pos d0 k
  refine le_of_mul_le_mul_right (((pow_succ' d k).ge.trans (Nat.pow_le_pow_right d0 (Nat.le_succ _))).trans (t.trans ?_)) p
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)
variable {θ : A → κ → ℂ} {p q : A} {σ : ℂ ≃+* ℂ}
theorem orthogonal_symm3 {x y : κ → ℂ} (h : NonzeroScalarProportional x y) : NonzeroScalarProportional y x :=
  let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem orthogonal_trans2 {x y z : κ → ℂ} (h : NonzeroScalarProportional x y) (h' : NonzeroScalarProportional y z) : NonzeroScalarProportional x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem supportDegreeAtMost_of_proj_equiv {E d} {x y : κ → ℂ} (h : BoundedAlgebraicDegree E d x) (e : NonzeroScalarProportional x y) : BoundedAlgebraicDegree E d y := by
  obtain ⟨s, a, rfl⟩ := e
  exact h.imp fun L b => ⟨b.1, b.2.1, fun i j => (congrArg (· ∈ L) (mul_div_mul_left (x j) (x i) a)).mpr (b.2.2 i j)⟩
theorem proportional_normalized2 {c₀} (h : θ p c₀ ≠ 0) : NonzeroScalarProportional (θ p) (embed2 θ c₀ p) := ⟨_, inv_ne_zero h, funext fun _ => div_eq_inv_mul _ _⟩
theorem eval_homogeneous_eq_zero_iff {x y : κ → ℂ} (e : NonzeroScalarProportional x y) {P : MvPolynomial κ ℂ} {k} (h : P.IsHomogeneous k) : eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, a, rfl⟩ := e
  rw [TranscendenceData.toFiltration_smul2 h, mul_eq_zero, or_iff_right (pow_ne_zero _ a)]
theorem symm6 (h : GaloisRelated X θ σ p q) : GaloisRelated X θ σ.symm q p := by
  obtain ⟨a, b, s, c, e⟩ := h
  exact ⟨b, a, orthogonal_symm3 ⟨σ.symm s, (map_ne_zero _).2 c, funext fun i => by simp [e]⟩⟩
theorem eval_map_homogeneous_eq_zero_iff (h : GaloisRelated X θ σ p q) {P : MvPolynomial κ ℂ} {k} (a : P.IsHomogeneous k) :
    eval (θ q) (map σ.toRingHom P) = 0 ↔ eval (θ p) P = 0 := by
  rw [eval_homogeneous_eq_zero_iff h.2.2 (a.map _), ← σ.map_eq_zero_iff (x := eval (θ p) P)]
  exact Eq.congr_left (map_eval σ.toRingHom (θ p) P).symm
theorem mem_algClosure_of_gradedTranslation (h : GaloisRelated X θ σ p q) {x y} (h' : GaloisRelated X θ σ x y) (m : x ∈ pointClosureOver X θ AlgNumbers p) : y ∈ pointClosureOver X θ AlgNumbers q := ⟨h'.2.1, by
  rintro _ ⟨k, P, a, b, rfl⟩ z
  exact (eval_map_homogeneous_eq_zero_iff (symm6 h') a).1 (m.2 _ ⟨k, _, a.map _, fun μ => by
    rw [coeff_map]
    exact mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 (b μ)).algHom σ.symm.toRingHom.toRatAlgHom), rfl⟩
    ((eval_map_homogeneous_eq_zero_iff (symm6 h) a).2 z))⟩
theorem closed_inter_proportional {E : Subfield ℂ} (h : Siegel2.F.Closed2 X (formsOver θ E) V) (c₀ : κ) {w : ℕ} (j : Fin w → κ) {t : Fin w → ℂ}
    (ht : ∀ i, t i ∈ E) : Siegel2.F.Closed2 X (formsOver θ E) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  refine closed_iff2.2 ⟨fun _ a => (closed_iff2.1 h).1 a.1, fun x a b => ?_⟩
  by_cases v : x ∈ V
  · obtain ⟨i, e⟩ := not_forall.1 fun e => b ⟨v, e⟩
    refine ⟨_, ⟨1, MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _),
      fun m => ?_, rfl⟩, by simpa [sub_eq_zero] using e, fun y u => by simp [u.2 i]⟩
    rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
    refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
    all_goals first | exact E.one_mem | exact E.zero_mem
  · exact ((closed_iff2.1 h).2 x a v).imp fun f u => ⟨u.1, u.2.1, fun y z => u.2.2 y z.1⟩
end PureShimura2.ZilberPinkStatement2

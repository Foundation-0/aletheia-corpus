/- Reading edition
Proves that coordinatewise products of closed sets and irreducible subvarieties remain
closed and irreducible, and that product dimension is at least the sum of factor
dimensions.
-/

import P.MixedShimura.A.AlgebraicClosureAndBoundedPolynomials
import P.AdditionalResults.E.EffectiveIrreducibleComponentBounds

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.BoxCombinatorics
open Siegel2 MvPolynomial
open Function hiding eval
open GrowthBounds (IsTrivialOn)
open MixedShimura2 (toFiltration_smul2)
open MixedShimura2.ProjectiveTransfer (closed_subset_ambient)
open Siegel2.F (coordForm pointClosureOver)
variable {P κ : Type} {j k : ℕ} {Y : Set P} {𝒯 : Finset (Finset κ)} (θ : P → κ → ℂ)

abbrev scale2 (τ : Fin j → P) (c : Fin j → κ) : ℂ := ∏ i, θ (τ i) (c i)
abbrev piPower (j : ℕ) (Y : Set P) : Set (Fin j → P) := Set.univ.pi fun _ => Y
theorem update_mem_pi2 {W : Fin j → Set P} {τ : Fin j → P} (h : τ ∈ Set.univ.pi W) {i : Fin j} {x : P} (hx : x ∈ W i) :
    update τ i x ∈ Set.univ.pi W := fun l _ => by
  by_cases e : l = i
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact h l trivial
theorem exists_homogeneous_slice {Q : MvPolynomial (Fin j → κ) ℂ} (h : Q.IsHomogeneous k) (τ : Fin j → P) (i : Fin j) :
    ∃ Q' : MvPolynomial κ ℂ, Q'.IsHomogeneous k ∧ ∀ x, eval (θ x) Q' = eval (scale2 θ (update τ i x)) Q := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, θ (τ l) (c l)) * X (c i)) Q, by
    simpa only [one_mul] using h.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x => ?_⟩
  refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · Q) (funext fun c => ?_))
  change eval (θ x) _ = _
  rw [scale2, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self, map_mul, eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)])
theorem eval_tensorPow_rename_update {Q : MvPolynomial κ ℂ} (h : Q.IsHomogeneous k) (c : Fin j → κ) (i : Fin j) (τ : Fin j → P) :
    eval (scale2 θ τ) (rename (update c i) Q) = (∏ l ∈ Finset.univ.erase i, θ (τ l) (c l)) ^ k * eval (θ (τ i)) Q := by
  rw [eval_rename, ← toFiltration_smul2 h]
  refine congrArg (eval · Q) (funext fun t => ?_)
  change ∏ l, θ (τ l) (update c i t l) = _ * _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)])
theorem zariski_closure_is_submonoid {Q : MvPolynomial κ ℂ} (h : Q.IsHomogeneous k) (a : Prop) : F.Closed2 Y (coordForm θ) {x ∈ Y | a → eval (θ x) Q = 0} :=
  ⟨{f | a ∧ f = fun τ => eval (θ τ) Q}, fun _ e => ⟨k, Q, h, fun _ => trivial, e.2⟩, Set.ext fun x => and_congr_right fun _ =>
    ⟨fun u f e => by rw [e.2]; exact u e.1, fun u e => u _ ⟨e, rfl⟩⟩⟩
variable {θ}
theorem exists_separating_slice {Θ : MvPolynomial (Fin j → κ) ℂ} (hΘ : Θ.IsHomogeneous k) {V S : Set P} {p : Fin j → P} (m : p ∈ piPower j V)
    (nz : eval (scale2 θ p) Θ ≠ 0) (s : S ⊆ V) (z : ∀ τ ∈ piPower j S, eval (scale2 θ τ) Θ = 0) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ (∃ y ∈ V, eval (θ y) Q ≠ 0) ∧ ∀ y ∈ S, eval (θ y) Q = 0 := by
  by_contra hn
  have key : ∀ t : Finset (Fin j), ∃ a ∈ piPower j V, eval (scale2 θ a) Θ ≠ 0 ∧ ∀ i ∈ t, a i ∈ S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨p, m, nz, by simp⟩
    | insert i t _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, cartanForm_map_one, complement_mul_add⟩ := exists_homogeneous_slice θ hΘ a i
      by_contra hc
      refine hn ⟨Q, cartanForm_map_one, ⟨a i, a1 i trivial, by rwa [complement_mul_add, update_eq_self]⟩, fun x hx => by_contra fun x0 =>
        hc ⟨_, update_mem_pi2 a1 (i := i) (s hx), complement_mul_add x ▸ x0, fun l hl => ?_⟩⟩
      rw [update_apply]
      split_ifs with h
      exacts [hx, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  exact a2 (z a fun i _ => e i (Finset.mem_univ i))
theorem exists_minimal_extension (n1 : F.hNPos4) {𝓕 : Set (P → ℂ)} (no : F.NoetherianClosedSystem Y 𝓕) (SpecialSet2 : Set P → Prop) {V W₀ : Set P} (h : F.Subvariety2 Y 𝓕 W₀)
    (s : W₀ ⊆ V) : ∃ W, W₀ ⊆ W ∧ F.Optimal2 Y 𝓕 SpecialSet2 V W ∧ F.sectionMassDefect Y 𝓕 SpecialSet2 W ≤ F.sectionMassDefect Y 𝓕 SpecialSet2 W₀ := by
  have hDimsBddAbove : BddAbove (F.dim Y 𝓕 '' {W | F.Subvariety2 Y 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ F.sectionMassDefect Y 𝓕 SpecialSet2 W ≤ F.sectionMassDefect Y 𝓕 SpecialSet2 W₀}) :=
    ⟨F.dim Y 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 P Y 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨hWSubvariety, hBaseSubsetW, hWSubsetV, hValueLeInitial⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) hDimsBddAbove
  refine ⟨W, hBaseSubsetW, ⟨hWSubvariety, hWSubsetV, fun W' u v w => lt_of_le_of_lt hValueLeInitial (not_le.1 fun z => ?_)⟩, hValueLeInitial⟩
  exact absurd (((n1 P Y 𝓕 no).2.2.2.2 W hWSubvariety).2 W' u v) (not_lt.2 ((le_csSup hDimsBddAbove ⟨W', ⟨u, hBaseSubsetW.trans v.le, w, z⟩, rfl⟩).trans e.ge))
theorem sectionMassDefect_spec {𝓕 : Set (P → ℂ)} {SpecialSet2 : Set P → Prop} {S W : Set P} (h : SpecialSet2 S) (w : W ⊆ S) :
    F.sectionMassDefect Y 𝓕 SpecialSet2 W ≤ F.dim Y 𝓕 S - F.dim Y 𝓕 W ∧ ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ F.sectionMassDefect Y 𝓕 SpecialSet2 W = F.dim Y 𝓕 S - F.dim Y 𝓕 W := by
  obtain ⟨T, a, b, c⟩ := Nat.sInf_mem (s := {n | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ F.dim Y 𝓕 S = n}) ⟨_, S, h, w, rfl⟩
  exact ⟨sub_le_sub_right (Nat.cast_le.2 (Nat.sInf_le (s := {n | ∃ S, SpecialSet2 S ∧ W ⊆ S ∧ F.dim Y 𝓕 S = n}) ⟨S, h, w, rfl⟩)) _,
    T, a, b, by rw [c]; rfl⟩
theorem closed_slice {Z : Set (Fin j → P)} (h : F.Closed2 (piPower j Y) (coordForm (scale2 θ)) Z) {τ : Fin j → P} (m : τ ∈ piPower j Y) (i : Fin j) :
    F.Closed2 Y (coordForm θ) {x ∈ Y | update τ i x ∈ Z} := by
  obtain ⟨T, t1, rfl⟩ := h
  refine ⟨(fun f x => f (update τ i x)) '' T, ?_, Set.ext fun x => and_congr_right fun hx => ?_⟩
  · rintro _ ⟨f, a, rfl⟩
    obtain ⟨k, Q, cartanForm_map_one, -, rfl⟩ := t1 a
    obtain ⟨Q', a, b⟩ := exists_homogeneous_slice θ cartanForm_map_one τ i
    exact ⟨k, Q', a, fun _ => trivial, funext fun x => by beta_reduce; exact (b x).symm⟩
  · rw [Set.forall_mem_image]
    exact ⟨fun u f a => u.2 f a, fun u => ⟨update_mem_pi2 m hx, fun f a => u a⟩⟩
theorem mem_closed_of_proj_equiv {Z : Set (Fin j → P)} (h : F.Closed2 (piPower j Y) (coordForm (scale2 θ)) Z) {p p' : Fin j → P} (m : p ∈ piPower j Y) (m' : p' ∈ Z)
    (e : ∀ i, NonzeroScalarProportional (θ (p i)) (θ (p' i))) : p ∈ Z := by
  obtain ⟨T, t1, rfl⟩ := h
  choose s s0 s1 using e
  refine ⟨m, fun f a => ?_⟩
  obtain ⟨k, Q, cartanForm_map_one, -, rfl⟩ := t1 a
  have z := m'.2 _ a
  beta_reduce at z ⊢
  rw [show scale2 θ p' = (∏ i, s i) • scale2 θ p from funext fun c => by simp [scale2, s1, Finset.prod_mul_distrib], toFiltration_smul2 cartanForm_map_one] at z
  exact (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => s0 i))
variable (normExponent : F.ImportedModel Y θ 𝒯) {W : Fin j → Set P}
include normExponent
theorem pi_closed (h : ∀ i, F.Closed2 Y (coordForm θ) (W i)) : F.Closed2 (piPower j Y) (coordForm (scale2 θ)) (Set.univ.pi W) := by
  refine ⟨{f | f ∈ coordForm (scale2 θ) ∧ ∀ p ∈ Set.univ.pi W, f p = 0}, fun _ a => a.1, Set.ext fun p =>
    ⟨fun m => ⟨fun i _ => closed_subset_ambient (h i) (m i trivial), fun f a => a.2 p m⟩, fun m i _ => ?_⟩⟩
  obtain ⟨T, t1, t2⟩ := h i
  refine t2.ge ⟨m.1 i trivial, fun f a => ?_⟩
  obtain ⟨k, Q, cartanForm_map_one, -, rfl⟩ := t1 a
  choose c hc using fun l => ne_iff.1 (normExponent.ne _ (m.1 l trivial))
  have z := m.2 (fun τ => eval (scale2 θ τ) (rename (update c i) Q)) ⟨⟨k, _, cartanForm_map_one.rename_isHomogeneous, fun _ => trivial, rfl⟩, fun q hq => by
    have u := (t2.le (hq i trivial)).2 _ a
    beta_reduce at u ⊢
    rw [eval_tensorPow_rename_update θ cartanForm_map_one, u, mul_zero]⟩
  beta_reduce at z ⊢
  rw [eval_tensorPow_rename_update θ cartanForm_map_one] at z
  exact (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hc l))
theorem pi_subvariety (h : ∀ i, F.Subvariety2 Y (coordForm θ) (W i)) : F.Subvariety2 (piPower j Y) (coordForm (scale2 θ)) (Set.univ.pi W) := by
  have c := pi_closed normExponent fun i => (h i).1
  refine ⟨c, Set.univ_pi_nonempty_iff.2 fun i => (h i).2.1, fun A B hA hB s => by_contra fun hn => ?_⟩
  have key : ∀ t : Finset (Fin j), ∃ a ∈ Set.univ.pi W, ∃ b ∈ Set.univ.pi W, a ∉ A ∧ b ∉ B ∧ ∀ i ∈ t, a i = b i := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := Set.not_subset.1 (not_or.1 hn).1
      obtain ⟨b, b1, b2⟩ := Set.not_subset.1 (not_or.1 hn).2
      exact ⟨a, a1, b, b1, a2, b2, by simp⟩
    | insert i t _ ih =>
      obtain ⟨a, a1, b, b1, a2, b2, e⟩ := ih
      obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := Set.not_subset.1 fun u => ((h i).2.2 _ _ (closed_slice hA (closed_subset_ambient c a1) i) (closed_slice hB (closed_subset_ambient c b1) i) u).elim
        (fun v => a2 (by simpa using (v (a1 i trivial)).2)) fun v => b2 (by simpa using (v (b1 i trivial)).2)
      have hLeftCondition := closed_subset_ambient (h i).1 x1
      refine ⟨_, update_mem_pi2 a1 x1, _, update_mem_pi2 b1 x1, fun v => scaled_C_zero_add_beta_le_C_zero_aux (Or.inl ⟨hLeftCondition, v⟩), fun v => scaled_C_zero_add_beta_le_C_zero_aux (Or.inr ⟨hLeftCondition, v⟩), fun l hl => ?_⟩
      simp only [update_apply]
      split_ifs with u
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left u)]
  obtain ⟨a, a1, b, -, a2, b2, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact (s a1).elim a2 b2
theorem exists_importedModel_piPower (j : ℕ) : ∃ blockFamily2, F.ImportedModel (piPower j Y) (scale2 θ) blockFamily2 := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin j => 𝒯).image Fintype.piFinset, fun z h h0 => ?_, fun z h => ?_, ?_⟩
  · choose c hc using fun i => ne_iff.1 (normExponent.ne _ (h i trivial))
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hc i) (congrFun h0 c)
  · choose T hT hT' using fun i => normExponent.ratIndicator _ (h i trivial)
    exact ⟨Fintype.piFinset T, Finset.mem_image.2 ⟨T, Fintype.mem_piFinset.2 hT, rfl⟩, Finset.prod_ne_zero_iff.2 fun c hc =>
      Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.1 (hT' i) _ (Fintype.mem_piFinset.1 hc i)⟩
  rintro x x0 ⟨T', m, hx⟩ rel
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 m
  replace hT := Fintype.mem_piFinset.1 hT
  obtain ⟨c0, hc0, ratIndicator⟩ : ∃ c0 : Fin j → κ, x c0 ≠ 0 ∧ ∀ i, ∃ S ∈ 𝒯, ∏ t ∈ S, x (update c0 i t) ≠ 0 := by
    by_cases hE : ∃ l, T l = ∅
    · obtain ⟨l, hl⟩ := hE
      obtain ⟨c0, hc0⟩ := ne_iff.1 x0
      exact ⟨c0, hc0, fun _ => ⟨∅, hl ▸ hT l, by simp⟩⟩
    choose c hc using fun l => Finset.nonempty_iff_ne_empty.2 fun e => hE ⟨l, e⟩
    have u := Finset.prod_ne_zero_iff.1 hx
    refine ⟨c, u _ (Fintype.mem_piFinset.2 hc), fun i => ⟨T i, hT i, Finset.prod_ne_zero_iff.2 fun t ht =>
      u _ (Fintype.mem_piFinset.2 fun l => ?_)⟩⟩
    by_cases h : l = i
    · subst h; rwa [update_self]
    · rw [update_of_ne h]; exact hc l
  have hSwapProduct : ∀ c d : Fin j → κ, ∀ i, x c * x d = x (update c i (d i)) * x (update d i (c i)) := fun c d i => by
    have h := rel (1 + 1) (X c * X d - X (update c i (d i)) * X (update d i (c i)))
      (((isHomogeneous_X ℂ c).mul (isHomogeneous_X ℂ d)).sub ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))) fun τ _ => by
        simp only [map_sub, map_mul, eval_X, scale2, ← Finset.prod_mul_distrib]
        refine sub_eq_zero.2 (Finset.prod_congr rfl fun l _ => ?_)
        by_cases h : l = i
        · subst h; simp [mul_comm]
        · simp [update_of_ne h]
    simpa only [map_sub, map_mul, eval_X, sub_eq_zero] using h
  have dec : ∀ c : Fin j → κ, ∀ s : Finset (Fin j), x c * x c0 ^ s.card =
      x (fun l => if l ∈ s then c0 l else c l) * ∏ i ∈ s, x (update c0 i (c i)) := fun c s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, pow_succ, ← mul_assoc, ih, Finset.prod_insert hi]
      have h := hSwapProduct (fun l => if l ∈ s then c0 l else c l) c0 i
      rw [show update (fun l => if l ∈ s then c0 l else c l) i (c0 i) = fun l => if l ∈ insert i s then c0 l else c l from
        funext fun l => by
          by_cases hl : l = i
          · subst hl; simp
          · simp [update_of_ne hl, Finset.mem_insert, hl]] at h
      simp only [hi, ↓reduceIte] at h
      linear_combination (∏ i ∈ s, x (update c0 i (c i))) * h
  choose τ hτ s s0 hs using fun i => normExponent.image (fun t => x (update c0 i t)) (fun h => hc0 (by simpa using congrFun h (c0 i))) (ratIndicator i)
    fun k Q hQ hV => (eval_rename _ _ _).symm.trans (rel k (rename (update c0 i) Q) hQ.rename_isHomogeneous fun τ m =>
      (eval_tensorPow_rename_update θ hQ c0 i τ).trans (mul_eq_zero_of_right _ (hV _ (m i trivial))))
  refine ⟨τ, fun i _ => hτ i, x c0 * (x c0 ^ j)⁻¹ * ∏ i, s i, mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ hc0)))
    (Finset.prod_ne_zero_iff.2 fun i _ => s0 i), funext fun c => ?_⟩
  have hd := dec c Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin] at hd
  have hu : ∏ i, x (update c0 i (c i)) = (∏ i, s i) * ∏ i, θ (τ i) (c i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => congrFun (hs i) (c i)
  change x c = _ * ∏ i, θ (τ i) (c i)
  rw [← mul_inv_cancel_right₀ (pow_ne_zero j hc0) (x c), hd, hu]
  ring
variable [Fintype κ] (fx : IsTrivialOn)
include fx
theorem dim_pi_ge_sum (n : ℕ) : ∀ W : Fin j → Set P, (∀ i, F.Subvariety2 Y (coordForm θ) (W i)) → n ≤ ∑ i, F.dim Y (coordForm θ) (W i) →
    n ≤ F.dim (piPower j Y) (coordForm (scale2 θ)) (Set.univ.pi W) := by
  obtain ⟨blockFamily2, hIndexAux⟩ := exists_importedModel_piPower normExponent j
  have n1 := (fx.hNSucc _ _ _ (fx.hFieldInput _ _ _ _ _ normExponent).1).2.2.2.2
  induction n with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | succ n ih =>
    intro W hW l
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ i, F.dim Y (coordForm θ) (W i) ≠ 0 by omega)
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hi
    obtain ⟨W', a, b, c⟩ : ∃ W', F.Subvariety2 Y (coordForm θ) W' ∧ W' ⊂ W i ∧ d ≤ F.dim Y (coordForm θ) W' := by
      have h := (n1 _ (hW i)).1.1
      rw [hd] at h
      obtain ⟨c, c1, c2⟩ := h
      exact ⟨c (Fin.last d).castSucc, (c2 _).1, lt_of_lt_of_le (c1 (Fin.castSucc_lt_last _)) (c2 _).2,
        (n1 _ (c2 _).1).1.2 ⟨c ∘ Fin.castSucc, c1.comp Fin.strictMono_castSucc, fun i =>
          ⟨(c2 _).1, c1.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last i))⟩⟩⟩
    have s : ∀ l, F.Subvariety2 Y (coordForm θ) (update W i W' l) ∧ update W i W' l ⊆ W l := fun l => by
      by_cases h : l = i
      · subst h; rw [update_self]; exact ⟨a, b.le⟩
      · rw [update_of_ne h]; exact ⟨hW l, subset_rfl⟩
    obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := Set.exists_of_ssubset b
    obtain ⟨τ, m⟩ := (pi_subvariety normExponent hW).2.1
    refine lt_of_le_of_lt (ih _ (fun l => (s l).1) ?_) (((fx.hNSucc _ _ _ (fx.hFieldInput _ _ _ _ _ hIndexAux).1).2.2.2.2 _
      (pi_subvariety normExponent fun l => (s l).1)).2 _ (pi_subvariety normExponent hW) ⟨Set.pi_mono fun l _ => (s l).2, fun u => scaled_C_zero_add_beta_le_C_zero_aux (by simpa using u (update_mem_pi2 m x1) i trivial)⟩)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at l
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self, Finset.sum_congr rfl
      (g := fun l => F.dim Y (coordForm θ) (W l)) fun l hl => by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
    omega
theorem gen {V : Set P} (hV : F.Subvariety2 Y (coordForm θ) V) {𝒮 : Set (Set P)} (c : 𝒮.Countable) (h : ∀ S ∈ 𝒮, F.Closed2 Y (coordForm θ) S) :
    ∃ p ∈ V, ∀ S ∈ 𝒮, p ∈ S → V ⊆ S := by
  have : ∀ S ∈ 𝒮, ∃ t : Set ℂ, t.Countable ∧ ∀ K, t ⊆ K → ∀ p ∈ S, V ⊆ pointClosureOver Y θ K p → V ⊆ S := fun S m => by
    by_cases e : V ⊆ S
    · exact ⟨∅, Set.countable_empty, fun _ _ _ _ _ => e⟩
    obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := Set.not_subset.1 e
    obtain ⟨T, t1, rfl⟩ := h S m
    obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f x ≠ 0 := by_contra fun hn => scaled_C_zero_add_beta_le_C_zero_aux ⟨closed_subset_ambient hV.1 x1, fun f a => by_contra fun b => hn ⟨f, a, b⟩⟩
    obtain ⟨k, Q, cartanForm_map_one, -, complement_mul_add⟩ := t1 f1
    exact ⟨Set.range fun m => Q.coeff m, Set.countable_range _, fun K u p v w =>
      absurd ((w x1).2 f ⟨k, Q, cartanForm_map_one, fun m => u ⟨m, rfl⟩, complement_mul_add⟩ (v.2 f f1)) f2⟩
  choose! t t1 t2 using this
  obtain ⟨p, a, b⟩ := (fx.binaryTag _ _ _ _ _ normExponent).1 V (⋃ S ∈ 𝒮, t S) hV (c.biUnion t1)
  exact ⟨p, a, fun S m u => t2 S m _ (Set.subset_biUnion_of_mem (u := t) m) p u b⟩
theorem ring_krull_dim_le_of_trdeg_le {V : Set P} (hV : F.Subvariety2 Y (coordForm θ) V) {w : ℕ} (h : ∀ c : Fin (w + 2) → κ, ∃ Q : MvPolynomial (Fin (w + 2)) ℂ,
    Q ≠ 0 ∧ (∃ k, Q.IsHomogeneous k) ∧ ∀ p ∈ V, eval (θ p ∘ c) Q = 0) : F.dim Y (coordForm θ) V ≤ w := by
  obtain ⟨p, m⟩ := hV.2.1
  obtain ⟨c₀, hc⟩ := ne_iff.1 (normExponent.ne p (closed_subset_ambient hV.1 m))
  rw [(fx.hFieldInput _ _ _ _ _ normExponent).2 V c₀ hV ⟨p, m, hc⟩]
  by_contra hn
  obtain ⟨I, hI⟩ := ((fx.hAdjointPairs κ _ (((fx.hAnticommutators _ _ _ _ _ normExponent).2 c₀).1 V hV ⟨p, m, hc⟩).1).1 (w + 1)).1 (not_le.1 hn)
  obtain ⟨Q, q0, ⟨k, cartanForm_map_one⟩, complement_mul_add⟩ := h (Fin.cons c₀ I)
  obtain ⟨R, -, r⟩ := MixedShimura2.periodMatrix3.boundedDegree_of_partial_subst (P := Q) le_rfl (Fin.cons (α := fun _ => ℂ ⊕ Fin (w + 1)) (.inl 1) .inr)
  have sc : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → eval (fun i => x i.succ / x 0) R = (x 0)⁻¹ ^ k * eval x Q := fun x z => by
    rw [← toFiltration_smul2 cartanForm_map_one, ← r]
    refine congrArg (eval · Q) (funext fun i => ?_)
    refine Fin.cases (by simp [z]) (fun i => by simp [div_eq_inv_mul]) i
  have hRZero : R = 0 := hI R (by
    rintro _ ⟨T, t, rfl⟩
    exact (eval_rename I _ R).trans ((sc (θ T ∘ Fin.cons c₀ I) t.2).trans (by rw [complement_mul_add T t.1, mul_zero])))
  obtain ⟨x, hx⟩ : ∃ x, eval x (X 0 * Q) ≠ 0 := by_contra fun hn => mul_ne_zero (X_ne_zero 0) q0
    (MvPolynomial.funext fun x => not_not.1 fun z => hn ⟨x, z⟩)
  rw [map_mul, eval_X, mul_ne_zero_iff] at hx
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hx.1)) hx.2 ((sc x hx.1).symm.trans (by rw [hRZero, map_zero]))
end ShimuraComponentBounds.BoxCombinatorics

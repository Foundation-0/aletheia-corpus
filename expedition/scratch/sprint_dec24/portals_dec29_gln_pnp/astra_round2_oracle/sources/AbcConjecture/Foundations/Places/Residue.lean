module

public import AbcConjecture.Foundations.Places.ClosedAction
import AbcConjecture.Foundations.Places.Residue.Lift

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard ResidueLift
set_option warn.classDefReducibility false
universe u

namespace Closed

structure Residue (T : Closed) (K : Type) [Field K] where
  M : FiniteLengthSystem.{0} K
  mass : M.mass = 1
  ρ : ∀ {ι : Type} [Fintype ι], T.Sub ι →o M.Sub ι
  surj : ∀ {ι} [Fintype ι] (B : M.Sub ι), ∃ S ∈ T.C ι, S ≤ T.o.pow ι ∧ ρ S = B
  length_residue : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → FiniteLengthSystem.lg (M := M) (ρ S) = T.rk S
  rho_window : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ρ (T.win 1 S) = ρ S
  ρ_sup : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ S' ∈ T.C ι, S' ≤ T.o.pow ι →
    ρ (S ⊔ S') = ρ S ⊔ ρ S'
  ρ_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ρ (S.map t) = (ρ S).map (intCastMatrix₂ K t)
  ρ_inf_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
      ρ (T.win 1 S ⊓ (T.win 1 B).comap t) = ρ S ⊓ (ρ B).comap (intCastMatrix₂ K t)
  ρ_oplus : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
    ρ (S.oplus B) = ((ρ S).oplus (ρ B) : M.Sub (ι ⊕ κ))

section OfLift
variable {T : Closed} {K : Type} [Field K] {ι : Type} [Fintype ι]

private def cls (l : Lift T K) : T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.win 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)

private theorem above_cls (l : Lift T K) {S : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    l.above (cls l S) = T.win 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.win 1 S)).2 ⟨window_one_mem hS, le_sup_right, window_one_le₂ ho⟩
  have e : cls l S = X := le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 (hX ▸ hY)) (le_sSup hX.le)
  rw [e, hX]

private def residueOfLift (l : Lift T K) : T.Residue K where
  M := l.M
  mass := l.mass
  ρ := cls l
  surj B := ⟨l.above B, l.mem B, l.le_o B,
    l.above.injective ((above_cls l (l.mem B) (l.le_o B)).trans (window_one_eq_of_low_le (l.low_le B)))⟩
  length_residue S hS ho := by rw [l.lg, above_cls l hS ho, rk, win, T.rel_sup_left, rk]
  rho_window S hS ho := l.above.injective <| by
    rw [above_cls l (window_one_mem hS) (window_one_le₂ ho), above_cls l hS ho]
    exact window_one_eq_of_low_le le_sup_right
  ρ_sup {ι} _ S hS ho S' hS' ho' := l.above.injective <| by
    rw [above_cls l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.above_sup, above_cls l hS ho, above_cls l hS' ho']
    exact sup_sup_distrib_right _ _ _
  ρ_map t S hS ho := l.above.injective <| by
    rw [above_cls l (T.map_mem'' t S hS) (map_le_o t ho), l.map, above_cls l hS ho, win, win, PP.Sub.map_sup,
      sup_assoc, sup_eq_right.2 (low_map_le t)]
  ρ_inf_comap t S hS ho B hB ho' := l.above.injective <| by
    rw [above_cls l (T.inf_comap t _ (window_one_mem hS) _ (window_one_mem hB)) (inf_le_of_left_le (window_one_le₂ ho)), l.above_inf,
      l.comap, above_cls l hS ho, above_cls l hB ho', ← inf_assoc, inf_eq_left.2 (inf_le_of_left_le (window_one_le₂ ho))]
    exact window_one_eq_of_low_le (le_inf le_sup_right (PP.Sub.map_le_iff.1 ((low_map_le t).trans le_sup_right)))
  ρ_oplus S hS ho B hB ho' := l.above.injective <| by
    rw [above_cls l (T.oplus_mem'' S hS B hB) (oplus_le_o ho ho'), l.above_oplus, above_cls l hS ho,
      above_cls l hB ho', win, win, win, PP.Sub.oplus_sup, ← low_sum]
end OfLift

theorem exists_residue_rat (T : Closed) (h : T.AtZero) : Nonempty (T.Residue ℚ) :=
  (exists_lift_rat h).map residueOfLift
theorem exists_residue_zmod (T : Closed) (P : ℕ) [Fact P.Prime] (h : T.AtPrime P) :
    Nonempty (T.Residue (ZMod P)) := (exists_lift_zmod P h).map residueOfLift

namespace Residue
variable {T : Closed} {K : Type} [Field K] (r : T.Residue K) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem ρ_o : r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, ho, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_unique (e ▸ r.ρ.monotone ho)
theorem rel_ρ {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.win 1 S') := by
  have add : T.rel (S ⊔ S') (low T ι) = T.rel S (T.win 1 S') + T.rel S' (low T ι) := by
    rw [← T.rel_sup_left, sup_assoc, T.rel_add (le_sup_right : low T ι ≤ S' ⊔ low T ι) le_sup_right,
      T.rel_sup_left, T.rel_sup_left, win]
  have fin : T.rel S (T.win 1 S') ≠ ∞ := ne_top_of_le_ne_top (rel_low_ne_top ho) (T.rel_anti_right S le_sup_right)
  rw [← ENNReal.toReal_eq_toReal_iff' (FiniteLengthSystem.rel_ne_top _ _) fin, ← r.M.rel_sup_left,
    FiniteLengthSystem.toReal_rel_of_le le_sup_right, ← r.ρ_sup S hS ho S' hS' ho', r.length_residue _ ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    r.length_residue _ hS' ho', rk, rk, add, ENNReal.toReal_add fin (rel_low_ne_top ho'), add_sub_cancel_right]
private theorem ρ_bot : r.ρ (⊥ : T.Sub ι) = ⊥ := by
  simpa using r.ρ_map (0 : Matrix ι ι ℤ) ⊥ (T.bot_mem' ι) bot_le
theorem ρ_span (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (PP.Sub.span v V) = PP.Sub.span (intCastMatrix₂ K v) fun i => r.ρ (V i) := by
  classical
  suffices part : ∀ s : Finset κ, ∀ S, S = (s.sup fun i => PP.Sub.col (fun j => v j i) (V i)) → S ∈ T.C ι ∧
      S ≤ T.o.pow ι ∧ r.ρ S = s.sup fun i => PP.Sub.col (fun j => intCastMatrix₂ K v j i) (r.ρ (V i)) from
    (part Finset.univ _ rfl).2.2
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun S e => e ▸ ⟨T.bot_mem' ι, bot_le, r.ρ_bot⟩
  | insert i s _ ih =>
    rintro _ rfl
    obtain ⟨hS, ho, e⟩ := ih _ rfl
    have hc := T.map_mem'' (Matrix.of fun j _ => v j i) _ (h i).1
    have ho' := map_le_o (Matrix.of fun j _ => v j i) (h i).2
    rw [Finset.sup_insert, Finset.sup_insert, ← e]
    exact ⟨(T.C ι).sup_mem hc hS, sup_le ho' ho,
      (r.ρ_sup _ hc ho' _ hS ho).trans (congrArg (· ⊔ _) (r.ρ_map _ _ (h i).1 (h i).2))⟩

private theorem ρ_le_iff {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.ρ S ≤ r.ρ S' ↔ S ≤ T.win 1 S' :=
  ⟨fun h => T.strict ((r.rel_ρ hS ho hS' ho').symm.trans (r.M.rel_of_le h)),
    fun h => (r.ρ.monotone h).trans (r.rho_window S' hS' ho').le⟩

section Act
variable {Γ : Type} [Group Γ] (a : T.Act Γ) (g : Γ) {S S' : T.Sub ι}

private theorem app_le_o (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g S ≤ T.o.pow ι :=
  ((a.le_iff g hS o_mem_C).2 ho).trans (a.o g ι).le
private theorem app_low : a.app g (low T ι) = low T ι := by rw [a.pw g 1 _ o_mem_C, a.o]
private theorem app_window_one (hS : S ∈ T.C ι) : a.app g (T.win 1 S) = T.win 1 (a.app g S) := by
  rw [win, a.sup g S hS _ low_mem, app_low, win]
private theorem rk_app (hS : S ∈ T.C ι) : T.rk (a.app g S) = T.rk S := by
  rw [rk, rk, ← a.rel g S hS _ low_mem, app_low]

private theorem ρ_app_le (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι) (ho' : S' ≤ T.o.pow ι)
    (h : r.ρ S ≤ r.ρ S') : r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  rw [r.ρ_le_iff (a.mem g S hS) (app_le_o a g hS ho) (a.mem g S' hS') (app_le_o a g hS' ho'), ← app_window_one a g hS',
    a.le_iff g hS (window_one_mem hS')]
  exact (r.ρ_le_iff hS ho hS' ho').1 h

private def down (B : r.M.Sub ι) : r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)

private theorem down_ρ (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : r.down a g (r.ρ S) = r.ρ (a.app g S) :=
  let ⟨hS', ho', e⟩ := (r.surj (r.ρ S)).choose_spec
  le_antisymm (r.ρ_app_le a g hS' ho' hS ho e.le) (r.ρ_app_le a g hS ho hS' ho' e.ge)

private theorem down_top : r.down a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.ρ_o, r.down_ρ a g o_mem_C le_rfl, a.o]
private theorem down_bot : r.down a g (⊥ : r.M.Sub ι) = ⊥ := by
  rw [← r.ρ_bot, r.down_ρ a g (T.bot_mem' ι) bot_le, a.bot]
private theorem down_sup (X Y : r.M.Sub ι) : r.down a g (X ⊔ Y) = r.down a g X ⊔ r.down a g Y := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [← r.ρ_sup S hS ho S' hS' ho', r.down_ρ a g ((T.C ι).sup_mem hS hS') (sup_le ho ho'), r.down_ρ a g hS ho,
    r.down_ρ a g hS' ho', a.sup g S hS S' hS',
    r.ρ_sup _ (a.mem g S hS) (app_le_o a g hS ho) _ (a.mem g S' hS') (app_le_o a g hS' ho')]
private theorem down_map (t : Matrix κ ι ℤ) (X : r.M.Sub ι) :
    r.down a g (X.map (intCastMatrix₂ K t)) = (r.down a g X).map (intCastMatrix₂ K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.ρ_map t S hS ho, r.down_ρ a g (T.map_mem'' t S hS) (map_le_o t ho), r.down_ρ a g hS ho, a.map g t S hS,
    r.ρ_map t _ (a.mem g S hS) (app_le_o a g hS ho)]
private theorem down_inf_comap (t : Matrix κ ι ℤ) (X : r.M.Sub ι) (Y : r.M.Sub κ) :
    r.down a g (X ⊓ Y.comap (intCastMatrix₂ K t)) = r.down a g X ⊓ (r.down a g Y).comap (intCastMatrix₂ K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.ρ_inf_comap t S hS ho B hB ho',
    r.down_ρ a g (T.inf_comap t _ (window_one_mem hS) _ (window_one_mem hB)) (inf_le_of_left_le (window_one_le₂ ho)), r.down_ρ a g hS ho,
    r.down_ρ a g hB ho', a.inf_comap g t _ (window_one_mem hS) _ (window_one_mem hB), app_window_one a g hS, app_window_one a g hB,
    r.ρ_inf_comap t _ (a.mem g S hS) (app_le_o a g hS ho) _ (a.mem g B hB) (app_le_o a g hB ho')]
private theorem down_inf (X Y : r.M.Sub ι) : r.down a g (X ⊓ Y) = r.down a g X ⊓ r.down a g Y := by
  classical
  simpa using r.down_inf_comap a g (1 : Matrix ι ι ℤ) X Y
private theorem down_comap (t : Matrix κ ι ℤ) (Y : r.M.Sub κ) :
    r.down a g (Y.comap (intCastMatrix₂ K t)) = (r.down a g Y).comap (intCastMatrix₂ K t) := by
  simpa only [top_inf_eq, down_top] using r.down_inf_comap a g t ⊤ Y
end Act

theorem exists_act (hK : Function.Surjective (Int.cast : ℤ → K)) {Γ : Type} [Group Γ] (a : T.Act Γ) :
    ∃ b : PP.Act Γ r.M.toPP,
      (∀ g ι [Fintype ι] (B : r.M.Sub ι), FiniteLengthSystem.lg (M := r.M) ((b.hom g).app ι B) = FiniteLengthSystem.lg B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift : ∀ {α β : Type} (t : Matrix α β K), ∃ t', intCastMatrix₂ K t' = t := fun t =>
    ⟨t.map (Function.surjInv hK), Matrix.ext fun _ _ => Function.surjInv_eq hK _⟩
  refine ⟨⟨fun g => ⟨fun ι _ => ⟨⟨⟨r.down a g, r.down_sup a g⟩, r.down_inf a g⟩, r.down_top a g, r.down_bot a g⟩,
    fun t X => ?_, fun t X => ?_⟩, fun ι _ X => ?_, fun g h ι _ X => ?_⟩, fun g ι _ X => ?_,
    fun g ι _ S hS ho => r.down_ρ a g hS ho⟩
  · obtain ⟨t, rfl⟩ := lift t
    exact r.down_map a g t X
  · obtain ⟨t, rfl⟩ := lift t
    exact r.down_comap a g t X
  all_goals obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  · exact (r.down_ρ a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · change r.down a (g * h) _ = r.down a g (r.down a h _)
    rw [r.down_ρ a _ hS ho, r.down_ρ a h hS ho, r.down_ρ a g (a.mem h S hS) (app_le_o a h hS ho), a.mul g h S hS]
  · change FiniteLengthSystem.lg (r.down a g _) = _
    rw [r.down_ρ a g hS ho, r.length_residue _ (a.mem g S hS) (app_le_o a g hS ho), r.length_residue S hS ho, rk_app a g hS]
end Residue
end Closed

end AbcFoundations

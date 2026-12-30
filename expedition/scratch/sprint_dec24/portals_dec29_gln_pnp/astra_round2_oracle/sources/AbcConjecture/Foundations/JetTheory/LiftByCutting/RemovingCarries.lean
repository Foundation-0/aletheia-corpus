module

public import AbcConjecture.Foundations.JetTheory.LiftByCutting.DigitBandSums
public import AbcConjecture.Foundations.JetTheory.Cones

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.CutLift
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}

theorem two_le_q (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem unif_lin {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : NameSampleSpace → R} (h : Unif (pair E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) : Unif (pair (lin (g 0) ![E₁, E₂]) (lin (g 1) ![E₁, E₂])) := by
  have bij : Function.Bijective g.mulVec :=
    Finite.injective_iff_bijective.1 (Matrix.mulVec_injective_of_isUnit hg)
  exact (unif_bij (unif_vec h) bij).comp (balanced_equiv (finTwoArrowEquiv R))

section Chart
variable [W.IsDense] (D : Digits W) {E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))}
theorem chart_two (hp : 3 ≤ p) (h : Unif (pair E₁ E₂)) {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) (hγ' : ∀ i, IsBoundedBorelProfile p (γ' i)) :
    Near (ResidueFiltrationSum W (j + 1) E₁ ⊞₂ ResidueFiltrationSum W (j + 1) E₂)
      (digitSum D (j + 1) γ (lin (g 0) ![E₁, E₂]) ⊞₂ digitSum D (j + 1) γ' (lin (g 1) ![E₁, E₂]))
      (digitSum D (j + 1) γ (pl (dig p 0 (g 0 0)) (dig p 0 (g 0 1)) E₁ E₂) ⊞₂
        digitSum D (j + 1) γ' (pl (dig p 0 (g 1 0)) (dig p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u, u', -⟩ := unif_pair_iff.1 (unif_lin h hg)
  have prof : ∀ α i, IsBoundedBorelProfile p (![γ, γ'] α i) := Fin.forall_fin_two.2 ⟨hγ, hγ'⟩
  have := chart (D := D) (unif_vec h) g hg ![γ, γ'] prof
    (fun α => digitSum D (j + 1) (![γ, γ'] α) (lin (g α) ![E₁, E₂]))
    (fun α => (isNormalPoint_digitSum (prof α)).eqv.fix ((Fin.forall_fin_two (p := fun α => Unif (lin (g α) ![E₁, E₂]))).2
      ⟨u, u'⟩ α)) (fun _ => near_refl _ _) hp
  rw [XiV, finsetBox_fin_two, finsetBox_fin_two, finsetBox_fin_two] at this
  have e : ∀ α (γ : ℕ → ℝ → ℝ≥0), (finsetBoxSum (Finset.range (j + 1)) fun i => D.band (γ i) (digitOfLinearForm i (g α) ![E₁, E₂])) =
      digitSum D (j + 1) γ (pl (dig p 0 (g α 0)) (dig p 0 (g α 1)) E₁ E₂) := fun α γ => finsetBox_congr₂ fun i hi => by
    rw [digit_comp_pl _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [digitOfLinearForm, lin]
  rwa [e, e] at this

theorem chart_F (hp : 3 ≤ p) (h : Unif (pair E₁ E₂)) : Near (ResidueFiltrationSum W (j + 1) E₁ ⊞₂ ResidueFiltrationSum W (j + 1) E₂)
    (FZ W fun ω => E₁ ω + E₂ ω) (FZ W (pl 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := exists_digits (W := W)
  have hg : IsUnit (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp
  have one : dig p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    have : Fact (1 < p ^ (j + 1)) := ⟨two_le_q p j⟩
    simp [dig, ZMod.val_one]
  have zero : dig p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [dig]
  obtain ⟨u, u', -⟩ := unif_pair_iff.1 (unif_lin h hg)
  have := chart_two D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => IsBoundedBorelProfile.const 1) fun _ => IsBoundedBorelProfile.const 0
  have e : pl 0 1 E₁ E₂ = E₂ := funext fun ω => by simp [pl]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one, zero, e] at this
  rw [digitSum_zero₂ D u', digitSum_zero₂ D (unif_pair_iff.1 h).2.1, box_zero, box_zero, digitSum_one u,
    digitSum_one (unif_pair_iff.1 (uniform_carryFreeForm one_ne_zero 1 h)).1] at this
  convert this using 2
  funext ω
  simp [lin]
end Chart

abbrev nE (p j l : ℕ) : Name := nm (p ^ (j + 1)) (ιE l)
abbrev vE (p j l : ℕ) : NameSampleSpace → ZMod (p ^ (j + 1)) := fE (eA l : AA p j)
def namePair (p j a b : ℕ) : Finset Name := {nE p j a} ∪ {nE p j b}

omit [Fact p.Prime] in
theorem nE_inj {a b : ℕ} : nE p j a = nE p j b ↔ a = b :=
  ⟨fun h => ιE.injective (congrArg Prod.snd h), fun h => h ▸ rfl⟩
omit [Fact p.Prime] in
theorem vE_eq_coord (l : ℕ) : vE p j l = coord _ (ιE l) := form_single _ l
theorem reduceVecModP_eA (l : ℕ) : reduceVecModP (eA l : AA p j) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (j + 1)) := ⟨two_le_q p j⟩
  simp [reduceVecModP, dig, ZMod.val_one]
theorem reduceVecModP_eA_ne (l : ℕ) : reduceVecModP (eA l : AA p j) ≠ 0 := by simp [reduceVecModP_eA]
theorem gen_carryVariable (l : ℕ) : Gen {nE p j l} (vE p j l) :=
  ⟨uniform_of_reduceVecModP_ne_zero (reduceVecModP_eA_ne l), vE_eq_coord (p := p) (j := j) l ▸ is_coord (two_le_q p j) _⟩
theorem gen_two {a b : ℕ} (h : a ≠ b) : Gen (namePair p j a b) (pair (vE p j a) (vE p j b)) :=
  (gen_carryVariable a).pair (gen_carryVariable b) (by simpa [nE_inj] using h)
omit [Fact p.Prime] in
theorem disjoint_namePair {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) : Disjoint (namePair p j a b) (namePair p j c d) := by
  simp only [namePair, Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_singleton, ne_eq, nE_inj]
  tauto

structure Ray (W : ResData p) (j d : ℕ) (Ξ Ξ' : W.M.F) : Prop where
  opp : Fil.Opp Ξ Ξ'
  inv : ∀ x : W.M.F, IsRenamingInvariant x → Fil.Keeps Ξ Ξ' x ∧ ip Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, LivesOn (namePair p j a b) x → LivesOn (namePair p j a b) y →
    dRay Ξ x y = dRay (ResidueFiltrationSum W (j + 1) (vE p j a) ⊞₂ ResidueFiltrationSum W (j + 1) (vE p j b)) x y
  dig : ∀ (D : Digits W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, IsBoundedBorelProfile p (γ i)) → ∀ L, Unif L →
    (∀ i < j + 1, FunOf (dig p i ∘ L) fun ω (α : Fin d) => dig p i (vE p j α ω)) →
    Fil.Keeps Ξ Ξ' (digitSum D (j + 1) γ L)
  neg : ∀ I ⊆ nms (p ^ (j + 1)) ιE d, Fil.Keeps Ξ Ξ' (negCoordinateFiltration W I)

variable [W.IsDense]
theorem xi_basic {n : ℕ} {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) : InInvariantPolarCone (ResidueFiltrationSum W n E) ∧ Fix E (ResidueFiltrationSum W n E) := by
  obtain ⟨D⟩ := exists_digits (W := W)
  obtain ⟨E', -, i⟩ := exists_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_blk i.symm
  exact (xi_opp (D := D) hE hB).2.1

theorem exists_ray (W : ResData p) [W.IsDense] (j d : ℕ) : ∃ Ξ Ξ', Ray W j d Ξ Ξ' := by
  have hE : Unif fun ω (α : Fin d) => vE p j α ω := unif_fr (1 : FinitaryGLZModPow p j) Fin.valEmbedding
  have hB : (Blk.names (nms (p ^ (j + 1)) ιE d)).GeneratesBlock fun ω (α : Fin d) => vE p j α ω := by
    simpa only [vE_eq_coord] using block_names_is_coord ιE (two_le_q p j) d
  obtain ⟨Ξ', opp, hΞ, hΞ', -, dig⟩ := exists_residueRay_opposite (W := W) hE hB
  have xi : ∀ l, InInvariantPolarCone (ResidueFiltrationSum W (j + 1) (vE p j l)) ∧ Fix (vE p j l) (ResidueFiltrationSum W (j + 1) (vE p j l)) := fun l =>
    xi_basic (gen_carryVariable l).unif
  have dig' : ∀ (D : Digits W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, IsBoundedBorelProfile p (γ i)) → ∀ L, Unif L →
      (∀ i < j + 1, FunOf (JetTheory.dig p i ∘ L) fun ω (α : Fin d) => JetTheory.dig p i (vE p j α ω)) →
      Fil.Keeps (XiV W (j + 1) fun α : Fin d => vE p j α) Ξ' (digitSum D (j + 1) γ L) := fun D γ hγ L hL h =>
    (isCone_keeps opp).finsetBoxSum₂ fun i hi => dig i (Finset.mem_range.1 hi) _
      (((D.eqv _ (hγ i)).fix (hL.comp (balanced_digit (Finset.mem_range.1 hi)))).mono (h i (Finset.mem_range.1 hi)))
  refine ⟨_, Ξ', opp, fun x hx => ?_, fun a ha b hb hab x y hx hy => ?_, dig', fun I hI => ?_⟩
  · have := N'_inv opp ⟨hΞ.1, hΞ.2.onFin⟩ ⟨hΞ'.1, hΞ'.2.onFin⟩ hx
    exact ⟨this.1, this.2.1⟩
  · obtain ⟨𝒦, flat, mem, inN⟩ := N_flat (unif_pi_iff.1 hE).2 fun α : Fin d => xi α
    let s : Finset (Fin d) := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩
    have cone : IsCone 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have hne : (⟨b, hb⟩ : Fin d) ≠ ⟨a, ha⟩ := by simpa using hab.symm
    have e : Finset.univ = insert ⟨a, ha⟩ (insert ⟨b, hb⟩ s) := by
      rw [Finset.insert_erase (by simpa using hne), Finset.insert_erase (Finset.mem_univ _)]
    rw [XiV, e, finsetBoxSum_insert flat (by simp [s, hne.symm]) fun i _ => mem i,
      finsetBoxSum_insert flat (by simp [s]) fun i _ => mem i,
      ← flat.assoc (mem _) (mem _) (cone.finsetBoxSum₂ fun i _ => mem i)]
    refine dRay_rest (J := s.image fun α : Fin d => nE p j α) ?_ (inN _ (cone.finsetBoxSum₂ fun i _ => mem i))
      ((cone_livesOn _).1.finsetBoxSum₂ fun α hα => ((gen_carryVariable α).livesOn (xi α).2).mono
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((cone_livesOn _).1.box _ (((gen_carryVariable a).livesOn (xi a).2).mono Finset.subset_union_left) _
        (((gen_carryVariable b).livesOn (xi b).2).mono Finset.subset_union_right)) hx hy
    simp +contextual [nE_inj, s, Fin.ext_iff]
  · obtain ⟨D⟩ := exists_digits (W := W)
    have all : Fil.Keeps _ Ξ' (negCoordinateFiltration W (nms (p ^ (j + 1)) ιE d)) := (opp.keeps_iff _).2 (by
      rw [← block_names_neg_eq_negT, ← HCone.Par.inner_box_left_of_parallel (neg_top _) (par_top hΞ.2).symm (par_top hΞ'.2).symm, opp,
        coneInner_zero_right])
    have step : ∀ J ⊆ nms (p ^ (j + 1)) ιE d, Disjoint I J →
        Fil.Keeps (XiV W (j + 1) fun α : Fin d => vE p j α) Ξ' (negCoordinateFiltration W (I ∪ J)) →
        Fil.Keeps (XiV W (j + 1) fun α : Fin d => vE p j α) Ξ' (negCoordinateFiltration W I) := fun J => by
      induction J using Finset.induction_on with
      | empty => simp
      | insert n J hn ih =>
        intro sub hd h
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (sub (Finset.mem_insert_self _ _))
        rw [Finset.disjoint_insert_right] at hd
        refine ih ((Finset.subset_insert _ _).trans sub) hd.2 ?_
        rw [(gen_carryVariable (p := p) (j := j) l).negRestriction_eq_box_union (by simp [hn, hd.1]), ← digitSum_one (D := D) (gen_carryVariable l).unif]
        refine (isCone_keeps opp).box _ (dig' D _ (fun _ => IsBoundedBorelProfile.const 1) _ (gen_carryVariable l).unif
          fun i _ _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩) _ ?_
        rwa [Finset.union_assoc, Finset.union_comm J, ← Finset.insert_eq]
    exact step (_ \ I) Finset.sdiff_subset Finset.disjoint_sdiff (by rwa [Finset.union_sdiff_of_subset hI])

end AbcFoundations.JetTheory.CutLift

module

public import AbcConjecture.Foundations.Tiling.ClosedArrays
public import AbcConjecture.Foundations.Tiling.FunctionalLaws

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.DeficitBound
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section IntegralEquiv
variable {Z X' Y' : V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem intEquiv_symm (h : ZEquiv S T) : ZEquiv T S := ⟨h.2, h.1⟩

theorem zequiv_trans {U : (∀ v, Z v) → ℚ} (h : ZEquiv S T) (h' : ZEquiv T U) : ZEquiv S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem intEquiv_kronecker {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : ZEquiv S T) (h' : ZEquiv S' T') :
    ZEquiv (kr S S') (kr T T') := ⟨h.1.kr h'.1, h.2.kr h'.2⟩

theorem intEquiv_ne_zero (h : ZEquiv S T) (hT : T ≠ 0) : S ≠ 0 := h.2.res.ne_zero hT

theorem thickAt_of_equiv (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat} {y : V → E2} {c : ℝ}
    (hT : ThickAt G T y c) : ThickAt G S y c :=
  (ThickAt.extend (fun v => e v) (fun v => (e v).injective) (fun x => (h x).symm)
    fun x _ v => (e v).surjective (x v)).1 hT

end IntegralEquiv

def outNats (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, Real.log (Fintype.card (Wo v))

def Oriented (T : (∀ v, X v) → ℚ) (y : V → E2) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (Zi Wo : V → Type) (_ : ∀ v, Fintype (Zi v)) (_ : ∀ v, Fintype (Wo v)) (O : (∀ v, Zi v × Wo v) → ℚ),
    ZEquiv O T ∧ HasSequentialSubprobabilityBound O ord h ∧ ∀ G ∈ 𝒢, ThickAt G O y (outNats Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → E2} {ord : V → ℕ} {h h' j j' : ℝ} {𝒢 : Set Flat}

theorem Oriented.congr (hS : Oriented S y ord h j 𝒢) (e : ZEquiv S T) : Oriented T y ord h j 𝒢 :=
  let ⟨Zi, Wo, i₁, i₂, O, hO, hc⟩ := hS
  ⟨Zi, Wo, i₁, i₂, O, zequiv_trans hO e, hc⟩

omit [DecidableEq V] in
private theorem outNats_prod {Wo Wo' : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (Wo' v)]
    (w : ∀ v, Wo v) (w' : ∀ v, Wo' v) : outNats (fun v => Wo v × Wo' v) = outNats Wo + outNats Wo' := by
  rw [outNats, outNats, outNats, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul]
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne'
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne'

theorem Oriented.kr (hS : Oriented S y ord h j 𝒢) (hT : Oriented T y ord h' j' 𝒢) (hS0 : S ≠ 0) (hT0 : T ≠ 0) :
    Oriented (kr S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨Zi, Wo, _, _, O, hO, hc, hth⟩ := hS
  obtain ⟨Zi', Wo', _, _, O', hO', hc', hth'⟩ := hT
  have h0 := intEquiv_ne_zero hO hS0
  have h0' := intEquiv_ne_zero hO' hT0
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 h0'
  have he : ∀ z, orientedProduct₂ O O' z = AbcFoundations.kr O O' fun v => Equiv.prodProdProdComm _ _ _ _ (z v) := fun _ => rfl
  refine ⟨_, _, inferInstance, inferInstance, orientedProduct₂ O O', zequiv_trans (ZEquiv.of_equiv _ he) (intEquiv_kronecker hO hO'),
    hc.orientedProduct hc', fun G hG => thickAt_of_equiv _ he ?_⟩
  rw [outNats_prod (fun v => (x v).2) fun v => (x' v).2, add_sub_add_comm]
  exact (hth G hG).kr h0 h0' (hth' G hG)

def sides (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h : p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp

theorem sides_of_not {p : Prop} [Decidable p] {M : Type} (h : ¬p) (x : (¬p → M) × (p → M)) :
    sides p M x = x.1 h := dite_eq_right h

instance fintypeSide (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem card_side_pos {p : Prop} (h : p) (M : Type) [Fintype M] : Fintype.card (p → M) = Fintype.card M :=
  Fintype.card_congr ⟨fun f => f h, fun a _ => a, fun _ => rfl, fun _ => rfl⟩

theorem subsingleton_side {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun h' => absurd h' h⟩

theorem card_side_neg {p : Prop} (h : ¬p) (M : Type) [Fintype M] : Fintype.card (p → M) = 1 :=
  have := subsingleton_side h M
  Fintype.card_eq_one_iff.2 ⟨fun h' => absurd h' h, fun _ => Subsingleton.elim ..⟩

omit [DecidableEq V] in
theorem outNats_sides (out : V → Prop) [DecidablePred out] :
    outNats (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [outNats, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with hv
  · rw [card_side_pos hv]
  · simp [card_side_neg hv]

section unit
variable {M : Type} [Fintype M] [DecidableEq M]

private theorem hasSequentialSubprobabilityBound_unitOn {U : Finset V} {s : V} (hs : s ∈ U) (hord : ∀ v ∈ U, v ≠ s → ord s < ord v) :
    HasSequentialSubprobabilityBound (fun x : ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) => unitOn U fun v => sides _ M (x v))
      ord 0 := by
  refine ⟨fun v x => if v = s ∨ v ∉ U then 1 else if sides _ M (x v) = sides _ M (x s) then 1 else 0,
    fun v x => by positivity, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases hv : v = s ∨ v ∉ U
    · simp only [hv, ite_true]
    · obtain ⟨hvs, hvU⟩ := not_or.1 hv
      simp only [sides_of_not hv, h1, h2 s (hord v (not_not.1 hvU) hvs)]
  · by_cases hv : v = s ∨ v ∉ U
    · simp only [ite_eq_left hv, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [card_side_neg (not_not.2 hv), Nat.cast_one]
    · simp only [ite_eq_right hv, Function.update_self, Function.update_of_ne (Ne.symm (not_or.1 hv).1),
        sides_of_not hv, sum_boole, Nat.cast_le_one, card_le_one, mem_filter, mem_univ, true_and]
      exact fun a ha b hb => funext fun _ => ha.trans hb.symm
  · simp only [Real.exp_zero, one_mul, unitOn]
    split_ifs with hx
    · rw [Rat.cast_one, abs_one]
      refine (prod_eq_one fun v _ => ?_).ge
      by_cases hv : v = s ∨ v ∉ U
      · exact ite_eq_left hv
      · rw [ite_eq_right hv, ite_eq_left (hx v (not_not.1 (not_or.1 hv).2) s hs)]
    · rw [Rat.cast_zero, abs_zero]
      positivity

theorem oriented_unitOn [Nonempty V] [Nonempty M] (hord : Function.Injective ord) (U : Finset V) :
    Oriented (unitOn (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty
  · obtain ⟨t⟩ := ‹Nonempty V›
    have he : unitOn (A := M) U = unitOn {t} := funext fun z => by simp [unitOn, not_nonempty_iff_eq_empty.1 hU]
    exact he ▸ this hord {t} (singleton_nonempty t)
  obtain ⟨s, hs, hmin⟩ := exists_min_image U ord hU
  refine ⟨_, _, inferInstance, inferInstance, _, ZEquiv.of_equiv (fun v => sides _ M) fun _ => rfl,
    hasSequentialSubprobabilityBound_unitOn hs fun v hv hvs => (hmin v hv).lt_of_ne fun h => hvs (hord h).symm,
    fun G _ => thickAt_of_equiv (fun v => sides _ M) (fun _ => rfl) ?_⟩
  have hout : (univ.filter fun v => v = s ∨ v ∉ U) = insert s Uᶜ := by ext; simp
  rw [sub_zero, outNats_sides (X := fun _ => M), hout, sum_const, card_insert_of_notMem (by simpa), nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, add_comm]
  exact thickAt_unitOn G hU y

end unit

private theorem oriented_kroneckerPi [Nonempty V] (hord : Function.Injective ord) {m : ℕ} {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, Oriented (T i) y ord 0 0 𝒢) : Oriented (tensorProdFamily T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine (oriented_unitOn (M := Unit) hord ∅).congr (ZEquiv.of_equiv (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    simp [unitOn, tensorProdFamily]
  | succ m ih =>
    have h := (hT 0).kr (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0) (kroneckerPi_ne_zero fun i => h0 i.succ)
    rw [add_zero] at h
    refine h.congr (intEquiv_symm (ZEquiv.of_equiv (fun v => (Fin.consEquiv fun i => X i v).symm) fun _ => ?_))
    exact Fin.prod_univ_succ _

theorem oriented_cat [Nonempty V] (hord : Function.Injective ord) (z : Cat V) : Oriented z.unitTensorProduct y ord 0 0 𝒢 :=
  oriented_kroneckerPi hord (fun _ => unitOn_ne_zero _) fun _ => oriented_unitOn hord _

theorem exists_ord (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else Fintype.equivFin V v + 1, fun u v h => ?_, fun v hv => by simp [hv]⟩
  by_cases hu : u = t <;> by_cases hv : v = t <;> simp_all [Fin.ext_iff.symm]

theorem oriented_of_rows (hord : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v) (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (hth : ∀ G ∈ 𝒢, ThickAt G S y (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ Real.exp h) : Oriented S y ord h j 𝒢 := by
  classical
  let B : ∀ v, Finset (X v) := Function.update (fun _ => univ) t A
  let e : ∀ v, (¬v = t → B v) × (v = t → B v) → X v := fun v a => (sides (v = t) (B v) a).1
  have he : ∀ v, Function.Injective (e v) := fun v => Subtype.val_injective.comp (sides _ _).injective
  have hrange : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v) := fun x hx v => by
    have hB : x v ∈ B v := by
      by_cases hv : v = t
      · subst hv
        simpa [B] using hA x hx
      · simp [B, hv]
    exact ⟨(sides _ _).symm ⟨x v, hB⟩, by simp [e]⟩
  have _ := subsingleton_side (not_not.2 (rfl : t = t)) (B t)
  refine ⟨_, _, inferInstance, inferInstance, fun z => S fun v => e v (z v),
    ⟨IsIntegerRestriction.sub' e fun _ => rfl, IsIntegerRestriction.extend e he (fun _ => rfl) hrange⟩,
    causal_of_rows hord t ht (fun v hv => subsingleton_side hv _) fun a => le_trans ?_ (hh (e t a)),
    fun G hG => (ThickAt.extend e he (fun _ => rfl) hrange).1 ?_⟩
  · have hinj : Function.Injective fun (z : ∀ v, (¬v = t → B v) × (v = t → B v)) v => e v (z v) :=
      fun z z' h => funext fun v => he v (congrFun h v)
    rw [← sum_image (f := fun x => |(S x : ℝ)|) hinj.injOn]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => abs_nonneg _
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [hz]
  · rw [outNats_sides (X := fun v => B v), filter_eq', ite_eq_left (mem_univ t), sum_singleton, Fintype.card_coe]
    simpa only [B, Function.update_self] using hth G hG

end AbcFoundations.Tiling.DeficitBound

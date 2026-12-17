/- Reading edition
Derives closure of definable relations under negation, conjunction, disjunction,
implication, equivalence and finite, bounded, vector and scalar quantifiers, plus
definability of polynomial vanishing and extension coordinates.
-/

import P.Vojta.D.DependentSlotConstraintsDiophantine
noncomputable section
namespace ArithmeticCore.Vojta.DefinableDependentConnectives
open ArithmeticCore.Vojta MvPolynomial SearchHeights2 Encodable
open scoped Classical

variable {G : ℕ → ℕ}

theorem definable_pure (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} (p : Γ.P → Prop) : UniformlyDefinable Γ fun π _ => p π :=
  ⟨fun _ => G 0, .const _, fun π => ⟨fun _ => p π, L.pure _ _ 0, fun _ _ _ => Iff.rfl⟩⟩

theorem definable_not (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {R : ∀ π, Γ.X π → Prop} (h : UniformlyDefinable Γ R) :
    UniformlyDefinable Γ fun π x => ¬R π x := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨fun π => G (c π), hG.comp hc, fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  exact ⟨fun y => ¬R' y, L.not _ _ _ d, fun x y r => not_congr (e x y r)⟩

theorem definable_and4 (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {R S : ∀ π, Γ.X π → Prop} (h : UniformlyDefinable Γ R) (h' : UniformlyDefinable Γ S) :
    UniformlyDefinable Γ fun π x => R π x ∧ S π x := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  refine ⟨fun π => G (max (c π) (c' π) + 2), hG.comp ((hc.max hc').add (.const 2)), fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  obtain ⟨S', d', e'⟩ := h' π
  exact ⟨fun y => R' y ∧ S' y, boundedDiophantine_and L (bounded_definability_mono d (le_max_left _ _)) (bounded_definability_mono d' (le_max_right _ _)),
    fun x y r => and_congr (e x y r) (e' x y r)⟩

theorem definable_or3 (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {R S : ∀ π, Γ.X π → Prop} (h : UniformlyDefinable Γ R) (h' : UniformlyDefinable Γ S) :
    UniformlyDefinable Γ fun π x => R π x ∨ S π x :=
  (definable_not hG L (definable_and4 hG L (definable_not hG L h) (definable_not hG L h'))).congr fun _ _ => by tauto

theorem definable_imp2 (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {R S : ∀ π, Γ.X π → Prop} (h : UniformlyDefinable Γ R) (h' : UniformlyDefinable Γ S) :
    UniformlyDefinable Γ fun π x => R π x → S π x :=
  (definable_or3 hG L (definable_not hG L h) h').congr fun _ _ => by tauto

theorem definable_iff (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {R S : ∀ π, Γ.X π → Prop} (h : UniformlyDefinable Γ R) (h' : UniformlyDefinable Γ S) :
    UniformlyDefinable Γ fun π x => R π x ↔ S π x :=
  (definable_and4 hG L (definable_imp2 hG L h h') (definable_imp2 hG L h' h)).congr fun _ _ => by tauto

theorem definable_forall_finite (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop}
    (hIndexJ : IsAdmissible8 J) (h : UniformlyDefinable (Γ.parameterExtension J) fun p x => R p.1 x p.2) : UniformlyDefinable Γ fun π x => ∀ j, R π x j := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', le⟩ := hc.exists_uniform_sigma_size_bound
  refine ⟨fun π => G (max (c' π) (Nat.card (J π))), hG.comp (hc'.max hIndexJ.2), fun π => ?_⟩
  have := hIndexJ.1 π
  choose R' d e using fun j : J π => h ⟨π, j⟩
  exact ⟨fun y => ∀ j, R' j y, L.all _ _ _ _ (le_max_right _ _) fun j =>
    bounded_definability_mono (d j) ((le π j).trans (le_max_left _ _)), fun x y r => forall_congr' fun j => e j x y r⟩

theorem definable_exists_finite (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop}
    (hIndexJ : IsAdmissible8 J) (h : UniformlyDefinable (Γ.parameterExtension J) fun p x => R p.1 x p.2) : UniformlyDefinable Γ fun π x => ∃ j, R π x j :=
  (definable_not hG L (definable_forall_finite hG L hIndexJ (definable_not hG L h))).congr fun _ _ => not_forall_not.symm

theorem shiftChain_fin_val {P : Type} [HasSize P] {n : P → ℕ} (hn : ShiftChainCondition n) :
    ShiftChainCondition fun p : (Σ π, Fin (n π + 1)) => p.2.val :=
  (hn.comp (ShiftChainCondition.sigma2 ShiftChainCondition.id')).of_le2 fun p => Nat.lt_succ_iff.mp p.2.isLt

theorem definable_forall_le2 (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} (hn : ShiftChainCondition n)
    (h : UniformlyDefinable (Γ.parameterExtension fun π => Fin (n π + 1)) fun p x => R p.1 x p.2.val) : UniformlyDefinable Γ fun π x => ∀ j ≤ n π, R π x j :=
  (definable_forall_finite hG L (IsAdmissible8.fin (hn.add (.const 1))) h).congr fun _ _ =>
    ⟨fun h j => h j.val (Nat.lt_succ_iff.mp j.isLt), fun h j hj => h ⟨j, Nat.lt_succ_of_le hj⟩⟩

theorem definable_exists_le (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} (hn : ShiftChainCondition n)
    (h : UniformlyDefinable (Γ.parameterExtension fun π => Fin (n π + 1)) fun p x => R p.1 x p.2.val) : UniformlyDefinable Γ fun π x => ∃ j ≤ n π, R π x j :=
  (definable_exists_finite hG L (R := fun π x (j : Fin (n π + 1)) => R π x j.val) (IsAdmissible8.fin (hn.add (.const 1))) h).congr fun _ _ =>
    ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, Nat.lt_succ_of_le hj⟩, h⟩, fun ⟨j, hj⟩ => ⟨j.val, Nat.lt_succ_iff.mp j.isLt, hj⟩⟩

theorem definable_exists_ext_type (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {Y : ∀ π, Γ.X π → Type 1} {W : Γ.P → Type}
    {r : ∀ π x, Y π x → (W π → ℂ) → Prop} {hh : ∀ π x a, ∃ y, r π x a y} {R : ∀ π x, Y π x → Prop}
    (h1 : UniformlyDefinable (Γ.adjoinCoordinates W) fun π x => ∃ a, r π x.1 a x.2) (h2 : UniformlyDefinable (Γ.ext Y W r hh) fun π x => R π x.1 x.2) :
    UniformlyDefinable Γ fun π x => ∃ a, R π x a := by
  obtain ⟨c, hc, h1⟩ := h1
  obtain ⟨d, hd, h2⟩ := h2
  refine ⟨fun π => G (G (max (c π) (d π) + 2)), hG.comp (hG.comp ((hc.max hd).add (.const 2))), fun π => ?_⟩
  obtain ⟨firstRel, d1, e1⟩ := h1 π
  obtain ⟨pred2, d2, e2⟩ := h2 π
  refine ⟨fun y => ∃ w, firstRel (Sum.elim y w) ∧ pred2 (Sum.elim y w),
    L.ex _ _ _ _ (boundedDiophantine_and L (bounded_definability_mono d1 (le_max_left _ _)) (bounded_definability_mono d2 (le_max_right _ _))), fun x y hr => ?_⟩
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨w, hw⟩ := hh π x a
    exact ⟨w, (e1 (x, w) (Sum.elim y w) ⟨hr, rfl⟩).1 ⟨a, hw⟩, (e2 ⟨x, a⟩ (Sum.elim y w) ⟨hr, hw⟩).1 ha⟩
  · rintro ⟨w, hw1, hw2⟩
    obtain ⟨a, ha⟩ := (e1 (x, w) (Sum.elim y w) ⟨hr, rfl⟩).2 hw1
    exact ⟨a, (e2 ⟨x, a⟩ (Sum.elim y w) ⟨hr, ha⟩).2 hw2⟩

theorem definable_ext_of_iff {Γ : GaussianRayAgreement} {Y : ∀ π, Γ.X π → Type 1} {W : Γ.P → Type}
    {r : ∀ π x, Y π x → (W π → ℂ) → Prop} {hh : ∀ π x a, ∃ y, r π x a y} {R : ∀ π x, Y π x → Prop}
    {R' : ∀ π, Γ.X π → (W π → ℂ) → Prop} (h : UniformlyDefinable (Γ.adjoinCoordinates W) fun π x => R' π x.1 x.2)
    (e : ∀ π x a y, r π x a y → (R π x a ↔ R' π x y)) : UniformlyDefinable (Γ.ext Y W r hh) fun π x => R π x.1 x.2 := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun π => ?_⟩
  obtain ⟨firstRel, d1, e1⟩ := h π
  exact ⟨firstRel, d1, fun x y hr => (e π x.1 x.2 _ hr.2).trans (e1 (x.1, y ∘ Sum.inr) y ⟨hr.1, rfl⟩)⟩

theorem definable_exists_vec (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : UniformlyDefinable (Γ.adjoinCoordinates W) fun π x => R π x.1 x.2) : UniformlyDefinable Γ fun π x => ∃ a, R π x a := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨fun π => G (c π), hG.comp hc, fun π => ?_⟩
  obtain ⟨R', d, e⟩ := h π
  exact ⟨fun y => ∃ w, R' (Sum.elim y w), L.ex _ _ _ _ d, fun x y r =>
    ⟨fun ⟨a, ha⟩ => ⟨a, (e (x, a) (Sum.elim y a) ⟨r, rfl⟩).1 ha⟩,
      fun ⟨w, hw⟩ => ⟨w, (e (x, w) (Sum.elim y w) ⟨r, rfl⟩).2 hw⟩⟩⟩

theorem definable_forall_vec (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : UniformlyDefinable (Γ.adjoinCoordinates W) fun π x => R π x.1 x.2) : UniformlyDefinable Γ fun π x => ∀ a, R π x a :=
  (definable_not hG L (definable_exists_vec hG L (definable_not hG L h))).congr fun _ _ => not_exists_not.symm

theorem definableFamily_ext_coords (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} (W : Γ.P → Type) : IsDefinableFamily (Γ.adjoinCoordinates W) W fun _ x => x.2 :=
  ⟨fun _ => G (polynomialSize3 (X true - X false : MvPolynomial Bool ℤ)), .const _, fun p =>
    ⟨fun y => y (.inr ()) = y (.inl (.inr p.2)), boundedDiophantine_eq_coords L _ _, fun _ _ r =>
      Eq.congr (congrFun r.2 ()) (congrFun r.1.2 p.2)⟩⟩

theorem definableValue_ext_var (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} : IsDefinableValue (Γ.adjoinCoordinates fun _ => Unit) fun _ x => x.2 () :=
  (definableFamily_ext_coords L (Γ := Γ) fun _ => Unit).pullback4 (.identity4 _) fun _ => ()

theorem definable_exists_scalar (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {R : ∀ π, Γ.X π → ℂ → Prop}
    (h : UniformlyDefinable (Γ.adjoinCoordinates fun _ => Unit) fun π x => R π x.1 (x.2 ())) : UniformlyDefinable Γ fun π x => ∃ a, R π x a :=
  (definable_exists_vec hG L h).congr fun _ _ => ⟨fun ⟨a, ha⟩ => ⟨fun _ => a, ha⟩, fun ⟨a, ha⟩ => ⟨a (), ha⟩⟩

theorem definable_forall_scalar (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {R : ∀ π, Γ.X π → ℂ → Prop}
    (h : UniformlyDefinable (Γ.adjoinCoordinates fun _ => Unit) fun π x => R π x.1 (x.2 ())) : UniformlyDefinable Γ fun π x => ∀ a, R π x a :=
  (definable_not hG L (definable_exists_scalar hG L (definable_not hG L h))).congr fun _ _ => not_exists_not.symm

theorem tower_submodules_aeval_eq_zero (hG : ShiftChainCondition G) (L : DefinabilityClosure G) {Γ : GaussianRayAgreement} {W : Γ.P → Type} (p : ∀ π, MvPolynomial (W π) ℤ)
    (hp : ShiftChainCondition fun π => polynomialSize3 (p π)) : UniformlyDefinable (Γ.adjoinCoordinates W) fun π x => aeval x.2 (p π) = 0 :=
  ⟨fun π => G (polynomialSize3 (p π)), hG.comp hp, fun π =>
    ⟨_, (L.zero (W π) (p π) _ le_rfl).reindex2 Sum.inr, fun _ _ r =>
      Iff.of_eq (congrArg (fun z => aeval z (p π) = 0) r.2)⟩⟩

end ArithmeticCore.Vojta.DefinableDependentConnectives

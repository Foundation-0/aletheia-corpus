module

public import AbcConjecture.Foundations.Tiling.FormalSums.Values
public import AbcConjecture.Foundations.Tiling.Pencil

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.FormalSums
variable {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ]

open Classical in
@[reducible] def hiddenLegs (a : ι → End A) : Hid where
  L := Σ i, (a i).L
  X p := Option ((a p.1).X p.2)
  d p := (a p.1).d p.2
  wt p o := o.elim 0 ((a p.1).wt p.2)
  blank _ := none
  wt_blank _ := rfl

@[reducible] def simple (a : ι → End A) (v : Matrix ρ ι ℚ) : Sm (hiddenLegs a) (ρ × A) where
  O := ι
  Z := Unit
  T i _ k x := v k.1 i * WeightedPlacedTensor.active (X := fun i => (a i).X) i ((a i).T k.2) x
  w i := (a i).w0

def rowsOf (ρ A : Type) [Fintype A] (c : ℝ) : ρ → End A := fun _ => (End.plain A).up c

open Classical in
def plainRowLetters (c : ℝ) (k : ρ × A) : ∀ l, (End.blk (rowsOf ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none

theorem rowX_injective (c : ℝ) : Function.Injective (plainRowLetters (ρ := ρ) (A := A) c) := by
  classical
  rintro ⟨r, ω⟩ ⟨r', ω'⟩ e
  obtain rfl : r = r' := congrFun e none
  have key : ∀ ω : A, plainRowLetters c (r, ω) (some ⟨r, ()⟩) = some ω := fun _ => ite_eq_left rfl
  rw [Option.some_injective _ ((key ω).symm.trans ((congrFun e _).trans (key ω')))]

theorem row_T_self (c : ℝ) (k : ρ × A) : (End.blk (rowsOf ρ A c)).T k (plainRowLetters c k) = 1 := by
  refine (ite_eq_left rfl).trans ((active_eq (X := fun r => (rowsOf ρ A c r).X) (x := fun _ => k.2)
    (fun j _ hj => ite_eq_right hj) fun _ => ite_eq_left rfl).trans (ite_eq_left rfl))

theorem row_support {c : ℝ} {k : ρ × A} {z} (h : (End.blk (rowsOf ρ A c)).T k z ≠ 0) : z = plainRowLetters c k := by
  classical
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
  obtain ⟨h3, x, hx, h4⟩ := of_active_ne_zero h2
  have h5 : x () = k.2 := (ite_ne_right_iff.1 h4).1
  funext l
  rcases l with _ | ⟨r, l⟩
  · exact h1
  · by_cases hr : r = k.1
    · subst hr
      exact (hx l).trans ((congrArg some h5).trans (ite_eq_left rfl).symm)
    · exact (h3 r l hr).trans (ite_eq_right hr).symm

variable (s c : ℝ) (a : ι → End A) (v : Matrix ρ ι ℚ)

def pencilLetters (i : ι) (k : ρ × A) (x : ∀ l, (hiddenLegs a).X l) : ∀ l, (pencil s (rowsOf ρ A c) a v).X l :=
  Sum.rec (plainRowLetters c k) (Option.rec i x)

theorem pencil_T (i k x) : (pencil s (rowsOf ρ A c) a v).T (pencilLetters s c a v i k x) = (simple a v).T i () k x := by
  classical
  refine (sum_eq_single k (fun β _ hβ => sum_eq_zero fun α _ => ?_) (by simp)).trans ?_
  · refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (not_not.1 fun h => hβ ?_)) _
    exact (rowX_injective c (row_support h)).symm
  · refine (sum_eq_single (i, k.2) (fun α _ hα => ?_) (by simp)).trans ?_
    · by_cases h1 : k.2 = α.2
      · exact mul_eq_zero_of_right _ (ite_eq_right fun h2 : i = α.1 => hα (Prod.ext h2.symm h1.symm))
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (ite_eq_right h1) _) _
    · exact congrArg₂ (· * ·) ((congrArg₂ (· * ·) (ite_eq_left rfl) (row_T_self c k)).trans (mul_one _))
        (ite_eq_left rfl)

theorem pencil_support (z) (h : (pencil s (rowsOf ρ A c) a v).T z ≠ 0) : ∃ i k x, z = pencilLetters s c a v i k x := by
  obtain ⟨β, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  have h3 := row_support (right_ne_zero_of_mul (left_ne_zero_of_mul h2))
  refine ⟨z (.inr none), β, fun p => z (.inr (some p)), funext ?_⟩
  rintro (l | _ | p)
  exacts [congrFun h3 l, rfl, rfl]

theorem pencil_tot (i k x) : (pencil s (rowsOf ρ A c) a v).tot (pencilLetters s c a v i k x) =
    c + ((a i).w0 + ∑ l, (hiddenLegs a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  have h1 : ∑ l, (End.blk (rowsOf ρ A c)).wt l (plainRowLetters c k l) = c := by
    refine (Fintype.sum_option _).trans
      ((congrArg₂ (· + ·) (zero_add c) (sum_eq_zero fun p _ => ?_)).trans (add_zero c))
    change Option.elim (plainRowLetters c k (some p)) 0 (fun _ => (0 : ℝ)) = 0
    cases plainRowLetters c k (some p) <;> rfl
  have h2 : ∑ l, (End.blk a).wt l (Option.rec (motive := (End.blk a).X) i x l) =
      (a i).w0 + ∑ l, (hiddenLegs a).wt l (x l) := Fintype.sum_option _
  refine (congrArg₂ (· + ·) ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) h1 h2)) rfl).trans ?_
  change _ + (0 + 0 + -(s * Real.log (Fintype.card A))) = _
  ring

theorem ex_pencil_eq (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) : (pencil s (rowsOf ρ A c) a v).ex F G =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) * (simple a v).ex F s s G := by
  let b := ((simple a v).toWeightedTensor s s).up (-(s * Real.log (Fintype.card A)))
  have key : b.Img (pencil s (rowsOf ρ A c) a v) ∧ (pencil s (rowsOf ρ A c) a v).Img b := by
    refine img_of_embed (fun x => pencilLetters s c a v (x .o) (x .t) fun l => x (.hid l)) ?_ (fun x x' e => ?_)
      (fun x => (pencil_T s c a v _ _ _).symm) (fun z hz => ?_) fun x _ => ?_
    · rintro (l | _ | p) x₁ x₂ e
      · have : x₁ .t = x₂ .t := e .t (by rcases l with _ | p <;> exact (zero_add _).symm)
        exact congrFun (congrArg (plainRowLetters c) this) l
      exacts [e .o rfl, e (.hid p) rfl]
    · funext l
      rcases l with _ | _ | _ | p
      exacts [congrFun e (.inr none), rfl, rowX_injective c (funext fun l => congrFun e (.inl l)),
        congrFun e (.inr (some p))]
    · obtain ⟨i, k, x, rfl⟩ := pencil_support s c a v z hz
      exact ⟨Leg.tuple i () k x, rfl⟩
    · obtain ⟨i, _, k, x, rfl⟩ := Leg.exists_tuple x
      refine Eq.trans ?_ (pencil_tot s c a v i k x).symm
      have := (simple a v).tot_tuple s s i () k x
      simp only [WeightedPlacedTensor.tot, add_zero] at this
      refine (congrArg₂ (· + ·) this rfl).trans ?_
      change _ + (0 + -(s * Real.log (Fintype.card A))) = _
      rw [hc]
      ring
  exact (le_antisymm (key.2.ex_le F hG) (key.1.ex_le F hG)).trans (WeightedPlacedTensor.ex_up F _ _)

@[reducible] def joined : Sm (hiddenLegs a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (simple a v).T (Sm.full (hiddenLegs a) (ρ × A)).T
  w := Sum.elim (simple a v).w fun _ => 0

theorem full_res_joined : (Sm.full (hiddenLegs a) (ρ × A)).Res (joined a v) :=
  .of_maps .inr id (fun _ _ => rfl) fun _ => le_rfl

theorem joined_sub : (joined a v).sub .inl = simple a v := rfl

def withPlain (ρ : Type) (a : ι → End A) : ι ⊕ ρ → End A := Sum.elim a (rowsOf ρ A 0)

open Classical in
def plainX (o : ι ⊕ ρ × A) (x : ∀ l, (hiddenLegs a).X l) : ∀ l, (hiddenLegs (withPlain ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem active_plainX_left (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    WeightedPlacedTensor.active (X := fun i => (a i).X) i T x =
      WeightedPlacedTensor.active (X := fun j => (withPlain ρ a j).X) (.inl i) T (plainX a (.inl i) x) := by
  by_cases h : (∀ j l, j ≠ i → x ⟨j, l⟩ = none) ∧ ∃ y : ∀ l, (a i).X l, ∀ l, x ⟨i, l⟩ = some (y l)
  · obtain ⟨h1, y, hy⟩ := h
    refine (active_eq h1 hy).trans (active_eq (X := fun j => (withPlain ρ a j).X) (i := .inl i) (x := y)
      (z := plainX a (.inl i) x) ?_ hy).symm
    rintro (j | r) l hj
    exacts [h1 j l fun e => hj (congrArg _ e), rfl]
  · refine Eq.trans (b := 0) (not_not.1 fun h' => h ?_) (Eq.symm (not_not.1 fun h' => h ?_))
    · obtain ⟨h1, y, hy, -⟩ := of_active_ne_zero h'
      exact ⟨h1, y, hy⟩
    · obtain ⟨h1, y, hy, -⟩ := of_active_ne_zero h'
      exact ⟨fun j l hj => h1 (.inl j) l fun e => hj (Sum.inl_injective e), y, hy⟩

open Classical in
theorem active_plainX_right (k : ρ × A) (ω : A) (x) :
    WeightedPlacedTensor.active (X := fun j => (withPlain ρ a j).X) (.inr k.1) ((End.plain A).T ω) (plainX a (.inr k) x) =
      if k.2 = ω ∧ x = (hiddenLegs a).blank then 1 else 0 := by
  by_cases hx : x = (hiddenLegs a).blank
  · refine (active_eq (X := fun j => (withPlain ρ a j).X) (i := .inr k.1) (x := fun _ => k.2) ?_
      fun _ => ite_eq_left rfl).trans (ite_congr (propext (and_iff_left hx).symm) (fun _ => rfl) fun _ => rfl)
    rintro (j | r) l hj
    exacts [congrFun hx ⟨j, l⟩, ite_eq_right fun e => hj (congrArg _ e)]
  · refine Eq.trans (not_not.1 fun h' => hx (funext fun p => ?_)) (ite_eq_right fun e => hx e.2).symm
    exact (of_active_ne_zero h').1 (.inl p.1) p.2 Sum.inl_ne_inr

theorem sum_plainX (o : ι ⊕ ρ × A) (x) :
    ∑ l, (hiddenLegs (withPlain ρ a)).wt l (plainX a o x l) = ∑ l, (hiddenLegs a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  refine add_eq_left.2 (sum_eq_zero fun r _ => sum_eq_zero fun l _ => ?_)
  change Option.elim (plainX a o x ⟨.inr r, l⟩) 0 (fun _ => (0 : ℝ)) = 0
  cases plainX a o x ⟨.inr r, l⟩ <;> rfl

theorem joined_img [DecidableEq ρ] (h : ℝ) :
    ((joined a v).toWeightedTensor h s).Img ((simple (withPlain ρ a) (Matrix.fromCols v 1)).toWeightedTensor h s) := by
  classical
  refine img_of_pull (fun x => Leg.tuple (Sum.map id Prod.fst (x .o)) () (x .t) (plainX a (x .o) fun l => x (.hid l)))
    ?_ (fun x => ?_) fun x _ => ?_
  · rintro (_ | _ | _ | ⟨i | r, l⟩) x₁ x₂ e
    exacts [congrArg (Sum.map id Prod.fst) (e .o rfl), rfl, e .t rfl, e (.hid ⟨i, l⟩) rfl,
      congrArg (fun o => plainX a o (fun l => x₁ (.hid l)) ⟨.inr r, l⟩) (e .o rfl)]
  · obtain ⟨o, _, k, x, rfl⟩ := Leg.exists_tuple x
    rcases o with i | k'
    · exact congrArg (v k.1 i * ·) (active_plainX_left a i _ x)
    · refine Eq.trans ?_ (congrArg ((1 : Matrix ρ ρ ℚ) k.1 k'.1 * ·) (active_plainX_right a k' k.2 x).symm)
      change (Sm.full (hiddenLegs a) (ρ × A)).T k' () k x = _
      simp only [Matrix.one_apply, Prod.ext_iff, ite_mul, one_mul, zero_mul, eq_comm (a := k.1), and_assoc, ite_and]
  · obtain ⟨o, _, k, x, rfl⟩ := Leg.exists_tuple x
    refine (Sm.tot_tuple _ _ _ _ _ _ _).trans_le (le_of_le_of_eq ?_ (Sm.tot_tuple _ _ _ _ _ _ _).symm)
    refine add_le_add ?_ (sum_plainX a o x).ge
    rcases o with i | k'
    exacts [le_rfl, (add_zero (0 : ℝ)).ge]

end AbcFoundations.Tiling.FormalSums

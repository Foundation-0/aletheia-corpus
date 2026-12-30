import GaussianModel.FormsAsCovers.HallTheorem.UltrapowerRetraction
import GaussianModel.Ramanujan.Field.Brackets.LinearAlgebraOfObject
import GaussianModel.Ramanujan.LengthCategory.Freyd.SmallValues

namespace FormsAsCovers.Hall

open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent RamanujanBound

variable {R : Type} [OpField R] [IsHard (lin R)] {C : Type*} [Category C] [Abelian C] [SemiLength C] {X : C} {S : Set Site}
  {ι J K : Type} [Finite ι] [Finite J] [Finite K] {ε : ℝ}

theorem exists_small_action {A : Type} [Ring A] (f : A →+* End X) : ∃ (D : Type) (_ : SmallCategory D) (_ : Abelian D) (_ : Length D) (Y : D) (g : A →+* End Y),
    ∀ a, RamanujanBound.rank (g a).asHom = RamanujanBound.rank (f a).asHom := by
  have := Abelian.hasFiniteBiproducts (C := C)
  obtain ⟨P, _, _, _, F, _, Y, g, h⟩ : ∃ (P : Type) (_ : SmallCategory P) (_ : Preadditive P) (_ : HasFiniteBiproducts P) (F : P ⥤ C) (_ : F.Additive) (Y : P)
      (g : A →+* End Y), ∀ a, RamanujanBound.rank (F.map (g a)) = RamanujanBound.rank (f a).asHom := by
    let F := SingleObj.functor f.toMonoidHom
    have : F.Additive := ⟨f.map_add _ _⟩
    have : (Freyd.matLift F).Additive := by clear_value F; exact {}
    obtain ⟨Q, _, ⟨e⟩⟩ := (Freyd.essentiallySmall_mat (P := SingleObj A)).equiv_smallCategory
    replace e := e.symm
    let := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
    have := e.fullyFaithfulFunctor.additive_ofFullyFaithful
    have : HasFiniteProducts Q := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
    let G := Mat_.embedding (SingleObj A) ⋙ e.inverse
    refine ⟨Q, _, _, .of_hasFiniteProducts, e.functor ⋙ Freyd.matLift F, inferInstance, G.obj (.star A),
      ⟨⟨⟨fun a => G.map a, G.map_id _⟩, fun a b => G.map_comp (Y := .star A) b a⟩, G.map_zero .., fun _ _ => G.map_add⟩, fun a => ?_⟩
    let i (x : SingleObj A) : (⨁ fun _ : Unit => F.obj x) ≅ F.obj x := ⟨biproduct.π (fun _ => F.obj x) (), biproduct.ι (fun _ => F.obj x) (), by ext; simp, by simp⟩
    have k : Mat_.embedding _ ⋙ Freyd.matLift F ≅ F := NatIso.ofComponents i fun {x y} a => by
      show biproduct.matrix (fun _ _ : Unit => F.map a) ≫ (i y).hom = (i x).hom ≫ F.map a
      ext; simp [i]
    replace k := (Mat_.embedding (SingleObj A)).isoWhiskerLeft (e.invFunIdAssoc (Freyd.matLift F)) ≪≫ k
    exact rank_congr (k.app (.star A)) (k.app (.star A)) (by first | exact k.hom.naturality a | exact (k.hom.naturality a).symm)
  let := SemiLength.comap (Formula.lift F)
  let G := Formula.of P ⋙ NullSerreQuotient.Q _
  refine ⟨NullSerreQuotient (Formula P), inferInstance, inferInstance, inferInstance, G.obj Y, .comp (.mk' (G.mapEnd Y) fun _ _ => G.map_add) g, fun a => ?_⟩
  have k : SameRanks (NullSerreQuotient.Q _) (Formula.lift F) := fun _ _ f => (NullSerreQuotient.rank_map f).trans (rank_map_eq_len (Formula.lift F) f).symm
  exact (k.comp _ (Formula.liftIso F) (g a)).trans (h a)

theorem exists_lin_action {A : Type} [Ring A] (f : A →+* End X) (pos : 0 < len X) :
    ∃ (N : Lin) (_ : Ranked N) (g : A →+* Op N), ∀ a, RamanujanBound.rank (f a).asHom = len X * ‖g a‖ := by
  obtain ⟨D, _, _, _, Y, g, h⟩ := exists_small_action f
  have l : len Y = len X := by simpa [End.asHom] using h 1
  obtain ⟨N, _, φ, k⟩ := exists_lin_of_object (pos.trans_eq l.symm)
  refine ⟨N, ‹_›, φ.comp g, fun a => ?_⟩
  have := Abelian.hasFiniteBiproducts (C := D)
  have e : biproduct.desc (fun _ : Fin 1 => (g a).asHom) = biproduct.π _ 0 ≫ (g a).asHom := by ext i; simp [Subsingleton.elim i 0]
  have := k fun _ : Fin 1 => (g a).asHom
  rw [e, rank_epi_comp, h, l, Finset.sup_const (by simp), eq_div_iff pos.ne'] at this
  exact this.symm.trans (mul_comm ..)

omit [Finite ι] in
theorem Affine.map_eval {R : Type} {A B : Type*} [Ring R] [Ring A] [Ring B] (f : A →+* B) (E : Affine R ι) (ρ : R →+* A) (φ : ι → A) :
    f (E.eval ρ φ) = E.eval (f.comp ρ) fun i => f (φ i) := by simp [Affine.eval, map_list_sum, Function.comp_def]

omit [Finite ι] in
theorem hall (ρ : R →+* End X) (c : S.Countable) {φ : ι → End X} (wild : ∀ i, ActsOn ρ ρ S (φ i)) (E : J → Affine R ι)
    (solves : ∀ j, (E j).eval ρ φ = 0) (P : K → Affine R ι) (pos : 0 < ε) (large : 0 < len X := by assumption) :
    ∃ ψ : ι → R, (∀ j, ‖(E j).eval (.id R) ψ‖ ≤ ε) ∧ ∀ k, RamanujanBound.rank ((P k).eval ρ φ).asHom ≤ len X * (‖(P k).eval (.id R) ψ‖ + ε) := by
  let A := (FreeRing.lift (Sum.elim ρ φ)).range
  have : Small.{0} A := small_range (FreeRing.lift (Sum.elim ρ φ))
  let e := Shrink.ringEquiv.{0} A
  obtain ⟨N, _, g, h⟩ : ∃ (N : Lin) (_ : Ranked N) (g : A →+* Op N), ∀ a, RamanujanBound.rank (A.subtype a).asHom = len X * ‖g a‖ := by
    obtain ⟨N, _, g, h⟩ := exists_lin_action (A.subtype.comp e.toRingHom) large
    exact ⟨N, ‹_›, g.comp e.symm.toRingHom, fun a => by simpa using h (e.symm a)⟩
  let ρ' := ρ.codRestrict A fun x => ⟨.of (.inl x), FreeRing.lift_of ..⟩
  let φ' (i) : A := ⟨φ i, .of (.inr i), FreeRing.lift_of ..⟩
  have zero {a} (z : A.subtype a = 0) : g a = 0 := by
    have : ‖g a‖ = 0 := by simpa [large.ne'] using (h a).symm.trans ((congrArg (RamanujanBound.rank <| End.asHom ·) z).trans (rank_zero ..))
    exact Op.ext fun v => congrFun ((rk_eq_zero.1 this).le (x := fun _ => g a v) (by simp)) ()
  obtain ⟨ψ, a, b⟩ := hall_lin (ρ := g.comp ρ') (φ := fun i => g (φ' i))
    (fun i => mem_wilds.2 ⟨S, c, mem_wild.2 fun x o => sub_eq_zero.1 (by simpa using zero (a := ρ' x * φ' i - φ' i * ρ' x) (sub_eq_zero.2 (wild i x o).symm))⟩) E
    (fun j => (Affine.map_eval ..).symm.trans (zero ((Affine.map_eval ..).trans (solves j)))) P pos
  refine ⟨ψ, a, fun k => le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (b k) large.le)⟩
  rw [← Affine.map_eval, ← h, Affine.map_eval]; rfl

end FormsAsCovers.Hall

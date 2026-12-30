module

public import AbcConjecture.Foundations.HadamardValuedLattices.MatrixAction

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.PositivePrimitiveRelations
universe u

section Over
variable {R X Y Q X' Y' Q' : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y']
  [AddCommGroup Q'] [Module R Q']

def above (j : X →ₗ[R] Y) (q : X →ₗ[R] Q) (S : Submodule R Q) : Submodule R Y := (S.comap q).map j

variable {j : X →ₗ[R] Y} {q : X →ₗ[R] Q} {j' : X' →ₗ[R] Y'} {q' : X' →ₗ[R] Q'}

theorem above_le (hj : Function.Injective j) (hq : Function.Surjective q) {S T : Submodule R Q} :
    above j q S ≤ above j q T ↔ S ≤ T := by
  rw [above, above, Submodule.map_le_map_iff_of_injective hj, Submodule.comap_le_comap_iff_of_surjective hq]

theorem above_inf (hj : Function.Injective j) (S T : Submodule R Q) :
    above j q (S ⊓ T) = above j q S ⊓ above j q T := by
  rw [above, Submodule.comap_inf, Submodule.map_inf _ hj, above, above]

theorem above_map_quot (Z : Submodule R X) : above j q (Z.map q) = Z.map j ⊔ above j q ⊥ := by
  rw [above, Submodule.comap_map_eq, Submodule.map_sup, above, Submodule.comap_bot]

theorem above_sup (hq : Function.Surjective q) (S T : Submodule R Q) :
    above j q (S ⊔ T) = above j q S ⊔ above j q T := by
  have image : S ⊔ T = (S.comap q ⊔ T.comap q).map q := by
    rw [Submodule.map_sup, Submodule.map_comap_eq_of_surjective hq, Submodule.map_comap_eq_of_surjective hq]
  rw [image, above_map_quot, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))

theorem above_trace (Z : Submodule R Y) : above j q ((Z.comap j).map q) = Z ⊓ above j q ⊤ ⊔ above j q ⊥ := by
  rw [above_map_quot, Submodule.map_comap_eq, inf_comm, above, above, Submodule.comap_top, Submodule.map_top]

variable {a : Q →ₗ[R] Q'} {b : X →ₗ[R] X'} {c : Y →ₗ[R] Y'}

theorem above_map (hq : Function.Surjective q) (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q) : above j' q' (S.map a) = (above j q S).map c ⊔ above j' q' ⊥ := by
  have image : S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp, Submodule.map_comap_eq_of_surjective hq]
  rw [image, above_map_quot, ← Submodule.map_comp, ← hcb, Submodule.map_comp, above, above]

theorem above_comap (hj' : Function.Injective j') (hab : a ∘ₗ q = q' ∘ₗ b) (hcb : c ∘ₗ j = j' ∘ₗ b)
    (S : Submodule R Q') : above j q (S.comap a) = (above j' q' S).comap c ⊓ above j q ⊤ := by
  have preimage : (S.comap a).comap q = ((above j' q' S).comap c).comap j := by
    rw [← Submodule.comap_comp, hab, ← Submodule.comap_comp, hcb, Submodule.comap_comp, Submodule.comap_comp, above,
      Submodule.comap_map_eq_of_injective hj']
  rw [above, preimage, Submodule.map_comap_eq, inf_comm, above, above, Submodule.comap_top, Submodule.map_top]
end Over

section Rows
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι ι' κ : Type}

def rowIncl (A : Submodule R (κ → W)) (ι : Type) : (ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rowIncl_injective (A : Submodule R (κ → W)) : Function.Injective (rowIncl A ι) :=
  fun _ _ e => funext fun i => Subtype.ext (funext fun k => congrFun e (i, k))

theorem compLeft_surjective {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    {q : X →ₗ[R] Q} (hq : Function.Surjective q) : Function.Surjective (q.compLeft ι) :=
  hq.comp_left

theorem act_compLeft [Fintype ι] {X Q : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    (q : X →ₗ[R] Q) (t : Matrix ι' ι R) : act Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ act X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [act_apply]

open Classical in
theorem act_rowIncl [Fintype ι] [Fintype κ] (A : Submodule R (κ → W)) (t : Matrix ι' ι R) :
    act W (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ∘ₗ rowIncl A ι = rowIncl A ι' ∘ₗ act A t := by
  refine LinearMap.ext fun x => funext fun p => ?_
  simp [act_apply, rowIncl, Fintype.sum_prod_type, Matrix.one_apply]

theorem act_coord [Fintype ι] {I : Type} {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (t : Matrix ι' ι R) (x : ι → ∀ i, V i) (i : I) :
    (fun k => act (∀ i, V i) t x k i) = act (V i) t fun k => x k i := by
  funext k
  simp [act_apply]
end Rows

end AbcFoundations.PositivePrimitiveRelations

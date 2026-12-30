module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.AlgebraicStatements

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Gate
open AbcNumberFields.TorusTowers

namespace ChartNatural
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem lead_map {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem minor_map {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    minor (M.map f) τ i l = f (minor M τ i l) :=
  lead_map f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : Chart σ s s' r)
  (z : Columns (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem forms_map : κ.forms (z.map f) = (κ.forms z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [Chart.forms, Columns.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem pivot_map (i : Fin (s + r + 1)) : κ.pivot (z.map f) i = f (κ.pivot z i) := by
  unfold Chart.pivot
  rw [forms_map, lead_map]

omit [Fintype σ] [DecidableEq σ] in
theorem base_map : κ.base (z.map f) = f (κ.base z) := by
  unfold Chart.base
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem x_map (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem snoc_map (a : Fin r') : (Matrix.of fun l' => Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
    (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [Columns.map]

end ChartNatural

open ChartNatural in
theorem chartNatural : ChartNatural := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨pivot_map f κ z, base_map f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [Chart.entry, x_map, pivot_map, base_map, forms_map, minor_map, snoc_map, lead_map, apply_ite f, map_ofNat]
  · simp [Chart.gain, x_map, pivot_map, map_prod]

end AbcNumberFields.Extra.Towers.Gate

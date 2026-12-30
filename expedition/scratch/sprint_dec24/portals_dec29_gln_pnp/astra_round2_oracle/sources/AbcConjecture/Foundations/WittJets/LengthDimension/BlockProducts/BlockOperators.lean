module

public import AbcConjecture.Foundations.WittJets.Definitions.WittAction

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open AbcFoundations.JetTheory
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

section Over
variable {Z Z' : Type} {L : Z → Lvl M} {L' : Z' → Lvl M} {φ φ' : End M}

def Over (L : Z → Lvl M) (φ : End M) : Prop := ∀ ψ, (∀ z, (L z).CommutesWithLevel₂ ψ) → Commute ψ φ

theorem Over.fn (z : Z) (f : ℝ → K) : Over L ((L z).fn f) := fun _ h => (h z f).symm
theorem Over.mul (h : Over L φ) (h' : Over L φ') : Over L (φ * φ') := fun ψ hψ => (h ψ hψ).mul_right (h' ψ hψ)
theorem Over.inv {u : (End M)ˣ} (h : Over L u.1) : Over L u⁻¹.1 := fun ψ hψ => (h ψ hψ).units_inv_right

theorem Over.commute (keep : ∀ z z', (L z).Keeps (L' z').up ∧ (L z).Keeps (L' z').dn) (h : Over L φ)
    (h' : Over L' φ') : Commute φ φ' :=
  h' φ fun z' f => h _ fun z => Lvl.com_fn_of_keeps (keep z z').1 (keep z z').2 f
end Over

section Act
variable {p n D : ℕ} [Fact p.Prime] {L : ZMod (p ^ n) → Lvl M} {c c' : ℝ}

theorem _root_.AbcFoundations.WittJets.WittVectorAction.over (u : WittVectorAction L D c) (ξ : WittVector p K) : Over L (u.U ξ).1 :=
  fun ψ h => (u.commuteOfCommuteLevels ψ h).1 ξ

theorem _root_.AbcFoundations.WittJets.WittVectorAction.stab_U (u : WittVectorAction L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).KeepsSub T) : Stab (u.U ξ).1 T := ((u.stab T h).1 ξ).1

theorem _root_.AbcFoundations.WittJets.WittVectorAction.stab_inv (u : WittVectorAction L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).KeepsSub T) : Stab (u.U ξ)⁻¹.1 T := ((u.stab T h).1 ξ).2

def _root_.AbcFoundations.WittJets.WittVectorAction.mono (u : WittVectorAction L D c) (h : c ≤ c') : WittVectorAction L D c' :=
  { u with
    cocycleNear := fun ξ ε => (u.cocycleNear ξ ε).mono (by gcongr)
    pt := fun z => (u.pt z).mono (by gcongr) }
end Act

theorem commute_of_stab {φ e : End M} (he : e * e = e) (h : Stab φ (im e)) (h' : Stab φ (im (1 - e))) :
    Commute φ e := by
  have h₁ : e * (φ * e) = φ * e := (im_le_iff he).1 ((im_mul φ e).trans_le h)
  have h₂ : (1 - e) * (φ * (1 - e)) = φ * (1 - e) :=
    (im_le_iff (IsIdempotentElem.one_sub he)).1 ((im_mul φ _).trans_le h')
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm

section Prod
variable {σ : Type}

theorem list_prod_mul {A : Type} [Monoid A] {f g : σ → A} (h : ∀ β β', β ≠ β' → Commute (g β) (f β'))
    {l : List σ} (hl : l.Nodup) : (l.map fun β => f β * g β).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have com : Commute (g β) (l.map f).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      exact h β β' fun e => hβ (e ▸ hβ')
    simp only [List.map_cons, List.prod_cons, ih hl]
    rw [mul_assoc, ← mul_assoc (g β), com.eq, mul_assoc, mul_assoc]

theorem stab_list_prod {f : σ → End M} {S : M.Sub Unit} (h : ∀ β, Stab (f β) S) (l : List σ) :
    Stab (l.map f).prod S := by
  induction l with
  | nil => exact .one S
  | cons β l ih => exact (h β).mul ih

theorem shifts_list_prod {f : σ → End M} {x : M.F} {c : ℝ} (h : ∀ β, Shifts (f β) x x c) (l : List σ) :
    Shifts (l.map f).prod x x (l.length * c) := by
  induction l with
  | nil => simpa using Shifts.of_stab fun a => Stab.one (x.step a)
  | cons β l ih => simpa [add_mul, add_comm] using (h β).mul ih

variable [Fintype σ]

def orderedBlockProd {A : Type} [Monoid A] (f : σ → A) : A := (Finset.univ.toList.map f).prod

theorem orderedBlockProd_one {A : Type} [Monoid A] : orderedBlockProd (fun _ : σ => (1 : A)) = 1 := by simp [orderedBlockProd]

variable {Z : σ → Type} {L : ∀ β, Z β → Lvl M}
  (keep : ∀ β β', β ≠ β' → ∀ z z', (L β z).Keeps (L β' z').up ∧ (L β z).Keeps (L β' z').dn)
include keep

theorem orderedBlockProd_mul {f g : σ → End M} (hf : ∀ β, Over (L β) (f β)) (hg : ∀ β, Over (L β) (g β)) :
    orderedBlockProd f * orderedBlockProd g = orderedBlockProd fun β => f β * g β :=
  (list_prod_mul (fun β β' h => (hg β).commute (keep β β' h) (hf β')) (Finset.nodup_toList _)).symm

def bunit (u : σ → (End M)ˣ) (hu : ∀ β, Over (L β) (u β).1) : (End M)ˣ where
  val := orderedBlockProd fun β => (u β).1
  inv := orderedBlockProd fun β => (u β)⁻¹.1
  val_inv := by simp only [orderedBlockProd_mul keep hu fun β => (hu β).inv, Units.mul_inv, orderedBlockProd_one]
  inv_val := by simp only [orderedBlockProd_mul keep (fun β => (hu β).inv) hu, Units.inv_mul, orderedBlockProd_one]
end Prod

end AbcFoundations.WittJets.AutomorphicFormDictionary

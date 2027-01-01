import Foundations.CopyMap
import UniversalDet.SeedPermit

/-! Transport the support levels, their internal power sets, and
sequence closure through elementary embeddings. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

theorem omega (e : Elementary (fun _ => False) Q R j)
    (q : ModelsZF Q) (r : R.IsTransitive) : j omegaZ = omegaZ :=
  Seed.omega_iff.mp (((Seed.omega_code (0 : Fin 1)).transfer e q.trans r
    (fun _ => omegaZ) (fun _ => q.omega_mem)).mp (Seed.omega_iff.mpr rfl))

theorem number (e : Elementary (fun _ => False) Q R j)
    (q : ModelsZF Q) (r : R.IsTransitive) (n : ℕ) : j (natZ n) = natZ n := by
  induction n with
  | zero =>
    have c : Expressible (fun _ (v : Fin 1 → Z) => ∀ a ∈ v 0, ¬ a = a) := by firstOrder
    have h := (c.transfer e q.trans r (fun _ => natZ 0) (fun _ => natZ_mem q 0)).mp
      (by intro a i; simp [natZ] at i)
    ext a
    exact ⟨fun i => (h _ i rfl).elim, fun i => by simp [natZ] at i⟩
  | succ n ih =>
    have c : Expressible (fun _ (v : Fin 2 → Z) =>
      (∀ a ∈ v 1, a = v 0 ∨ a ∈ v 0) ∧ v 0 ∈ v 1 ∧ ∀ a ∈ v 0, a ∈ v 1) := by firstOrder
    have h : (∀ a ∈ j (natZ (n+1)), a = j (natZ n) ∨ a ∈ j (natZ n)) ∧
        j (natZ n) ∈ j (natZ (n+1)) ∧ ∀ a ∈ j (natZ n), a ∈ j (natZ (n+1)) :=
      (c.transfer e q.trans r ![natZ n,natZ (n+1)]
        (by intro i; fin_cases i; exact natZ_mem q n; exact natZ_mem q (n+1))).mp
        (by simp [natZ_step,mem_insert_iff]; exact fun _ b => .inr b)
    rw [ih] at h
    ext a
    conv => rhs; rw [natZ_step,mem_insert_iff]
    exact ⟨h.1 _,fun p => p.elim (fun t => t.symm ▸ h.2.1) (h.2.2 _)⟩

theorem power (e : Elementary (fun _ => False) Q R j) (q : ModelsZF Q)
    (r : ModelsZF R) (i : I ∈ Q) : j (ambient Q I) = ambient R (j I) := by
  have a := q.power _ i
  have c : Expressible (fun W (v : Fin 2 → Z) => Poveda.PowerStep W (v 0) (v 1)) := by
    unfold Poveda.PowerStep; firstOrder
  exact (Poveda.power_iff r (e.maps a)).mp ((c.transfer e q.trans r.trans ![I,ambient Q I]
    (by intro n; fin_cases n; exact i; exact a)).mp ((Poveda.power_iff q a).mpr rfl))

theorem level (e : Elementary (fun _ => False) Q R j) (q : ModelsZF Q)
    (r : R.IsTransitive) (i : I ∈ Q) : Level omegaZ I ↔ Level omegaZ (j I) := by
  have t : Level omegaZ I ↔ Level (j omegaZ) (j I) :=
    (level_code (0 : Fin 2) 1).transfer e q.trans r ![omegaZ,I]
      (by intro n; fin_cases n; exact q.omega_mem; exact i)
  rwa [omega e q r] at t

theorem closed_iff : Lift.Closed Q I ↔ ∀ f ∈ Q, IsFunc omegaZ I f → f ∈ I := by
  constructor
  · intro h f a i
    obtain ⟨v,rfl⟩ := isFunc_iff_play.mp i
    exact h _ a (fun n => (v n).property)
  exact fun h _ a i => h _ a (play_isFunc fun n => ⟨_,i n⟩)

theorem closed (e : Elementary (fun _ => False) Q R j) (q : ModelsZF Q)
    (r : R.IsTransitive) (i : I ∈ Q) : Lift.Closed Q I ↔ Lift.Closed R (j I) := by
  have c : Expressible (fun W (v : Fin 2 → Z) => ∀ f ∈ W, IsFunc (v 0) (v 1) f → f ∈ v 1) :=
    by firstOrder
  have h : (∀ f ∈ Q, IsFunc omegaZ I f → f ∈ I) ↔
      ∀ f ∈ R, IsFunc (j omegaZ) (j I) f → f ∈ j I :=
    c.transfer e q.trans r ![omegaZ,I] (by intro n; fin_cases n; exact q.omega_mem; exact i)
  rwa [omega e q r,← closed_iff,← closed_iff] at h

theorem rich (e : Elementary (fun _ => False) Q R j) (q : ModelsZF Q)
    (r : R.IsTransitive) (i : I ∈ Q) : Lift.Rich Q I ↔ Lift.Rich R (j I) := by
  have c : Expressible (fun W (v : Fin 1 → Z) =>
    ∀ x ∈ v 0, ∀ y ∈ W, (∀ z ∈ y, z ∈ x) → y ∈ v 0) := by firstOrder
  have h := c.transfer e q.trans r (fun _ => I) (fun _ => i)
  exact ⟨fun u => ⟨(level e q r i).mp u.level,(closed e q r i).mp u.closed,
    fun _ a _ b s => h.mp (fun _ l _ m p => u.subsets _ l _ m (fun _ v => p _ v)) _ a _ b
      (fun _ z => s z)⟩,fun u => ⟨(level e q r i).mpr u.level,(closed e q r i).mpr u.closed,
    fun _ a _ b s => h.mpr (fun _ l _ m p => u.subsets _ l _ m (fun _ v => p _ v)) _ a _ b
      (fun _ z => s z)⟩⟩

end
end UniversalDet.Foundations.Copy

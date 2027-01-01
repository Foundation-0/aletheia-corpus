import Literature.Hull
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback

variable {j' : Z → Z}

namespace Hit
variable (h : Hit D N I U P G j' x)
include h

theorem omega : j' omegaZ = omegaZ :=
  Seed.omega_iff.mp (((Seed.omega_code (0 : Fin 1)).transfer h.elem h.zf.trans h.trans
    (fun _ => omegaZ) (fun _ => h.zf.omega_mem)).mp (Seed.omega_iff.mpr rfl))

theorem target : ModelsZF N := h.elem.zf_up h.zf h.trans (h.omega ▸ h.elem.maps h.zf.omega_mem)

theorem power (a : A ∈ D) : j' (powers D A) = powers N (j' A) := by
  have p : Expressible (fun W (v : Fin 2 → Z) =>
      ∀ B ∈ W, B ∈ v 0 ↔ ∀ x ∈ B, x ∈ v 1) := by firstOrder
  have d := h.zf.power _ a
  have q : ∀ B ∈ N, B ∈ j' (powers D A) ↔ ∀ x ∈ B, x ∈ j' A :=
    (p.transfer h.elem h.zf.trans h.trans ![powers D A,A]
      (by intro i; fin_cases i; exact d; exact a)).mp fun B b =>
      ⟨fun y _ t => (mem_powers.mp y).2 t,fun y => mem_powers.mpr ⟨b,fun i => y i⟩⟩
  ext B
  rw [mem_powers]
  constructor
  · intro e
    have k := h.trans _ (h.elem.maps d) e
    exact ⟨k,fun i => (q _ k).mp e i⟩
  exact fun e => (q _ e.1).mpr fun _ t => e.2 t

theorem count (a : A ∈ D) : j' (CountableIn D A) = CountableIn N (j' A) := by
  have p : Expressible (fun W (v : Fin 3 → Z) => ∀ B ∈ W,
    B ∈ v 0 ↔ B ∈ v 1 ∧ ((¬ ∃ z ∈ B, z = z) ∨ ∃ f ∈ W, IsFunc (v 2) B f ∧
      ∀ z ∈ B, ∃ i ∈ v 2, pair i z ∈ f)) := by firstOrder
  have d := countable_in h.zf a
  have q := (p.transfer h.elem h.zf.trans h.trans ![CountableIn D A,powers D A,omegaZ]
    (by intro i; fin_cases i; exact d; exact h.zf.power _ a; exact h.zf.omega_mem)).mp
      (by intro B _; change B ∈ CountableIn D A ↔ _; rw [CountableIn,mem_sep]; rfl)
  have eq (B) (b : B ∈ N) : B ∈ j' (CountableIn D A) ↔ B ∈ CountableIn N (j' A) := by
    have z := q B b
    change _ ↔ _ ∈ j' (powers D A) ∧ ((¬ ∃ z ∈ B, z = z) ∨ ∃ f ∈ N,
      IsFunc (j' omegaZ) B f ∧ ∀ z ∈ B, ∃ i ∈ j' omegaZ, pair i z ∈ f) at z
    rw [h.power a,h.omega] at z
    unfold CountableIn
    rw [mem_sep]
    exact z
  ext B
  exact ⟨fun y => (eq _ (h.trans _ (h.elem.maps d) y)).mp y,
    fun y => (eq _ (countable_parts y).1).mpr y⟩

end Hit

end Pullback

end
end UniversalDet.Literature

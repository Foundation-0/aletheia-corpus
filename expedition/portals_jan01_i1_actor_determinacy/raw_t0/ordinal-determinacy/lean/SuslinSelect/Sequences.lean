import SuslinSelect.Result
import Literature.Dense

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
/-- Sequences here test continuity only. Their limits and the
objects they act on must be in the transitive model. -/
def Soon (p : ℕ → Prop) := ∃ n, ∀ j ≥ n, p j

theorem Soon.all {p : ℕ → Prop} (h : ∀ i, p i) : Soon p := ⟨0,fun i _ => h i⟩

theorem Soon.both {p q : ℕ → Prop} (h : Soon p) (g : Soon q) :
    Soon (fun i => p i ∧ q i) := by
  obtain ⟨n,h⟩ := h
  obtain ⟨m,g⟩ := g
  exact ⟨max n m,fun i a => ⟨h _ ((le_max_left _ _).trans a),
    g _ ((le_max_right _ _).trans a)⟩⟩

theorem Soon.some {p : ℕ → Prop} (h : Soon p) : ∃ n, p n := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,h n le_rfl⟩

theorem Soon.map {p q : ℕ → Prop} (h : Soon p) (f : ∀ i, p i → q i) : Soon q := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,fun i a => f i (h i a)⟩

theorem Soon.finite {p : Z → ℕ → Prop} (a : n ∈ omegaZ) (h : ∀ i ∈ n, Soon (p i)) :
    Soon fun j => ∀ i ∈ n, p i j := by
  obtain ⟨m,rfl⟩ := omegaZ_cases a
  clear a
  induction m with
  | zero => exact Soon.all (by simp [natZ])
  | succ m ih =>
    rw [natZ_step] at h ⊢
    exact ((ih fun _ b => h _ (mem_insert_of_mem _ b)).both
      (h _ (mem_insert _ _))).map fun _ t _ b =>
        (mem_insert_iff.mp b).elim (fun e => e.symm ▸ t.2) (t.1 _)

def RealLim (f : ℕ → Z) (x : Z) :=
  ∀ i ∈ omegaZ, Soon fun j => i ∈ f j ↔ i ∈ x

def DataLim (f : ℕ → Z) (x : Z) :=
  ∀ i ∈ omegaZ, Soon fun j => ev (f j) i = ev x i

theorem RealLim.fixed (x : Z) : RealLim (fun _ => x) x :=
  fun _ _ => Soon.all fun _ => Iff.rfl

theorem RealLim.eq {f g : ℕ → Z} (b : x ∈ Cantor D) (c : y ∈ Cantor D)
    (l : RealLim f x) (r : RealLim g y) (e : Soon (fun i => f i = g i)) : x = y := by
  ext n
  by_cases a : n ∈ omegaZ
  · obtain ⟨i,h,p,q⟩ := (e.both ((l n a).both (r n a))).some
    rw [←p,←q,h]
  exact iff_of_false (fun h => a ((mem_powers.mp b).2 h)) (fun h => a ((mem_powers.mp c).2 h))

def Stable (D K : Z) (p : Z → Z → Z → Prop) :=
  ∀ {x y t : Z} {f g h : ℕ → Z}, x ∈ Cantor D → y ∈ Cantor D → t ∈ sequences D K →
    RealLim f x → RealLim g y → DataLim h t →
    Soon (fun i => f i ∈ Cantor D ∧ g i ∈ Cantor D ∧ h i ∈ sequences D K ∧
      p (f i) (g i) (h i)) → p x y t

theorem Closed.stable (c : Closed D K T) : Stable D K (At T) := by
  intro x y t f g h a b v l r u e
  refine c.limit _ a _ b _ v ?_
  intro n p
  have q := Soon.finite (p := fun i j =>
    (i ∈ f j ↔ i ∈ x) ∧ (i ∈ g j ↔ i ∈ y) ∧ ev (h j) i = ev t i) p
    (fun i z => (l _ ((isOrdinal_toZFSet Ordinal.omega0).mem_trans z p)).both
      ((r _ ((isOrdinal_toZFSet Ordinal.omega0).mem_trans z p)).both
      (u _ ((isOrdinal_toZFSet Ordinal.omega0).mem_trans z p))))
  obtain ⟨j,⟨d,k,s,w⟩,z⟩ := (e.both q).some
  exact ⟨_,d,_,k,_,s,w,fun _ i => (z _ i).1.symm,
    fun _ i => ⟨(z _ i).2.1.symm,(z _ i).2.2.symm⟩⟩

end
end VerificationMaster.SuslinSelect

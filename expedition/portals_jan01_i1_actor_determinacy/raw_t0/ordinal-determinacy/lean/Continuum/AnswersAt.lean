import Continuum.BoundByLink

/- Bound the actual decision table in a countable ground via a higher elementary map. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

variable {ι : Type} {n : ℕ} {ρ ν β κ : Ord}

open UniversalDet.Search.Code
variable {L : Language} {E : Expanded} {K : Z} {high : Bool}

variable {τ : Ord}

variable {F x p q r i I : Z}
local notation "Δ" => δ.toZFSet
local notation "src" => rankIn K b

open UniversalDet.Limit.Family
variable {φ : Recurrence.Rule} {σ : Stages.Series}

def At (φ : Recurrence.Rule) (M I A R : Z) :=
  ∃ z ∈ M, (∀ x ∈ z, ¬ x = x) ∧ ∃ y ∈ M, Recurrence.Value φ M z I y ∧
    ∃ k ∈ M, ∃ d ∈ M, ∃ u ∈ M, y = Stages.record A R k d u

theorem at_code (c : Recurrence.Code φ) (i a b : ι) :
    Expressible (fun W v => At φ W (v i) (v a) (v b)) := by
  unfold At
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · apply Recurrence.value_code c
  iterate 3 apply Expressible.bound
  apply Stages.record_code

theorem at_iff (w : Family.Process φ K σ) (h : Δ ∈ K) :
    At φ K Δ P R ↔ P = (σ δ).P ∧ R = (σ δ).R := by
  constructor
  · rintro ⟨z,_,k,y,hy,hv,a,_,d,_,u,_,eq⟩
    have ez : z = ∅ := ZFSet.ext fun x => iff_of_false (fun hx => k x hx rfl) (notMem_empty x)
    subst z
    have ex := (Recurrence.value_iff w.code w.model w.model.empty (isOrdinal_toZFSet _) h hy).mp hv
    obtain ⟨e,f,_⟩ := Stages.record_inj (eq.symm.trans (ex.trans (w.record δ h)))
    exact ⟨e,f⟩
  rintro ⟨rfl,rfl⟩
  obtain ⟨_,_,k,d,u⟩ := w.fields h
  have z := w.model.empty
  exact ⟨_,z,fun _ hx => (notMem_empty _ hx).elim,_,w.inside h,
    (Recurrence.value_iff w.code w.model z (isOrdinal_toZFSet _) h (w.inside h)).mpr
      (w.record δ h).symm,_,k,_,d,_,u,rfl⟩

theorem sends_order (w : Family.Process φ K σ)
    (l : Seed.Link K src (rankIn K d) δ jmp j)
    (p : (σ δ).P ∈ src) (r : (σ δ).R ∈ src) :
    j (σ δ).P = (σ jmp).P ∧ j (σ δ).R = (σ jmp).R := by
  have e := l.critical.high
  have k := (rankIn_iff.mp e).1
  have y := (rankIn_iff.mp l.high).1
  have u : InModel src ![Δ,(σ δ).P,(σ δ).R] := by
    intro i; fin_cases i; exact e; exact p; exact r
  have c := at_code w.code (0 : Fin 3) 1 2
  have s := l.critical.source.trans
  have t := w.model.trans
  have h : At φ K (j Δ) (j (σ δ).P) (j (σ δ).R) :=
    (c.transfer (combined l) s t _ u).mp ((c.transfer l.leftCut s t _ u).mpr
      ((at_iff w k).mpr ⟨rfl,rfl⟩))
  rw [l.height] at h
  exact (at_iff w y).mp h

def Safe (K : Z) (σ : Stages.Series) (δ : Ord) :=
  ∀ X ∈ rankIn K δ, ∀ F ∈ K, Answers F X δ.toZFSet (σ δ).P (σ δ).R →
    Bounded F X δ.toZFSet (σ δ).P

theorem safe_at (w : Family.System φ K σ) (v : InnerWorld W K)
    (t : CriticalLinks K.rank K (HighCut W) δ) : Safe K σ δ := by
  intro X x F f a
  have r := v.cut t.2.1
  obtain ⟨o,h,_⟩ := w.fields r.mem
  have m := v.model
  have i := Width.max_mem (m.rankOrdinal o) (Width.max_mem (m.rankOrdinal h) (m.rankOrdinal f))
  obtain ⟨b,k,c,d,dc,y,z,_,bb,cc,_,j,l⟩ := t.2.2 _ ((points m).mpr i)
  simp only [max_lt_iff] at k
  have p := rankIn_iff.mpr ⟨o,k.1⟩
  have s := rankIn_iff.mpr ⟨h,k.2.1⟩
  have u := (v.cut cc).mem
  refine bound_by_link l (v.cut bb).mem y t.2.1.2.1 p s (rankIn_iff.mpr ⟨f,k.2.2⟩)
    x (w.low _ r) (w.basic _ r.mem).base.refl ?_ a
  obtain ⟨e,g⟩ := sends_order w.toProcess l p s
  rw [e,g]
  exact prefix_project (w.nested _ _ (dc.trans y) u).proj (laws (w.basic _ u).base)

end
end CanonicalContinuum.Reuse

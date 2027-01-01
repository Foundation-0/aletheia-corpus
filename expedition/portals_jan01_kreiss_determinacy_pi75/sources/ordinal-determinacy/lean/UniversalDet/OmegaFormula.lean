import UniversalDet.OmegaBasic
import UniversalDet.SeedPermit

/-!
# First-order tests for clubs and their traces

The least nonzero limit ordinal is picked out below the supplied
cardinal. This leaves the cardinal as the only parameter.
-/
namespace UniversalDet.Omega
noncomputable section
open ZFSet Limit
variable {W C S : Z} {κ α : Ord} {ι : Type}

def Unbounded (K C : Z) : Prop := ∀ x ∈ K, ∃ y ∈ K, x ∈ y ∧ y ∈ C

def Closed (K C : Z) : Prop :=
  (∀ x ∈ C, x ∈ K) ∧ Unbounded K C ∧
    ∀ a ∈ K, NoLast a → Unbounded a C → a ∈ C

def Count (W ω a : Z) : Prop :=
  NoLast a ∧ ∃ f ∈ W, IsFunc ω a f ∧
    ∀ x ∈ a, ∃ n ∈ ω, ∃ y ∈ a, pair n y ∈ f ∧ x ∈ y

def Good (W ω K S C : Z) : Prop :=
  Closed K C ∧ ∀ a ∈ K, a ∈ C → Count W ω a → a ∈ S

def Test (W K S : Z) : Prop :=
  ∃ ω ∈ K, Seed.Omega ω ∧ ∃ C ∈ W, Good W ω K S C

theorem unbounded_iff : Unbounded κ.toZFSet C ↔
    ∀ β < κ, ∃ α < κ, β < α ∧ α.toZFSet ∈ C := by
  constructor
  · intro h β hβ
    obtain ⟨y,hy,xy,c⟩ := h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ)
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
    exact ⟨a,ha,Ordinal.toZFSet_mem_toZFSet_iff.mp xy,c⟩
  · intro h x hx
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨a,ha,l,c⟩ := h i hi
    exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr ha,Ordinal.toZFSet_mem_toZFSet_iff.mpr l,c⟩

theorem closed_iff (hc : C ∈ W) : Closed κ.toZFSet C ↔ Club W κ C := by
  constructor
  · rintro ⟨s,u,h⟩
    exact ⟨hc,fun _ k => s _ k,unbounded_iff.mp u,fun a ha l k =>
      h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha) ((noLast_iff a).mpr l)
        (unbounded_iff.mpr k)⟩
  · intro h
    refine ⟨fun _ k => h.sub k,unbounded_iff.mpr h.unbounded,?_⟩
    intro x hx l k
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact h.closed _ ha ((noLast_iff a).mp l) (unbounded_iff.mp k)

theorem count_iff : Count W omegaZ α.toZFSet ↔ CofOmega W α :=
  and_congr (noLast_iff _) Iff.rfl

theorem good_iff (hc : C ∈ W) : Good W omegaZ κ.toZFSet S C ↔
    Club W κ C ∧ ∀ α < κ, α.toZFSet ∈ C → CofOmega W α → α.toZFSet ∈ S := by
  apply and_congr (closed_iff hc)
  constructor
  · intro h a ha c k
    exact h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha) c (count_iff.mpr k)
  · intro h x hx c k
    obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact h a ha c (count_iff.mp k)

theorem test_iff (b : Big W κ) : Test W κ.toZFSet S ↔ Trace W κ S := by
  constructor
  · rintro ⟨ω,_,hw,C,hc,k⟩
    obtain rfl := Seed.omega_iff.mp hw
    exact ⟨C,(good_iff hc).mp k⟩
  · rintro ⟨C,c,k⟩
    exact ⟨omegaZ,Ordinal.toZFSet_mem_toZFSet_iff.mpr b.uncountable,Seed.omega_iff.mpr rfl,
      C,c.mem,(good_iff c.mem).mpr ⟨c,k⟩⟩

theorem closed_code (k c : ι) : Expressible (fun _ v => Closed (v k) (v c)) := by
  unfold Closed NoLast Unbounded
  firstOrder

theorem count_code (ω a : ι) : Expressible (fun W v => Count W (v ω) (v a)) := by
  unfold Count NoLast
  firstOrder

theorem good_code (ω k s c : ι) :
    Expressible (fun W v => Good W (v ω) (v k) (v s) (v c)) := by
  unfold Good
  apply Expressible.conj (closed_code _ _)
  apply Expressible.boundedAll
  apply Expressible.impl (Expressible.member _ _)
  exact Expressible.impl (count_code _ _) (Expressible.member _ _)

theorem test_code (k s : ι) : Expressible (fun W v => Test W (v k) (v s)) := by
  unfold Test
  apply Expressible.bounded
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bound
  apply good_code

end
end UniversalDet.Omega

import Foundations.Controller

/-! The least legal auxiliary move at a state is a function in the
extension, even when the enumeration is new and repeats symbols. -/
namespace UniversalDet.Foundations.Machine
noncomputable section
open ZFSet Search.Code
variable {M B U L : Z}

def pack (b : Letter B) (u : Letter U) : Letter (prod B U) :=
  ⟨pair b.val u.val,pair_mem_prod.mpr ⟨b.property,u.property⟩⟩

def Early (U L f b i u : Z) :=
  pair i u ∈ f ∧ pair b u ∈ L ∧
    ∀ j ∈ i, ∀ a ∈ U, pair j a ∈ f → pair b a ∉ L

def Least (L : Z) (u : Play (Letter U)) (e : Letter B → ℕ) :=
  ∀ b, pair b.val (u (e b)).val ∈ L ∧ ∀ i, pair b.val (u i).val ∈ L → e b ≤ i

theorem least_exists (u : Play (Letter U)) (onto : Function.Surjective u)
    (tot : ∀ b : Letter B, ∃ v : Letter U, pair b.val v.val ∈ L) :
    ∃ e : Letter B → ℕ, Least L u e := by
  classical
  have ex (b : Letter B) : ∃ i, pair b.val (u i).val ∈ L := by
    obtain ⟨v,h⟩ := tot b
    obtain ⟨i,rfl⟩ := onto v
    exact ⟨i,h⟩
  exact ⟨fun b => Nat.find (ex b),fun b =>
    ⟨Nat.find_spec (ex b),fun _ h => Nat.find_min' (ex b) h⟩⟩

variable {u : Play (Letter U)} {e : Letter B → ℕ}

theorem early_iff (h : Least L u e) (b : Letter B) (i : ℕ) (v : Z) :
    Early U L (playZ u) b.val (natZ i) v ↔ e b = i ∧ (u i).val = v := by
  constructor
  · rintro ⟨k,d,t⟩
    obtain rfl := (at_nat u i).mp k
    exact ⟨le_antisymm ((h b).2 i d) (le_of_not_gt fun lt =>
      t _ (natZ_lt.mpr lt) _ (u (e b)).property ((at_nat u _).mpr rfl) (h b).1),rfl⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨(at_nat u _).mpr rfl,(h b).1,?_⟩
    intro j hj a _ k d
    obtain ⟨n,lt,rfl⟩ := natZ_cases hj
    obtain rfl := (at_nat u n).mp k
    exact lt.not_ge ((h b).2 n d)

def chosen (u : Play (Letter U)) (e : Letter B → ℕ) (b : Letter B) :=
  pack b (u (e b))

theorem chosen_mem (m : ModelsZF M) (hb : B ∈ M) (hu : U ∈ M) (hl : L ∈ M)
    (hf : playZ u ∈ M) (h : Least L u e) : letterZ (chosen u e) ∈ M := by
  let Q := fun (_ : Z) (v : Option (Fin 6) → Z) =>
    ∃ b ∈ v (some 0), ∃ q ∈ v (some 1), v none = pair b q ∧ ∃ i ∈ v (some 2),
      ∃ a ∈ v (some 3), q = pair b a ∧ Early (v (some 3)) (v (some 4)) (v (some 5)) b i a
  have code : Expressible Q := by unfold Q Early; firstOrder
  let v := ![B,prod B U,omegaZ,U,L,playZ u]
  have eq : letterZ (chosen u e) = (prod B (prod B U)).sep fun z => Q M (bindVar z v) := by
    ext z
    rw [mem_sep]
    constructor
    · intro hz
      obtain ⟨b,rfl⟩ := mem_range.mp hz
      have hq := (chosen u e b).property
      exact ⟨pair_mem_prod.mpr ⟨b.property,hq⟩,_,b.property,_,hq,rfl,_,natZ_in_omega (e b),
        _,(u (e b)).property,rfl,(early_iff h b _ _).mpr ⟨rfl,rfl⟩⟩
    · rintro ⟨_,b,hb',q,_,rfl,i,hi,y,_,rfl,k⟩
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      let a : Letter B := ⟨b,hb'⟩
      obtain ⟨hn,rfl⟩ := (early_iff h a n _).mp k
      exact (letterZ_at (chosen u e) a _).mpr (by rw [← hn]; rfl)
  rw [eq]
  exact code.sep m (m.product hb (m.product hb hu)) v (by
    intro i; fin_cases i
    exact hb
    exact m.product hb hu
    exact m.omega_mem
    exact hu
    exact hl
    exact hf)

end
end UniversalDet.Foundations.Machine

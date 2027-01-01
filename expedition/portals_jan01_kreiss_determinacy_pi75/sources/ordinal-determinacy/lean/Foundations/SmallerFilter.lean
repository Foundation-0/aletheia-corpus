import Foundations.Projection

/-! A large section contains the trace on itself of every earlier
club filter. Smaller canonical alphabets are obtained by Separation. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Projection
variable {M d e : Z} {η γ : Ord}

theorem sets_sub (h : d ⊆ e) : sets M d ⊆ sets M e := by
  intro x k
  obtain ⟨⟨u,a⟩,b⟩ := mem_sets.mp k
  exact mem_sets.mpr ⟨⟨fun _ t => h (u t),a⟩,b⟩

theorem small_sets (m : ModelsZF M) (he : e ∈ M)
    (hd : d ∈ component M e) (s : d ⊆ e) : sets M d ∈ component M e := by
  have c : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∀ x ∈ v none, x ∈ v (some 0)) := by firstOrder
  have eq : sets M d = (sets M e).sep (fun b => ∀ x ∈ b, x ∈ d) := by
    ext b
    exact ⟨fun k => mem_sep.mpr ⟨sets_sub s k,fun _ t => (mem_sets.mp k).1.1 t⟩,
      fun k => mem_sets.mpr ⟨⟨fun {_} => (mem_sep.mp k).2 _,
        (mem_sets.mp (mem_sep.mp k).1).1.2⟩,(mem_sets.mp (mem_sep.mp k).1).2⟩⟩
  rw [eq]
  exact c.sep (component_zf m he) (component_sets m he) (fun _ => d) (fun _ => hd)

def ClosedLetters (M e : Z) :=
  ∀ x : ℕ → Z, (∀ n, x n ∈ sets M e) → seqZ x ∈ M → seqZ x ∈ component M e

theorem small_space (m : ModelsZF M) (he : e ∈ M) (hd : d ∈ component M e)
    (s : d ⊆ e) (old : ClosedLetters M e) :
    CountableIn M (sets M d) ∈ component M e := by
  have t := component_zf m he
  have h := small_sets m he hd s
  have eq := local_countable t (component_sub M e)
    (fun p => old (fun n => (p n).val) (fun n => sets_sub s (p n).property)) h
  rw [eq]
  exact countable_in t h

theorem small_filter (m : ModelsZFC M) (high : Companion.Abundant M)
    (he : γ.toZFSet ∈ M) (hd : d ∈ component M γ.toZFSet)
    (s : d ⊆ γ.toZFSet) (old : ClosedLetters M γ.toZFSet) :
    filter M d ∩ component M γ.toZFSet ∈ component M γ.toZFSet := by
  let e := γ.toZFSet
  let V := component M e
  let X := sets M d
  let U := sets M e
  let T := CountableIn M U
  let W := CountableIn M X
  let B := filter M e ∩ V
  have t := component_zf m.1 he
  have sub : V ⊆ M := component_sub _ _
  have hx : X ∈ V := small_sets m.1 he hd s
  have hu : U ∈ V := component_sets m.1 he
  have ht : T ∈ V := small_space m.1 he (component_ordinal m.1 he he) (fun _ h => h) old
  have hw : W ∈ V := small_space m.1 he hd s old
  have hb : B ∈ V := filter_trace m.1 he old
  have c : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ L ∈ v (some 2), Projection.Rule (v (some 0)) (v (some 1)) (v none) L) := by
    apply Expressible.bounded
    apply rule_code
  have eq : filter M d ∩ V = (W.powerset ∩ V).sep
      (fun A => ∃ L ∈ B, Projection.Rule T X A L) := by
    ext A
    rw [mem_inter,mem_filter,mem_sep,mem_inter,mem_powerset]
    constructor
    · rintro ⟨⟨⟨k,hm⟩,l⟩,a⟩
      have y := (Projection.club m high (sub hx) (sub hu) (sets_sub s) hm k).mp l
      have z := pull_mem t ht hx a
      exact ⟨⟨k,a⟩,_,mem_inter.mpr ⟨mem_filter.mpr ⟨⟨sep_subset,sub z⟩,y⟩,z⟩,rule_iff.mpr rfl⟩
    rintro ⟨⟨k,a⟩,L,h,r⟩
    obtain rfl := rule_iff.mp r
    exact ⟨⟨⟨k,sub a⟩,(Projection.club m high (sub hx) (sub hu) (sets_sub s) (sub a) k).mpr
      (mem_filter.mp (mem_inter.mp h).1).2⟩,a⟩
  rw [eq]
  exact c.sep t (t.power _ hw) ![T,X,B] (by intro i; fin_cases i; exact ht; exact hx; exact hb)

end
end UniversalDet.Foundations.Berkeley

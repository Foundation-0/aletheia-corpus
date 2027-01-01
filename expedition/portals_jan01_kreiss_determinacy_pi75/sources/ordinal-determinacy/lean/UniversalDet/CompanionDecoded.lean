import UniversalDet.CompanionGraph

/-! The two decoding relations are first-order in W. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration
variable {W X Y H B : Z}

def extractIn (X H : Z) := Reads omegaZ (rounds .first) (prod X H) X H
def extractOut (X Y H : Z) :=
  Writes omegaZ (rounds .second) (prod X H) X H (prod omegaZ Y)

set_option maxHeartbeats 800000 in
theorem extractIn_mem (m : ModelsZF W) (hb : B ∈ W) (hx : X ∈ W) (hh : H ∈ W)
    {s : Script B (prod X H)} (hs : scriptZ s ∈ W) (i : Seat)
    {t : Strategy (Letter (prod X H))} (ht : strategyZ t ∈ W) :
    extracted W X i t s (extractIn X H) ∈ W := by
  have h := m.product hx hh
  let v := ![omegaZ,rounds .first,prod X H,X,H,sequences W (prod X H),runGraph W i t s,
    sequences W B,sequences W X]
  let C := fun (_ : Z) (a : Option (Fin 9) → Z) =>
    ∃ b ∈ a (some 7), ∃ x ∈ a (some 8), a none = pair b x ∧
      ∃ z ∈ a (some 5), pair b z ∈ a (some 6) ∧
        Reads (a (some 0)) (a (some 1)) (a (some 2)) (a (some 3)) (a (some 4)) z x
  have code : Expressible C := by unfold C Reads InputAt; firstOrder
  have eq : extracted W X i t s (extractIn X H) =
      (prod (sequences W B) (sequences W X)).sep fun e => C W (bindVar e v) := by
    ext e
    rw [extracted,mem_pairSep,mem_sep]
    constructor
    · rintro ⟨b,u,x,p,rfl,k⟩
      exact ⟨pair_mem_prod.mpr ⟨u,p⟩,b,u,x,p,rfl,k⟩
    exact fun k => k.2
  rw [eq]
  exact code.sep m (m.product (sequences_in m hb) (sequences_in m hx)) v (by
    intro j
    fin_cases j
    · exact m.omega_mem
    · exact rounds_mem m _
    · exact h
    · exact hx
    · exact hh
    · exact sequences_in m h
    · exact runs_mem m hb h hs i ht
    · exact sequences_in m hb
    · exact sequences_in m hx)

set_option maxHeartbeats 800000 in
theorem extractOut_mem (m : ModelsZF W) (hb : B ∈ W) (hx : X ∈ W)
    (hy : Y ∈ W) (hh : H ∈ W)
    {s : Script B (prod X H)} (hs : scriptZ s ∈ W) (i : Seat)
    {t : Strategy (Letter (prod X H))} (ht : strategyZ t ∈ W) :
    extracted W Y i t s (extractOut X Y H) ∈ W := by
  have h := m.product hx hh
  let v := ![omegaZ,rounds .second,prod X H,X,H,sequences W (prod X H),runGraph W i t s,
    sequences W B,sequences W Y,prod omegaZ Y]
  let C := fun (_ : Z) (a : Option (Fin 10) → Z) =>
    ∃ b ∈ a (some 7), ∃ y ∈ a (some 8), a none = pair b y ∧
      ∃ z ∈ a (some 5), pair b z ∈ a (some 6) ∧
        Writes (a (some 0)) (a (some 1)) (a (some 2)) (a (some 3)) (a (some 4))
          (a (some 9)) z y
  have code : Expressible C := by unfold C Writes Posted; firstOrder
  have eq : extracted W Y i t s (extractOut X Y H) =
      (prod (sequences W B) (sequences W Y)).sep fun e => C W (bindVar e v) := by
    ext e
    rw [extracted,mem_pairSep,mem_sep]
    constructor
    · rintro ⟨b,u,y,p,rfl,k⟩
      exact ⟨pair_mem_prod.mpr ⟨u,p⟩,b,u,y,p,rfl,k⟩
    exact fun k => k.2
  rw [eq]
  exact code.sep m (m.product (sequences_in m hb) (sequences_in m hy)) v (by
    intro j
    fin_cases j
    · exact m.omega_mem
    · exact rounds_mem m _
    · exact h
    · exact hx
    · exact hh
    · exact sequences_in m h
    · exact runs_mem m hb h hs i ht
    · exact sequences_in m hb
    · exact sequences_in m hy
    · exact m.product m.omega_mem hy)

end
end UniversalDet.Companion

import UniversalDet.CompanionWadge

/-! A continuous map gives the second player a strategy. At a finite
history it announces each coordinate below the current length which
is determined by the input so far. The resulting partial graph is a
finite subset of an output graph. Thus it belongs even to D. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small
variable {D W X Y H F : Z}

def Stable (w R T X H U V F p e : Z) :=
  (∃ x ∈ U, ∃ y ∈ V, pair x y ∈ F ∧ Reads w R T X H p x) ∧
  (∀ x ∈ U, ∀ y ∈ V, pair x y ∈ F → Reads w R T X H p x → e ∈ y)

def Declared (w R T X Y H U V F n p e : Z) :=
  (∃ i ∈ n, ∃ b ∈ Y, e = pair i b) ∧ Stable w R T X H U V F p e

def partialGraph (W X Y H F p : Z) (k : ℕ) :=
  (prod omegaZ Y).sep (Declared omegaZ (rounds .first) (prod X H) X Y H
    (sequences W X) (sequences W Y) F (natZ k) p)

theorem partial_finite (W X Y H F p : Z) (k : ℕ) :
    Collapse.finite (partialGraph W X Y H F p k) := by
  classical
  let P := partialGraph W X Y H F p k
  by_cases h : ∃ x ∈ P, True
  · obtain ⟨e,he,_⟩ := h
    obtain ⟨u,hu,y,hv,r,s⟩ := (mem_sep.mp he).2.2.1
    obtain ⟨t,_,rfl⟩ := as_play hv
    let l := List.ofFn (fun i : Fin k => pair (natZ i.val) (t i.val).val)
    refine ⟨l.filter (fun e => decide (e ∈ P)),?_⟩
    intro z
    rw [List.mem_filter,decide_eq_true_eq]
    refine ⟨fun hz => ⟨?_,hz⟩,fun hz => hz.2⟩
    obtain ⟨i,hi,b,_,rfl⟩ := (mem_sep.mp hz).2.1
    obtain ⟨j,lt,rfl⟩ := natZ_cases hi
    have eq := (at_nat t j).mp ((mem_sep.mp hz).2.2.2 _ hu _ hv r s)
    rw [← eq]
    exact List.mem_ofFn.mpr ⟨⟨j,lt⟩,rfl⟩
  exact ⟨[],fun z => ⟨fun hz => (h ⟨z,hz,trivial⟩).elim,fun hz => by simp at hz⟩⟩

theorem partial_old (d : ModelsZF D) (hy : Y ∈ D) (W X H F p : Z) (k : ℕ) :
    partialGraph W X Y H F p k ∈ packets D Y := by
  exact mem_inter.mpr ⟨mem_powerset.mpr sep_subset,
    Forcing.finite_mem d (partial_finite W X Y H F p k)
      (fun _ e => d.trans _ (d.product d.omega_mem hy) (sep_subset e))⟩

def announce (d : ModelsZF D) (hy : Y ∈ D) (W F : Z) (a : Letter X) :
    Strategy (Letter (prod X (packets D Y))) :=
  fun l => move a ⟨_,partial_old d hy W X (packets D Y) F (posZ l) l.length⟩

def Reports (w R T X Y H U V F J a p u : Z) :=
  ∃ n ∈ w, IsFunc n T p ∧ ∃ b ∈ H, u = pair a b ∧
    ∀ e ∈ J, e ∈ b ↔ Declared w R T X Y H U V F n p e

theorem reports_iff (d : ModelsZF D) (hy : Y ∈ D) (W F : Z) (a : Letter X)
    (l : List (Letter (prod X (packets D Y)))) (u : Z) :
    Reports omegaZ (rounds .first) (prod X (packets D Y)) X Y (packets D Y)
      (sequences W X) (sequences W Y) F (prod omegaZ Y) a.val (posZ l) u ↔
      (announce d hy W F a l).val = u := by
  constructor
  · rintro ⟨n,hn,f,b,hb,rfl,p⟩
    obtain ⟨k,rfl⟩ := omegaZ_cases hn
    obtain ⟨r,len,eq⟩ := posZ_onto f
    obtain rfl := posZ_injective eq
    have h : partialGraph W X Y (packets D Y) F (posZ r) r.length = b := by
      rw [len]
      ext z
      rw [partialGraph,mem_sep]
      exact ⟨fun j => (p _ j.1).mpr j.2,fun hz =>
        let t := mem_powerset.mp (mem_inter.mp hb).1 hz
        ⟨t,(p _ t).mp hz⟩⟩
    exact congrArg (pair a.val) h
  rintro rfl
  refine ⟨_,natZ_in_omega _,posZ_isFunc l,_,partial_old d hy W X (packets D Y) F
    (posZ l) l.length,rfl,?_⟩
  intro e he
  exact mem_sep.trans (and_iff_right he)

end
end UniversalDet.Companion

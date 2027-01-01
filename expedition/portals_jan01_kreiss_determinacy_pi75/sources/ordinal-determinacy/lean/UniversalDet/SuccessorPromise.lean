import UniversalDet.SuccessorReads

/-!
# One condition forcing the needed assertions about a club

The domain of countable subsets is a checked parameter. Only closure
into the given set A, not closure into the particular club, is used.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration
variable {M P R t g X Y C A n : Z}

def Promise (M w Y C A : Z) :=
  (∀ a ∈ C, a ∈ Y) ∧
  (∀ a ∈ Y, ∃ b ∈ C, ∀ x ∈ a, x ∈ b) ∧
  ∀ f ∈ M, IsFunc w C f →
    (∀ i ∈ w, ∀ j ∈ w, Succ i j → ∀ a ∈ C, ∀ b ∈ C,
      pair i a ∈ f → pair j b ∈ f → ∀ x ∈ a, x ∈ b) →
    ∃ u ∈ A, ∀ x ∈ M, x ∈ u ↔ ∃ i ∈ w, ∃ a ∈ C, pair i a ∈ f ∧ x ∈ a

theorem Promise.of_club (h : ClosedUnbounded M X C) (k : C ⊆ A) :
    Promise M omegaZ (CountableIn M X) C A := by
  refine ⟨fun _ ha => h.domain ha,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,e⟩ := h.cofinal _ ha
    exact ⟨b,hb,fun _ hz => e hz⟩
  intro f hf fn step
  obtain ⟨w,rfl⟩ := isFunc_iff_play.mp fn
  have cl := h.closed (fun n => (w n).val) hf (fun n => (w n).property)
    (fun n _ hx => step _ (natZ_in_omega n) _ (natZ_in_omega (n+1)) ((succ_iff n _).mpr rfl)
      _ (w n).property _ (w (n+1)).property ((at_nat _ _).mpr rfl) ((at_nat _ _).mpr rfl) _ hx)
  refine ⟨_,k cl,?_⟩
  intro x _
  rw [mem_sUnion]
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨i,rfl⟩ := mem_range.mp ha
    exact ⟨_,natZ_in_omega i,_,(w i).property,(at_nat _ _).mpr rfl,e⟩
  rintro ⟨i,hi,a,_,e,l⟩
  obtain ⟨r,rfl⟩ := omegaZ_cases hi
  obtain rfl := (at_nat _ _).mp e
  exact ⟨_,mem_range.mpr ⟨r,rfl⟩,l⟩

theorem Promise.close (h : Promise M omegaZ Y C A) (m : ModelsZF M) (ha : A ∈ M)
    (hc : C ∈ M) (f : Play (Letter C)) (hf : playZ f ∈ M)
    (step : ∀ i, (f i).val ⊆ (f (i+1)).val) :
    ⋃₀ (ZFSet.range fun i => (f i).val) ∈ A := by
  have increase : ∀ i ∈ omegaZ, ∀ j ∈ omegaZ, Succ i j → ∀ a ∈ C, ∀ b ∈ C,
      pair i a ∈ playZ f → pair j b ∈ playZ f → ∀ x ∈ a, x ∈ b := by
    intro i hi j _ e a _ b _ l k x hx
    obtain ⟨r,rfl⟩ := omegaZ_cases hi
    obtain rfl := (succ_iff _ _).mp e
    obtain rfl := (at_nat _ _).mp l
    obtain rfl := (at_nat _ _).mp k
    exact step r hx
  obtain ⟨u,hu,eq⟩ := h.2.2 _ hf (play_isFunc f) increase
  have same : ⋃₀ (ZFSet.range fun i => (f i).val) = u := by
    ext x
    rw [mem_sUnion]
    constructor
    · rintro ⟨z,hz,l⟩
      obtain ⟨i,rfl⟩ := mem_range.mp hz
      exact (eq _ (m.trans _ (m.trans _ hc (f i).property) l)).mpr
        ⟨_,natZ_in_omega i,_,(f i).property,(at_nat _ _).mpr rfl,l⟩
    intro hx
    obtain ⟨i,hi,y,_,e,l⟩ := (eq _ (m.trans _ (m.trans _ ha hu) hx)).mp hx
    obtain ⟨r,rfl⟩ := omegaZ_cases hi
    obtain rfl := (at_nat _ _).mp e
    exact ⟨_,mem_range.mpr ⟨r,rfl⟩,l⟩
  exact same ▸ hu

theorem promise_decided (b : Base M P R) (ht : IsTop P R t) (gen : Generic M P R g)
    (hn : n ∈ M) (hy : Y ∈ M) (ha : A ∈ M)
    (h : Promise (extension M g) omegaZ Y (val g n) A) :
    ∃ p ∈ g, ∀ k, Generic M P R k → p ∈ k →
      Promise (extension M k) omegaZ Y (val k n) A := by
  have code : Expressible (fun W (v : Fin 4 → Z) =>
      Promise W (v 0) (v 1) (v 2) (v 3)) := by
    unfold Promise Succ
    firstOrder
  obtain ⟨φ,eq⟩ := code
  let v := ![check t omegaZ,check t Y,n,check t A]
  have hv : InModel M v := by
    intro i; fin_cases i
    · exact check_mem b.model (b.point ht.1) b.model.omega_mem
    · exact check_mem b.model (b.point ht.1) hy
    · exact hn
    · exact check_mem b.model (b.point ht.1) ha
  have equiv (k) (gk : Generic M P R k) :
      Holds (extension M k) φ (val k ∘ v) ↔ Promise (extension M k) omegaZ Y (val k n) A := by
    have hm : InModel (extension M k) (val k ∘ v) :=
      fun i => (eval_extension _ _ _).mpr ⟨_,hv i,rfl⟩
    refine (eq _ (b.zf gk).trans (fun _ => False) _ hm).trans ?_
    change Promise _ (val k (check t omegaZ)) (val k (check t Y)) (val k n)
      (val k (check t A)) ↔ _
    rw [val_check (ht.member gk),val_check (ht.member gk),val_check (ht.member gk)]
  obtain ⟨p,hp,f⟩ := (b.truth gen _ _ hv).mp ((equiv _ gen).mpr h)
  exact ⟨p,hp,fun k gk l => (equiv k gk).mp (b.sound gk l _ _ hv f)⟩

end
end UniversalDet.Successor

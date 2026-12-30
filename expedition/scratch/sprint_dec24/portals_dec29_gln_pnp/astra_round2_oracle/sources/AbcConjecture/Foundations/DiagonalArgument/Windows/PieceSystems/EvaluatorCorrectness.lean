module

public import AbcConjecture.Foundations.DiagonalArgument.Windows.Evaluator

@[expose] public section

namespace AbcFoundations.Diagonal.Wins
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a n kb : ℕ} {𝓜 : WordOperationMenu l} (e : ∀ k, 𝓜.Ar k ↪ Fin (a + 1)) (cd : 𝓜.Kd → Fin kb → F)

lemma site_zero {cd : 𝓜.Kd → Fin kb → F} (h0 : ∀ k, cd k ≠ 0) (sh : Fin (a + 1) × Fin l → F)
    (u : Fin (a + 1) → BitWord l) : site e cd 0 sh u = 1 :=
  prod_eq_one fun k _ => ite_eq_right (h0 k).symm

lemma site_at (Λ : Type) (f : (Λ → BitWord l) → WeightRing) :
    ∃ (oh : Fin kb → F) (sh : Fin (a + 1) × Fin l → F) (an : Fin (a + 1) → Option Λ),
      cd.Injective → 𝓜.At Λ f → ∀ w, f w = site e cd oh sh fun r => (an r).elim 0 w := by
  by_cases h : 𝓜.At Λ f
  swap
  · exact ⟨0, 0, fun _ => none, fun _ h' => absurd h' h⟩
  obtain ⟨k, arg, sh, h⟩ := h
  refine ⟨cd k, fun p => Function.extend (e k) sh 0 p.1 p.2, Function.extend (e k) arg fun _ => none,
    fun hc _ w => ?_⟩
  rw [site, Fintype.prod_eq_single k fun k' hk => ite_eq_right fun q => hk (hc q).symm, ite_eq_left rfl, h]
  simp only [(e k).injective.extend_apply]

def operationKindCode {Λ : Type} (f : (Λ → BitWord l) → WeightRing) : Fin kb → F := (site_at e cd Λ f).choose
def operationShifts {Λ : Type} (f : (Λ → BitWord l) → WeightRing) : Fin (a + 1) × Fin l → F := (site_at e cd Λ f).choose_spec.choose
def oan {Λ : Type} (f : (Λ → BitWord l) → WeightRing) : Fin (a + 1) → Option Λ :=
  (site_at e cd Λ f).choose_spec.choose_spec.choose
lemma op_eq_site {Λ : Type} {f : (Λ → BitWord l) → WeightRing} (hc : cd.Injective) (h : 𝓜.At Λ f) (w : Λ → BitWord l) :
    f w = site e cd (operationKindCode e cd f) (operationShifts e cd f) fun r => (oan e cd f r).elim 0 w :=
  (site_at e cd Λ f).choose_spec.choose_spec.choose_spec hc h w

variable {Λ C T : Type} (st : Λ → Option (Option T)) (op : C → (Λ → BitWord l) → WeightRing)

def itg : C ⊕ Λ → Option T := Sum.elim (fun _ => none) fun i => (st i).join
def act (b : Bool) (j : C ⊕ Λ) : Prop := cond b (itg st j ≠ none) (j.elim (op · ≠ 1) (st · ≠ none))
def inm (j : C ⊕ Λ) (r : Fin (a + 1)) : Option Λ :=
  j.elim (fun c => if (oan e cd (op c) r).map st = some none then none else oan e cd (op c) r) some
def isb (cn : Option Λ ↪ (Fin n → F)) (j : C ⊕ Λ) : SiteCodeIndex kb l (a + 1) n → F :=
  Sum.elim (j.elim (fun c => operationKindCode e cd (op c)) 0) (Sum.elim (j.elim (fun c => operationShifts e cd (op c)) 0)
    fun p => cn (inm e cd st op j p.1) p.2)

lemma inm_ne_some_of_dead {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : act st op b j) (r : Fin (a + 1)) :
    inm e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [inm, Sum.elim_inl]
    split_ifs with q
    · simp
    · intro d
      simp [d, hi] at q
  · rintro ⟨⟩
    cases b <;> simp [act, itg, hi] at hj

lemma site_isb_eq_operation {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.At Λ (op c)) {w : Λ → BitWord l}
    (hw : ∀ i, st i = none → w i = 0) :
    site e cd (fun k => isb e cd st op cn (.inl c) (.inl k)) (fun k => isb e cd st op cn (.inl c) (.inr (.inl k)))
      (fun r => (inm e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [op_eq_site e cd hc h]
  refine congrArg (site e cd _ _) (funext fun r => ?_)
  simp only [inm, Sum.elim_inl]
  split_ifs with d
  · obtain ⟨i, hi, hs⟩ := Option.map_eq_some_iff.1 d
    rw [hi]
    exact (hw i hs).symm
  · rfl

variable {Si So : Type} [Fintype Si] [Fintype So] (si : Si → Option (C ⊕ Λ)) (so : So → Option (C ⊕ Λ))

def nam : Si × Fin (a + 1) ⊕ So → Option Λ :=
  Sum.elim (fun j => (si j.1).bind (inm e cd st op · j.2)) fun s => (so s).bind (inm e cd st op · 0)

lemma unnamed_iff_dead (hi : ∀ j, act st op false j ↔ ∃ s, si s = some j) (ho : ∀ j, act st op true j ↔ ∃ s, so s = some j)
    (i : Λ) : (∀ j, nam e cd st op si so j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun H => ?_⟩
  · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [nam, hs, inm])
  · rintro (⟨s, r⟩ | s) H' <;> obtain ⟨j, hj, hn⟩ := Option.bind_eq_some_iff.1 H'
    · exact inm_ne_some_of_dead e cd st op H ((hi j).2 ⟨_, hj⟩) _ hn
    · exact inm_ne_some_of_dead e cd st op H ((ho j).2 ⟨_, hj⟩) _ hn

lemma prod_site [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k, cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.At Λ (op c)) (hi : ∀ j, act st op false j ↔ ∃ s, si s = some j)
    (hu : ∀ s s' j, si s = some j → si s' = some j → s = s') {w : Λ → BitWord l} (hw : ∀ i, st i = none → w i = 0) :
    ∏ s, site e cd (fun k => (si s).elim 0 (isb e cd st op cn) (.inl k))
      (fun k => (si s).elim 0 (isb e cd st op cn) (.inr (.inl k)))
      (fun r => (nam e cd st op si so (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  refine (prod_congr rfl fun s _ => ?_).trans ((prod_opt si (Sum.elim (op · w) 1) ?_).trans (by simp))
  · simp only [nam, Sum.elim_inl]
    rcases hs : si s with _ | c | i
    · exact site_zero e h0 _ _
    · exact site_isb_eq_operation e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
    · exact site_zero e h0 _ _
  · rintro (c | i) hc
    · obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun d => hc (congrFun d w)
      exact ⟨s, hs, fun t ht => hu _ _ _ ht hs⟩
    · exact absurd rfl hc

lemma sat_iff (ho : ∀ j, act st op true j ↔ ∃ s, so s = some j) (x : T → BitWord l) (w : Λ → BitWord l) :
    (∀ i, Sat x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((so s).bind (itg st)).elim 0 x = (nam e cd st op si so (.inr s)).elim 0 w := by
  refine ⟨fun H => ⟨fun i hi => by simpa [hi, Sat] using H i, fun s => ?_⟩, fun H i => ?_⟩
  · rcases hs : so s with _ | c | i
    · simp [nam, hs]
    · simpa [act, itg] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩
      have h2 := H i
      rcases d : st i with _ | _ | _ <;> simp_all [act, itg, Sat, nam, inm]
  · rcases d : st i with _ | _ | u
    · exact H.1 i d
    · trivial
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [act, itg, d])
      simpa [nam, hs, itg, d, inm, Sat, eq_comm] using H.2 s

lemma Ev_eq [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hcn : cn none = 0) (hc : cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.At Λ (op c))
    (hi : ∀ j, act st op false j ↔ ∃ s, si s = some j) (ho : ∀ j, act st op true j ↔ ∃ s, so s = some j)
    (hu : ∀ s s' j, si s = some j → si s' = some j → s = s') (x : T → BitWord l) :
    PieceEvaluator e cd (fun s => (si s).elim 0 (isb e cd st op cn))
      (fun s k => (so s).elim 0 (isb e cd st op cn) (.inr (.inr (0, k)))) (fun s => ((so s).bind (itg st)).elim 0 x) =
      ∑ w, ind (∀ i, Sat x (st i) (w i)) * ∏ c, op c w := by
  have e1 : ∀ (o : Option (C ⊕ Λ)) r, (fun k => o.elim 0 (isb e cd st op cn) (.inr (.inr (r, k)))) =
      cn (o.bind (inm e cd st op · r)) := by
    rintro (_ | _) _
    · exact hcn.symm
    · rfl
  have e2 : Sum.elim (fun (j : Si × _) k => (si j.1).elim 0 (isb e cd st op cn) (.inr (.inr (j.2, k))))
      (fun s k => (so s).elim 0 (isb e cd st op cn) (.inr (.inr (0, k)))) =
      fun j => cn (nam e cd st op si so j) := by
    ext1 (_ | _) <;> exact e1 ..
  rw [PieceEvaluator, e2]
  simp only [tagsConsistent_iff hcn, unnamed_iff_dead e cd st op si so hi ho]
  simp only [sat_iff e cd st op si so ho, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  refine (sum_ind_bij' (fun w j => (nam e cd st op si so (.inl j)).elim 0 w)
    (fun w H => ⟨⟨w, H.1, fun _ => rfl, H.2⟩, prod_site e cd st op si so hc h0 h hi hu H.1⟩)
    (fun w w' H H' d => funext fun i => ?_) fun u ⟨w, h1, h2, h3⟩ => ?_).symm
  · by_cases hs : st i = none
    · rw [H.1 i hs, H'.1 i hs]
    · obtain ⟨s, hs⟩ := (hi (.inr i)).1 hs
      simpa [nam, hs, inm] using congrFun d (s, 0)
  · cases funext h2
    exact ⟨w, ⟨h1, h3⟩, rfl⟩

end
end AbcFoundations.Diagonal.Wins

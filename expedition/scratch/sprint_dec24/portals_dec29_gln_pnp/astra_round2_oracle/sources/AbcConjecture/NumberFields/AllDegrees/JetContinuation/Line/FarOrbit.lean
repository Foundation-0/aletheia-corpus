import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.RenamingStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.OrbitPoints

open Filter
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace FarOrbit

open OrbitPointsOf

theorem near_smul {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} (h : GG) {x y : W.M.F} {c : ℝ}
    (hn : Near x y c) : Near (h • x) (h • y) c :=
  (near_homFiltration (W.act_length h)).2 hn


theorem letter_facts {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : ℕ ↪ ℕ} {h : GG} {g : FinitaryGLZModPow p m} {i k c : ℕ} {w : WittVec p}
    (hw0 : w 0 = 0) (hwi : w i = 0) (hk : w k ≠ 0) (hH : mv g (hyp 1 0) = hyp 1 0) (hgi : g.1 (eA k) i = 0)
    (hvk : variableMap₂ h (fm ι (eA k : AA p m)) = fm ι (g.1 (eA k))) :
    let a : AA p m := (p : ZMod (p ^ (m + 1))) ^ c • eA k
    a 0 = 0 ∧ a i = 0 ∧ g.1 a 0 = 0 ∧ g.1 a i = 0 ∧ variableMap₂ h (fm ι a) = fm ι (g.1 a) := by
  intro a
  have hk0 : k ≠ 0 := fun e => hk (e ▸ hw0)
  have hki : k ≠ i := fun e => hk (e ▸ hwi)
  have off : ∀ j, j ≠ k → a j = 0 := fun j hj => by
    simp [a, Ne.symm hj]
  refine ⟨off 0 (Ne.symm hk0), off i (Ne.symm hki), ?_, ?_, ?_⟩
  · exact apply_zero_of_zero hH (off 0 (Ne.symm hk0))
  · simp only [a, map_smul, Finsupp.smul_apply, hgi, _root_.smul_zero]
  · simp only [a, map_smul, fm, JetTheory.form_smul]
    funext ω
    have e := congrFun hvk ω
    simp only [variableMap₂, Function.comp_apply, fm] at e ⊢
    rw [e]

end FarOrbit

open FarOrbit OrbitPointsOf in
theorem farOrbit : FarOrbit := by
  intro lim words fwm hz lmove p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ link O h g s i w hs hi0 hw0 hwi hg0 hH
    hmv hvar hfix
  obtain ⟨u, hu, huw⟩ := words p m w
  have letters : ∀ l ∈ u, l.1 0 = 0 ∧ l.1 i = 0 ∧ g.1 l.1 0 = 0 ∧ g.1 l.1 i = 0 ∧
      variableMap₂ h (fm ι l.1) = fm ι (g.1 l.1) := fun l hl => by
    obtain ⟨k, hk, c, hc⟩ := hu l hl
    rw [hc]
    exact letter_facts hw0 hwi hk hH (hmv k hk).1 (hmv k hk).2
  set u' := u.map fun l => (g.1 l.1, l.2)
  have hu'0 : ∀ l ∈ u', l.1 0 = 0 := fun l hl => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    exact (letters y hy).2.2.1
  have hc' : (wordVec u').Congr (m + 1) (moveVec g w) :=
    congr_trans (congr_symm (moveVec_wordVec g u)) (moveVec_congr g huw)
  have step : ∀ E, h • homFiltration hφ (X.a s • X.pw E (rootWord E u)) = homFiltration hφ (X.a s • X.pw E (rootWord E u')) :=
    fun E => by
      have e := fwm hz lmove p W D S U lam m hU hI ok ι Ω κ X φ hφ link h g s i E (rootWord E u) hs hi0
        (fun l hl => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
          exact letters y hy) hvar hfix
      rw [e]
      simp [u', rootWord, List.map_map, Function.comp_def]
  obtain ⟨c₁, h₁⟩ := O.word u w (fun l hl => (letters l hl).1) huw
  obtain ⟨c₂, h₂⟩ := O.word u' (moveVec g w) hu'0 hc'
  have t₁ : TendsNear p (fun E => homFiltration hφ (X.a s • X.pw E (rootWord E u'))) (h • homFiltration hφ (X.a s • O.pt w)) :=
    ⟨c₁, h₁.mono fun E hE => by
      dsimp only at hE ⊢
      rw [← step E]
      exact near_smul h ((near_homFiltration hφ).2 (hE.smul _))⟩
  have t₂ : TendsNear p (fun E => homFiltration hφ (X.a s • X.pw E (rootWord E u')))
      (homFiltration hφ (X.a s • O.pt (moveVec g w))) :=
    ⟨c₂, h₂.mono fun E hE => (near_homFiltration hφ).2 (hE.smul _)⟩
  exact (lim p W.M _).2.1 _ _ t₁ t₂

end AbcNumberFields.DegreeFree.Continued.Line

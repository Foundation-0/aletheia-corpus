import UniversalDet.SupremumPlay

/-!
# The ordinal supremum game and the ω-club decision

The payoff is formed in D by separation. At each chosen club point
of countable cofinality in W, play the opponent's cofinal sequence.
The play is internal to W, hence lies in D by OldPlays. The winning
side therefore decides membership at all of these points at once.
-/
namespace UniversalDet.Supremum
noncomputable section
open ZFSet Search.Code.Small
variable {W D K S : Z} {κ α : Ord}

def payoff (D K S : Z) := (sequences D K).sep fun p => ∃ a ∈ S, IsSup omegaZ K p a

theorem game (d : ModelsZF D) (hk : K ∈ D) (hs : S ∈ D) : IsPayoff D K (payoff D K S) := by
  have c : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ a ∈ v (some 0), IsSup (v (some 1)) (v (some 2)) (v none) a) := by
    unfold IsSup; firstOrder
  exact ⟨c.sep d (sequences_in d hk) ![S,omegaZ,K]
    (by intro i; fin_cases i; exact hs; exact d.omega_mem; exact hk),
    fun _ h => isFunc_iff_play.mp (mem_sep.mp (sep_subset h)).2⟩

theorem won (old : OldPlays D W) (hd : K ∈ D) {y : Play (Letter K)}
    (hy : playZ y ∈ W) (u : IsSup omegaZ K (playZ y) α.toZFSet) :
    playZ y ∈ payoff D K S ↔ α.toZFSet ∈ S := by
  constructor
  · intro h
    obtain ⟨a,ha,t⟩ := (mem_sep.mp h).2
    exact unique t u ▸ ha
  · intro h
    exact mem_sep.mpr ⟨all_sequences y (old K hd y hy),_,h,u⟩

/-- A single club in W for each S in D. In particular S can be a
ground set without an internal wellordering. -/
theorem decide (m : ModelsZFC W) (d : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W)
    (games : AllGroundGames D W) (b : Omega.Big W κ) (hd : κ.toZFSet ∈ D) (hs : S ∈ D) :
    Omega.Trace W κ S ∨ Omega.Trace W κ (κ.toZFSet \ S) := by
  have ne : κ.toZFSet.Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr b.uncountable⟩
  rcases games _ hd ne _ (game d hd hs) with ⟨σ,hσ,win⟩|⟨σ,hσ,win⟩
  · obtain ⟨C,c,closed⟩ := Response.club m b.card b.uncountable b.reg σ hσ
    refine .inl ⟨C,c,?_⟩
    intro α ha hα o
    obtain ⟨y,hy,f,u⟩ := play m.1 (sub hd) ha o σ hσ (closed α ha hα) .first
    exact (won old hd hy u).mp (win y hy f)
  · obtain ⟨C,c,closed⟩ := Response.club m b.card b.uncountable b.reg σ hσ
    refine .inr ⟨C,c,?_⟩
    intro α ha hα o
    obtain ⟨y,hy,f,u⟩ := play m.1 (sub hd) ha o σ hσ (closed α ha hα) .second
    exact mem_sdiff.mpr ⟨c.sub hα,fun e => win y hy f ((won old hd hy u).mpr e)⟩

end
end UniversalDet.Supremum

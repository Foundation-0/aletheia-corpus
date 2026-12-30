module

public import AbcConjecture.Foundations.Places.ModelTags.TagSystem
public import AbcConjecture.Foundations.Places.ModelTags.SpansAndVolumes

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace AbcFoundations

variable {N : Type} [Alphabet N] [DecidableEq N] {Q : LeveledPartitionParty N → Prop} {J f : SysFun N} {Δ : ℕ → SysFun N}
  {hQ : IsLeveledPartitionClass Q} {h : IsModel Q J Δ} {hf : Under Q J f} (W : (hf.tagSys hQ h).Real)

namespace Under
theorem real_U (l : PartitionTag Q) : W.U l = W.C.pw (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.U_sh]
  exact congrArg W.U (by simp [Under.tagSys, PartitionTag.sh])

theorem real_span {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → PartitionTag Q)
    (hv : (PartitionTag.sys v l).Valid Q) : PP.Sub.span v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toNormSys.vol (PP.Sub.span v fun i => W.U (l i)) = f (PartitionTag.sys v l) := by
  have e : ∀ φ, W.C.toNormSys.vol (W.C.win φ (PP.Sub.span v fun i => W.U (l i))) = f ((PartitionTag.sys v l).win φ) :=
    fun φ => (W.value φ v l).trans (sub_eq_iff_eq_add.2 (PartitionTag.rank_eq φ v l))
  have hL := Closed.mem_L_of_le_vol_window (Closed.span_mem_C v fun i => W.mem (l i))
    fun φ => (hf.laws.le_apply_window hQ.zero hv φ).trans (e φ).ge
  exact ⟨hL, tendsto_nhds_unique ((Closed.tendsto_vol_window hL).congr e) (hf.tendsto_apply_window hQ h hv)⟩

theorem real_mem_L (l : PartitionTag Q) : W.U l ∈ W.C.L Unit := by
  have := (real_span W 1 (fun _ : Unit => l) (Sys.valid_diag (fun _ => l.mem) _)).1
  rwa [PP.Sub.span_unit] at this

open Classical in
def realizedSubobject (x : LeveledPartitionParty N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem realizedSubobject_eq {x : LeveledPartitionParty N} (hx : Q x) : realizedSubobject W x = W.U ⟨x, hx, 0⟩ := dite_eq_left hx

theorem realizedSubobject_zero : realizedSubobject W LeveledPartitionParty.zero = W.C.o := (realizedSubobject_eq W hQ.zero).trans W.U_o

theorem realizedSubobject_generate : W.C.toNormSys.Gen fun p : {x // Q x} × ℝ => W.C.pw p.2 (realizedSubobject W p.1.1) := by
  refine ⟨fun p => Closed.uniformizerPow_mem_L _ (realizedSubobject_eq W p.1.2 ▸ real_mem_L W _), fun ι _ S hS ε hε => ?_⟩
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', he'⟩ := FormalExpr.exists_subst (V := fun p : {x // Q x} × ℝ => W.C.pw p.2 (realizedSubobject W p.1.1))
    (U := fun p : PartitionTag Q × ℝ => W.C.win p.2 (W.U p.1)) (fun p => by
      have := FormalExpr.exists_sup (fun p : {x // Q x} × ℝ => W.C.pw p.2 (realizedSubobject W p.1.1)) (⟨p.1.x, p.1.mem⟩, -p.1.β)
        (⟨_, hQ.zero⟩, p.2)
      rwa [realizedSubobject_zero, realizedSubobject_eq W p.1.mem, ← real_U, ← PP.Sub.pow_unit W.C.o] at this) e
  exact ⟨e', he' ▸ he⟩

def fReal : VolumeRealization Q f where
  T := W.C
  U := realizedSubobject W
  U_zero := realizedSubobject_zero W
  mem _ hx := realizedSubobject_eq W hx ▸ W.mem _
  gen := realizedSubobject_generate W
  value s hs := by
    have := (real_span W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
    simp only [real_U W ⟨_, _, s.β _⟩, ← realizedSubobject_eq] at this
    exact this
end Under

end AbcFoundations

module

public import AbcConjecture.Foundations.Tiling.TileLimitDefs
import AbcConjecture.Foundations.Tiling.AdditiveLaws.SystemMonoid
import AbcConjecture.Foundations.Preliminaries.Tiling.Local

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.TowerLimitPassage
open AdditiveLaws

variable {ι ρ κ ρ' κ' : Type} {U : Ultrafilter ι} {I : ι → Finset Bit} {E : ι → Finset ℝ}

variable (U I E) in
structure Exhausts : Prop where
  names : ∀ I₀, ∀ᶠ a in (U : Filter ι), I₀ ⊆ I a
  levels : ∀ E₀ : Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in (U : Filter ι), E₀ ⊆ E a
  pos : ∀ a, ∀ e ∈ E a, 0 < e

namespace Exhausts
variable (ex : Exhausts U I E)
include ex

theorem party_eventually_local_of_chain {x : LeveledPartitionParty Bit} (hx : x.Chain) : ∀ᶠ a in (U : Filter ι), Local (I a) (E a) x := by
  obtain ⟨I₀, hI⟩ := hx.1
  obtain ⟨E₀, hE⟩ := exists_breaksIn hx.1
  filter_upwards [ex.names I₀, ex.levels E₀ hE.1] with a h₁ h₂
  exact ⟨hx, Supp.isOn_mono hI h₁, hE.mono h₂ (ex.pos a)⟩

theorem valid [DecidableEq ρ] [Finite κ] {s : Sys Bit ρ κ} (hs : s.Valid LeveledPartitionParty.Chain) :
    ∀ᶠ a in (U : Filter ι), s.Valid (Local (I a) (E a)) :=
  (eventually_all.2 fun i => ex.party_eventually_local_of_chain (hs.1 i)).mono fun _ h => ⟨h, hs.2⟩

theorem rename {g : Equiv.Perm (Omega Bit)} (hg : IsRenaming g) : ∀ᶠ a in (U : Filter ι), Renaming g (I a) :=
  hg.elim fun I₀ h => (ex.names I₀).mono fun _ => Supp.renaming_mono h

end Exhausts

def Stage (I : Finset Bit) (E : Finset ℝ) (f J : SysFun Bit) (ℓ : ℕ) : Prop :=
  Shared I E f J ℓ ∧ LawAdd I E f ∧ LawDiag I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {J : SysFun Bit} {ℓ : ℕ}

namespace Stage
variable {I : Finset Bit} {E : Finset ℝ} {f : SysFun Bit} (h : Stage I E f J ℓ) {s : Sys Bit ρ κ}
  (hs : s.Valid (Local I E))
include h hs

theorem sum_le {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  have along : Along (Sys.diag (fun j => s.x (c j)) fun j => s.β (c j)) s (Equiv.refl ρ) c :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hc i j).symm, fun _ => rfl, fun _ => rfl⟩
  exact (h.2.2 _ _ fun j => hs.1 (c j)).ge.trans (along.le h.1.mono (valid_diag (fun _ => hs.1 _) _) hs)

theorem cancel {t : Sys Bit ρ' κ'} (ht : t.Valid (Local I E)) {c : ℝ} (e : f (t.sum s) = f (s.sum s) + c) :
    f t = f s + c := by
  have e₁ : f (t.sum s) = f t + f s := h.2.1 t s ht hs
  have e₂ : f (s.sum s) = f s + f s := h.2.1 s s hs hs
  linarith

end Stage

def limFun (U : Ultrafilter ι) (f : ι → SysFun Bit) : SysFun Bit := fun s => ulim U fun a => f a s

variable {f : ι → SysFun Bit} (h : ∀ᶠ a in (U : Filter ι), Stage (I a) (E a) (f a) J ℓ)
include h

theorem tendsto_limFun {s : Sys Bit ρ κ} (hs : ∀ᶠ a in (U : Filter ι), s.Valid (Local (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (limFun U f s)) := by
  obtain ⟨_, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine tendsto_ultralimit_of_bounded U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha hv
  exact abs_le_max_abs_abs (ha.sum_le hv hc) (ha.1.le s hv)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem limFun_eq {s : Sys Bit ρ κ} {t : Sys Bit ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.Valid (Local (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : limFun U f t = limFun U f s + c :=
  ultralimit_eq_of_tendsto₂ (((tendsto_limFun h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem limFun_le {s : Sys Bit ρ κ} {t : Sys Bit ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.Valid (Local (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.Valid (Local (I a) (E a))) (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) :
    limFun U f s ≤ limFun U f t :=
  le_of_tendsto_of_tendsto (tendsto_limFun h hs) (tendsto_limFun h ht) e

variable (ex : Exhausts U I E)
include ex

theorem laws_limFun : Laws LeveledPartitionParty.Chain (limFun U f) where
  add s s' hs hs' := by
    refine ultralimit_eq_of_tendsto₂ (((tendsto_limFun h (ex.valid hs)).add (tendsto_limFun h (ex.valid hs'))).congr' ?_)
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha hv hv'
    exact (ha.2.1 s s' hv hv').symm
  diag x β hx := by
    refine ultralimit_eq_of_tendsto₂ (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, ex.valid (valid_diag hx β)] with a ha hv
    exact (ha.2.2 x β hv.1).symm
  mono s s' p p' q hs hs' e e' hv hq := by
    refine limFun_le h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ e e' hv hq
  tri s u s' hs hs' hu := by
    refine limFun_le h (ex.valid (valid_sum hs hs')) (ex.valid hu) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hu] with a ha h₁ h₂ h₃
    exact ha.1.tri s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (limFun_eq h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha hv ren
    exact ha.cancel (t := s.mapLeveledPartitionParty (LeveledPartitionParty.move g)) hv ⟨fun i => local_move (hv.1 i) ren, hv.2⟩
      ((ha.1.move s s g hv hv ren).trans (add_zero _).symm)
  context s I₁ I₂ x' hs on hx' on' hd := by
    refine (limFun_eq h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.party_eventually_local_of_chain hx', ex.names I₁, ex.names I₂] with a ha hv loc h₁ h₂
    exact ha.cancel (t := s.mapLeveledPartitionParty fun x => x.add x') hv ⟨fun i => local_add (hv.1 i) loc, hv.2⟩
      ((ha.1.context s s I₁ I₂ x' hv hv on loc on' hd h₁ h₂).trans (add_zero _).symm)
  raise s c hs := by
    refine limFun_eq h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha hv
    exact ha.cancel (t := s.withβ fun i => s.β i + c) hv hv (ha.1.raise s s c hv hv)

theorem prime_limFun [DecidableEq κ] {s : Sys Bit ρ κ} {i : κ} (hs : s.Valid LeveledPartitionParty.Chain)
    (hi : (s.mulCol i ℓ 1).Valid LeveledPartitionParty.Chain) : limFun U f (s.mulCol i ℓ 1) = limFun U f s := by
  refine (limFun_eq h (ex.valid hs) ?_).trans (add_zero _)
  filter_upwards [h, ex.valid hs, ex.valid hi] with a ha h₁ h₂
  exact (ha.1.prime s i h₁ h₂).trans (add_zero _).symm

theorem limFun_le_J {s : Sys Bit ρ κ} (hs : s.Valid LeveledPartitionParty.Chain) : limFun U f s ≤ J s := by
  refine le_of_tendsto (tendsto_limFun h (ex.valid hs)) ?_
  filter_upwards [h, ex.valid hs] with a ha hv
  exact ha.1.le s hv

omit h in
theorem towers_limFun {P : ι → Finset ℕ} (primes : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → SysFun Bit} (stage : ∀ a, ∀ ℓ ∈ P a, Stage (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, LawStar (I a) (E a) J (P a) (Δ a)) :
    Towers LeveledPartitionParty.Chain J fun ℓ => limFun U fun a => Δ a ℓ :=
  have h : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ᶠ a in (U : Filter ι), Stage (I a) (E a) (Δ a ℓ) J ℓ :=
    fun hℓ => (primes _ hℓ).mono fun a => stage a _
  { laws := fun _ hℓ => laws_limFun (h hℓ) ex
    prime := fun _ hℓ _ _ _ _ _ _ _ _ hs hi => prime_limFun (h hℓ) ex hs hi
    le := fun _ hℓ _ _ _ _ _ _ hs => limFun_le_J (h hℓ) ex hs
    star := fun s hs P₀ hP ε hε => by
      have lim : Tendsto (fun a => ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s)) U
          (𝓝 (∑ ℓ ∈ P₀, Real.log ℓ * (J s - limFun U (fun a => Δ a ℓ) s))) :=
        tendsto_finsetSum _ fun ℓ hℓ => ((tendsto_limFun (h (hP ℓ hℓ)) (ex.valid hs)).const_sub _).const_mul _
      have sub : ∀ᶠ a in (U : Filter ι), ∀ ℓ ∈ P₀, ℓ ∈ P a :=
        (eventually_all_finset P₀).2 fun ℓ hℓ => primes ℓ (hP ℓ hℓ)
      obtain ⟨a, near, hv, hsub⟩ :=
        ((lim.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and ((ex.valid hs).and sub)).exists
      obtain ⟨sh, w, share, plan, cost⟩ := star a s hv (ε / 2) (half_pos hε)
      have more : ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s) ≤ ∑ ℓ ∈ P a, Real.log ℓ * (J s - Δ a ℓ s) :=
        sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
          mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((stage a ℓ hℓ).1.le s hv))
      exact ⟨sh, w, share, plan, by linarith⟩ }

end AbcFoundations.Tiling.TowerLimitPassage

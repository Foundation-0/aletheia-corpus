import Exclusion.Bounds

namespace VerificationMaster.Exclusion
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Classical
variable {W D K L M N N₀ T I J X Y U V F G A B j k x y z a b q r : Z}
set_option maxHeartbeats 1900000

/-- A rank graph need only be total and one-to-one on the collection of measures.
This definition also reads partial graphs coding a family on a large set. -/
def mix (D K r U G : Z) :=
  (powers D K).sep fun A => AE U fun a =>
    ∃ M ∈ measures D K, pair a (ev r M) ∈ G ∧ A ∈ M

theorem mix_fn (m : ModelsZF D) (k : K ∈ D) (h : r ∈ D) (u : U ∈ D) :
    Fn D (mix D K r U) := by
  have p := m.power _ k
  have v := measures_internal m k
  unfold mix
  model

theorem coded (m : ModelsZF D) (u : IsMeasure D L U) (n : IsMeasure D K N)
    (i : TA.Index (measures D K) T r) (h : r ∈ D) (q : j ∈ D)
    (f : Family D L K F) (e : AE U fun a => ev r (ev F a) ∈ j)
    (b : ∀ A ∈ powers D K, A ∈ N ↔ AE U fun a => A ∈ ev F a) :
    ∃ G ∈ powers D (prod L j), mix D K r U G = N := by
  let S := L.sep fun a => ev r (ev F a) ∈ j
  let G := graphOn S fun a => ev r (ev F a)
  have hf := f.1
  have hs : S ∈ D := Rel.sep m (dom u) (by model)
  have hg : G ∈ powers D (prod L j) := by
    refine mem_powers.mpr ⟨graph_mem m hs (by model),?_⟩
    intro z a
    have funG : IsFunc S j G := graph_fn fun _ b => (mem_sep.mp b).2
    obtain ⟨x,jx,y,iy,rfl⟩ := mem_prod.mp (funG.1 a)
    exact pair_mem_prod.mpr ⟨(mem_sep.mp jx).1,iy⟩
  refine ⟨G,hg,?_⟩
  ext A
  rw [mix,mem_sep]
  by_cases a : A ∈ powers D K
  · rw [and_iff_right a,b _ a]
    apply AE.by_agreement u
    refine e.mono u ?_
    intro x l d
    have w := measures_iff.mpr (f.atIndex l)
    constructor
    · rintro ⟨R,g,s,t⟩
      have eq := (pair_graphOn.mp s).2
      have p := entry i.fn g
      rw [eq] at p
      exact i.inj p (entry i.fn w) ▸ t
    exact fun t => ⟨_,w,pair_graphOn.mpr ⟨mem_sep.mpr ⟨l,d⟩,rfl⟩,t⟩
  exact iff_of_false (fun q => a q.1) (fun j => a (n.onAlgebra j))

def cut (D K L T r U j : Z) :=
  firstIn (T.sep fun b => j ∈ b ∧ ∀ G ∈ powers D (prod L T),
    (∀ z ∈ G, right z ∈ j) → ev r (mix D K r U G) ∈ T → ev r (mix D K r U G) ∈ b)

theorem cut_fn (m : ModelsZF D) (k : K ∈ D) (l : L ∈ D) (t : T ∈ D)
    (h : r ∈ D) (u : U ∈ D) : Fn D (cut D K L T r U) := by
  have p := m.power _ (m.product l t)
  have v := mix_fn m k h u
  have w : Fn D right := by unfold right; model
  unfold cut firstIn
  generalize mix D K r U = g at v ⊢
  model

theorem cut_spec (m : ModelsZF D) (t : Theta D T) (c : Coding.Covers D)
    (ad : AD D) (k : K ∈ D) (l : L ∈ T) (w : omegaZ ∈ L)
    (h : r ∈ D) (u : IsMeasure D L U) (a : j ∈ T) :
    cut D K L T r U j ∈ T ∧ j ∈ cut D K L T r U j ∧
    ∀ G ∈ powers D (prod L j), ev r (mix D K r U G) ∈ T →
      ev r (mix D K r U G) ∈ cut D K L T r U j := by
  have v := mix_fn m k h u.internal
  have fn : Fn D (fun G => ev r (mix D K r U G)) := by
    generalize mix D K r U = g at v ⊢
    model
  obtain ⟨b,hb,bound⟩ := real_bound m t c
    (m.power _ (m.product (dom u) (m.trans _ t.1 a))) (box m t ad l a w) fn
  have o := t.2.1
  obtain ⟨x,hx,p⟩ := later m t a
  have y : x ∪ b ∈ T := by
    rcases either_union (o.mem hx) (o.mem hb) with e|e <;> rwa [e]
  let tests (z : Z) := j ∈ z ∧ ∀ G ∈ powers D (prod L T),
    (∀ v ∈ G, right v ∈ j) → ev r (mix D K r U G) ∈ T → ev r (mix D K r U G) ∈ z
  have pass : tests (x ∪ b) := by
    refine ⟨mem_union.mpr (.inl p),?_⟩
    intro G hg q e
    refine mem_union.mpr (.inr (bound G (mem_powers.mpr ⟨(mem_powers.mp hg).1,?_⟩) e))
    intro v h
    obtain ⟨i,hi,z,_,rfl⟩ := mem_prod.mp ((mem_powers.mp hg).2 h)
    exact pair_mem_prod.mpr ⟨hi,by simpa only [right_pair] using q _ h⟩
  obtain ⟨z,f,g⟩ := mem_sep.mp (Coding.minimum (A := T.sep tests) o sep_subset
    ⟨_,mem_sep.mpr ⟨y,pass⟩⟩)
  refine ⟨z,f,?_⟩
  intro G hg
  apply g
  · refine mem_powers.mpr ⟨(mem_powers.mp hg).1,?_⟩
    intro v h
    obtain ⟨i,hi,z,hz,rfl⟩ := mem_prod.mp ((mem_powers.mp hg).2 h)
    exact pair_mem_prod.mpr ⟨hi,o.mem_trans hz a⟩
  intro v h
  obtain ⟨i,hi,z,hz,rfl⟩ := mem_prod.mp ((mem_powers.mp hg).2 h)
  rwa [right_pair]

end
end VerificationMaster.Exclusion

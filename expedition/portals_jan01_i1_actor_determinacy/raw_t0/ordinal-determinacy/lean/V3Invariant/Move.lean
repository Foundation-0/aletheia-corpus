import V3Invariant.Pair
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

def moved (j : Image M) (m : ModelsZF M) (ho : Ω ∈ M)
    (u : Play (El Ω)) : Play (El (j.map Ω)) := fun i =>
  ⟨_,(j.elem.mem (m.trans _ ho (u i).property) ho).mp (u i).property⟩

theorem move_initial (j : Image M) (m : ModelsZF M) (ho : Ω ∈ M)
    (u : Play (El Ω)) (n : ℕ) :
    initial (moved j m ho u) n = j.map (initial u n) := by
  have code : Expressible (fun _ (v : Fin 3 → Z) => IsFunc (v 0) (v 1) (v 2)) := by firstOrder
  have hm := initial_in m ho u n
  have f : IsFunc (j.map (natZ n)) (j.map Ω) (j.map (initial u n)) :=
    (code.transfer j.elem m.trans j.trans ![natZ n,Ω,initial u n]
      (by intro i; fin_cases i; exact natZ_mem m _; exact ho; exact hm)).mp
      ((cut_play u n (s:=initial u n)).mpr rfl).1
  rw [j.nat] at f
  refine (cut_play _ _).mp ⟨f,?_⟩
  intro z hz
  obtain ⟨i,k,y,_,rfl⟩ := mem_prod.mp (f.1 hz)
  obtain ⟨i,l,rfl⟩ := natZ_cases k
  have e : pair (natZ i) (u i).val ∈ initial u n := by
    simpa [initial,prefixAt] using posZ_at (prefixAt u n) i (by simpa [prefixAt] using l)
  have hy := m.trans _ ho (u i).property
  have t := (j.elem.mem (m.ordered (natZ_mem m _) hy) hm).mp e
  rw [j.elem.ordered m.trans j.trans (natZ_mem m _) hy (m.ordered (natZ_mem m _) hy),j.nat] at t
  exact (at_nat _ _).mpr ((f.2 _ k).unique t hz)

theorem move_path (j : Image M) (m : ModelsZF M) (k : X ∈ M)
    (pt : ∀ x ∈ X, j.map x = x) (ho : Ω ∈ M) (ht : T ∈ M)
    {x : Play (El X)} {u : Play (El Ω)} (b : Path T x u) :
    Path (j.map T) x (moved j m ho u) := by
  intro n
  have hs := initial_in m k x n
  have hp := initial_in m ho u n
  have t := (j.elem.mem (m.ordered hs hp) ht).mp (b n)
  rw [j.elem.ordered m.trans j.trans hs hp (m.ordered hs hp),
    ← move_initial j m k,← move_initial j m ho] at t
  have e : initial (moved j m k x) n = initial x n := by
    ext z
    simp [initial,prefixAt,posZ_mem_iff,moved,pt _ (x _).property]
  rw [e] at t
  exact t

theorem image_projection (m : ModelsZFC M) (v : ModelsZF V) (g : M ⊆ V)
    (j : Image M) (k : X ∈ M) (fix : j.map X = X) (pt : ∀ x ∈ X, j.map x=x)
    (same : ∀ x : Play (El X), old V x ↔ old j.target x)
    (s : Signs M X T U A) (c : Covers V X T U) :
    j.map A = projection V X T := by
  have z := target_model m j
  have y : Shown j.target (j.map X) (j.map T) (j.map A) :=
    ((shown_code 0 1 2).transfer j.elem m.1.trans j.trans (![X,T,A] : Fin 3 → Z)
      (by intro i; fin_cases i; exact k; exact s.pos.1; exact s.a)).mp s.yes
  have n : Negative j.target (j.map X) (j.map U) (j.map A) :=
    ((negative_code 0 1 2).transfer j.elem m.1.trans j.trans (![X,U,A] : Fin 3 → Z)
      (by intro i; fin_cases i; exact k; exact s.neg.1; exact s.a)).mp s.no
  have p : IsPayoff M X A :=
    ⟨s.a,fun _ h=>((s.yes _ (m.1.trans _ s.a h)).mp h).play⟩
  have b := j.elem.maps_payoff m.1.trans j.trans m.1.omega_mem j.omega k p (j.elem.maps s.a)
  rw [fix] at y n b
  obtain ⟨_,_,e,h⟩ := n
  obtain rfl := Seed.omega_iff.mp e
  have lift {R : Z} (l : Legal M X R) {x : Play (El X)} (a : old j.target x)
      (d : Prj V X R (playZ x)) : Prj j.target X (j.map R) (playZ x) := by
    obtain ⟨_,o,u,f⟩ := l.path v g k d
    exact reflect_section z (fix ▸ j.elem.maps k) (j.elem.maps o) (j.elem.maps l.1) a
      (move_path j m.1 k pt o l.1 f)
  ext r
  rw [mem_projection]
  constructor
  · intro a
    obtain ⟨x,rfl⟩ := b.2 _ a
    have i := j.trans _ b.1 a
    have q := (same x).mpr i
    exact ⟨q,(c _ q).mpr fun d=>(h _ i (play_isFunc x)).mpr (lift s.neg i d) a⟩
  rintro ⟨i,d⟩
  obtain ⟨x,rfl⟩ := d.play
  have w := (same x).mp i
  exact (y _ w).mpr (lift s.pos w d)

end
end V3Invariant

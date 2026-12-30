module

public import AbcConjecture.Foundations.HarderNarasimhan.Fiber
import AbcConjecture.Foundations.HarderNarasimhan.EnumeratedFibers.Enumeration

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan EnumeratedFibers
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K}
theorem hFin_eq {k : ℕ} (D : Data M k) (N : Finset (OnePoint K)) (z : OnePoint K → FiberFiltration M) (R : ℕ)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.lin v (pt (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) (hR : ∀ v, D.R v ≤ R) (s : OnePoint K) : hFin N z R s = D.hn.fib (pt s) := by
  rw [Runs.hFin_eq (nd := ⟨nd, injective_of_lin D hg⟩) hN]
  exact (fib_eq_eFin _ _ _ _ D hg fun v =>
    ((D.int v).mono (hR v)).intPart.symm.trans (congrArg (intPart R) (hz v))).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → FiberFiltration M) (s : OnePoint K)
omit [Infinite K] in
theorem root_rat [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    root p e (rat (K := K) p v) = rat p v ∧ (Lev.frob K p).up e (rat (K := K) p v) = rat p v := by
  have up : (Lev.frob K p).up e (rat (K := K) p v) = rat p v := by
    cases v with
    | infty => rfl
    | coe a => exact (up_coe p e _).trans (congrArg _ (by rw [← map_pow, ZMod.pow_card_pow]))
  exact ⟨by rw [← up, root, Lev.root_up, up], up⟩
theorem tendsto_hLev : Tendsto (hLev (Lev.frob K p) N z s) atTop (𝓝 (hInf p N z s)) := by
  rw [(runs_enum N).hLev_eq, (runs_enum N).hInf_eq]
  exact tendsto_eLev ..
theorem hInf_int {R : ℕ} (hz : ∀ v ∈ N, IsIntegerLabel (z v) R) : hInf p N z s = hFin N z R s := by
  rw [(runs_enum N).hInf_eq, (runs_enum N).hFin_eq]
  exact eInf_int _ _ _ _ fun v => hz _ ((runs_enum N).mem v)
theorem hInf_eq_fib {k : ℕ} (D : Data M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.lin v (pt (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : hInf p N z s = D.hn.fib (pt s) := by
  have hR : ∀ v, D.R v ≤ D.RR := fun v =>
    Finset.single_le_sum (f := D.R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [hInf_int p N z s (R := D.RR) fun v hv => ?_, hFin_eq D N z _ nd hN hg hz hR]
  obtain ⟨i, rfl⟩ := (hN v).1 hv
  exact hz i ▸ (D.int i).mono (hR i)
theorem hInf_congr (h : ∀ v ∈ N, z v = z' v) : hInf p N z s = hInf p N z' s := by
  rw [(runs_enum N).hInf_eq, (runs_enum N).hInf_eq]
  exact congrArg (eInf p _ · s) (funext fun v => h _ ((runs_enum N).mem v))
theorem hInf_subset {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    hInf p N' z s = hInf p N z s := by
  obtain ⟨e, he, off⟩ := (runs_enum N).exists_emb (runs_enum N') h
  rw [(runs_enum N).hInf_eq, (runs_enum N').hInf_eq]
  exact eInf_emb _ _ _ _ e he (fun v => by rw [he]) fun w hw => h0 _ ((runs_enum N').mem w) (off w hw)
theorem hInf_lip : dist (hInf p N z s) (hInf p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [(runs_enum N).hInf_eq, (runs_enum N).hInf_eq, (runs_enum N).sum_eq]
  exact eInf_lip ..
theorem hInf_zero : hInf p N (fun _ => (0 : FiberFiltration M)) s = 0 := by
  rw [(runs_enum N).hInf_eq, eInf_emb p .ofIsEmpty Fin.elim0 s .ofIsEmpty (fun v => v.elim0) (fun v => v.elim0)
    fun _ _ => rfl, eInf_nil]
theorem nrm_hInf_le : nrm (hInf p N z s) ≤ ∑ v ∈ N, nrm (z v) := by
  simpa only [hInf_zero, nrm] using hInf_lip p N z (fun _ => 0) s
theorem hInf_pos (u : FiberFiltration M) : ∑ v ∈ N, ip (z v) u ≤ ip (hInf p N z s) u := by
  rw [(runs_enum N).hInf_eq, (runs_enum N).sum_eq]
  exact eInf_pos ..
theorem hInf_mean : (hInf p N z s).mean = ∑ v ∈ N, (z v).mean := by
  rw [(runs_enum N).hInf_eq, (runs_enum N).sum_eq, eInf_mean]
theorem hInf_law (s' : OnePoint K) : (hInf p N z s).law = (hInf p N z s').law := by
  rw [(runs_enum N).hInf_eq, (runs_enum N).hInf_eq]
  exact eInf_law ..
theorem hInf_nrm (s' : OnePoint K) : nrm (hInf p N z s) = nrm (hInf p N z s') :=
  (sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 (by rw [Fil.nrm_sq_eq, Fil.nrm_sq_eq, hInf_law p N z s s'])
theorem hInf_mono (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (hInf p N z s).step a ≤ (hInf p N z' s).step a := by
  rw [(runs_enum N).hInf_eq, (runs_enum N).hInf_eq]
  exact eInf_mono _ _ _ _ _ (fun v => h _ ((runs_enum N).mem v)) a
theorem hInf_addConst (c : OnePoint K → ℝ) :
    hInf p N (fun v => (z v).addConst (c v)) s = (hInf p N z s).addConst (∑ v ∈ N, c v) := by
  rw [(runs_enum N).hInf_eq, (runs_enum N).hInf_eq, (runs_enum N).sum_eq, eInf_addConst]
theorem hInf_pair [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : hInf p {a, b} z s = z a ⊞₂ z b := by
  have inj : Function.Injective ![a, b] := fun i j e => by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [Runs.hInf_eq (nd := ⟨_, inj⟩) fun v => by simp [eq_comm, or_comm], eInf_two]
  rfl
theorem hInf_single (a : OnePoint K) : hInf p {a} z s = z a := by
  rw [Runs.hInf_eq (nd := ⟨fun _ : Fin 1 => a, Function.injective_of_subsingleton _⟩) fun v => by simp [eq_comm],
    eInf_one]
  rfl
theorem hInf_frob [DecidableEq (OnePoint K)] (e : ℕ) :
    hInf p (N.image (root p e)) (fun v => (p : ℝ≥0) ^ e • z ((Lev.frob K p).up e v)) (root p e s) =
      (p : ℝ≥0) ^ e • hInf p N z s := by
  rw [(runs_enum N).hInf_eq, Runs.hInf_eq (N := N.image (root p e)) ((runs_enum N).image (frobeniusRootEmbedding _ e)),
    ← Q_frob (K := K), ← eInf_frob]
  simp only [Function.Embedding.trans_apply, frobeniusRootEmbedding, Function.Embedding.coeFn_mk, Lev.up_root]
theorem hInf_smul [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    hInf p (C.map (rat p)) (fun v => (p : ℝ≥0) ^ e • z v) (root p e s) =
      (p : ℝ≥0) ^ e • hInf p (C.map (rat p)) z s := by
  classical
  have fixed : (C.map (rat p)).image (root p e) = C.map (rat (K := K) p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (root_rat p e v).1
  rw [← hInf_frob, fixed]
  refine hInf_congr _ _ _ _ _ fun v hv => ?_
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hv
  rw [(root_rat p e c).2]
theorem strongFiber_mobius [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    hInf p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = hInf p N z s := by
  rw [(runs_enum N).hInf_eq,
    Runs.hInf_eq (N := N.image (γ • ·)) ((runs_enum N).image (MulAction.toPerm γ).toEmbedding),
    eInf_mobius p (enum N) _ s γ fun _ => rfl]
  simp
theorem hInf_hom {M' : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom M'.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := M') (φ.app Unit A) = FiniteLengthSystem.lg A) :
    hInf p N (fun v => FiniteLengthSystem.mapFiltration₂ φ hφ (z v)) s = FiniteLengthSystem.mapFiltration₂ φ hφ (hInf p N z s) := by
  rw [(runs_enum N).hInf_eq, (runs_enum N).hInf_eq, eInf_hom]
end AbcFoundations.JetTheory

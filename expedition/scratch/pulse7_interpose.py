#!/usr/bin/env python3
"""Run Turn-0 Domain-Stripped Interposition (SOP-19) on all 5 Pulse #7 papers + check Catalan 3 axioms."""
import json
import pathlib
import subprocess

TOOL = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py"
OUT_PATH = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/INTERPOSE_ALPHAXIV_PULSE7_DEC14.json")

# Check the 3 project axioms in automata-catalan README.md
txt45 = pathlib.Path("[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/f6bc398a-390e-462e-99e1-8fdde8219fbc/.system_generated/steps/45/output.txt").read_text(errors="replace")
idx = txt45.find("README.md (file,")
if idx != -1:
    print("=== automata-catalan README axiom lines ===")
    for line in txt45[idx:idx+15000].splitlines():
        if any(k in line.lower() for k in ["axiom", "trust", "admit", "native_decide", "license", "sorry"]):
            print(" ", line[:145])

PAPERS = [
    (
        "2611.07410",
        "O(3) Equivariant Degree-l Fixed-Subspace Rank Templates and Singular-Value Symmetry Leakage",
        "Group-equivariant degree-l representation blocks V^(l) in R^{(2l+1) x C} under finite subgroup stabilizer H <= O(3) satisfy colspan(V^(l)) subset F^(l)(H) with exact rank upper bound m_l(H) = (1/|H|) sum_{h in H} chi^(l)(h) (character average multiplicity of trivial irrep). Ordered singular value spectrum sigma^(l)_i gives O(3)-invariant fingerprint; leakage outside rank m_l(H) quantifies continuous symmetry breaking and retrieves potential energy extrema. Injective on all 32 crystallographic point groups by l<=9; chiral/achiral O vs O_h tie through l<=6 and separate first at l=9, D_6 vs D_6h separate at l=7 (odd polar parity (-1)^l). Subgroup monotonicity H1 <= H2 implies m_l(H2) <= m_l(H1)."
    ),
    (
        "2611.37100",
        "All-Ones Row DC Accumulation Obstruction in Unsigned Sylvester Hadamard Preconditioning and Grouped Diagonal-Affine Fusion",
        "Unsigned full-width Sylvester Walsh-Hadamard transform H_K applied to nonnegative or nonzero-mean vectors concentrates the token channel sum (1/sqrt(K)) sum_j x_j into coordinate 0, creating a peak-to-typical spike scaling as sqrt(K) mu / sigma that dominates 4-bit minimax quantization dynamic range (up to 2.2 of 4 bits lost when activation means do not cancel, absent under zero-mean balanced gating). Block-diagonal grouped Hadamard H_n (n=64) bounds the collected DC spike by factor sqrt(K/n) and fuses inside producer epilogue without a separate pass, paired with closed-form diagonal channel rescaling d_c proportional to sigma_c^{-1/2} (log-clamped [-1,1]) and per-block Frobenius-optimal output affine gain/bias."
    ),
    (
        "2611.27359",
        "Centered Interaction-Picture Global Commutator Cancellation for Unitary Product-Formula Splitting in Lean 4",
        "Staged symmetric unitary product formula S(h) = S_2(uh)^2 S_2(vh) S_2(uh)^2 with 4u^3+v^3=0 approximating exp(tG) for skew-adjoint G=X+Y. Exact centered local defect B_h = h^5 L_5 + h^7 N_7 where N_7 = L_7 + [G,[G,L_5]]/24 proved over all 128 degree-7 words in Lean 4. Transporting centered defects in the interaction picture before taking operator norm gives ||exp(-tG) S(h)^r - I - h^4 K_d(L_5) - h^6 K_d(N_7)|| <= r eta_9 + C(r,2) delta_9^2 = O(h^8), where energy-eigenspace projection P_a K(t) P_b = (int_0^t exp(i s (E_a-E_b)) ds) P_a L_5 P_b cancels off-diagonal non-commuting drift by oscillatory phase instead of linear accumulation t ||L_5|| (30% step reduction, 4.5% above empirical crossing)."
    ),
    (
        "2609.05005",
        "Weighted-Rank Polyregular Word Transductions Semilinearity Obstruction and Strict Logspace Hierarchy",
        "Extension of MSO polyregular word-to-word transductions by one global lexicographic sort over prefix-additive integer rank vectors (WRP). Strict computational hierarchy PolyReg subsetneq WRP subsetneq deterministic logspace (verified in Lean 4 with 0 sorry). Bounded ranks collapse WRP to PolyReg; WRP fails composition closure and inversion closure. Semilinearity theorem: Parikh-like integer feature tuples of WRP outputs over 1-parameter word families must form a semilinear set (finite union of affine lattices). Any area-dinv swapping map on Dyck words forces unique extremal outputs whose feature pairs trace a quadratic triangular boundary S_tri = {(a,b): C(b,2)+1 <= a <= C(b+1,2)+1}, non-semilinear -> exact computational obstruction ruling out all WRP swaps and inverse zeta."
    ),
    (
        "2606.14521",
        "Exact Characteristic-Zero Boolean-Jacobian Walk Spectrum of Affine Cellular Automata and Network Parity Rules",
        "Affine Boolean maps s_i^{t+1} = a_0 XOR a_o s_i^t XOR_{j in N(i)} s_j^t have configuration-independent Boolean Jacobian J = A + a_o I lifted from {0,1} to real symmetric matrices (multilevel circulant on D-dim periodic lattices). Exact Lyapunov spectrum equals log-modulus of eigenvalues Lambda_k = ln|lambda_k(A) + a_o| (DFT modulus of gradient stencil on lattices; MLE = ln|N|), giving exact analytical benchmarks exposing floating-point overflow and transient Benettin QR bias, plus correcting 7 misprints in Vichniac 1990 gradient table. Characteristic-0 vs F_2 structural split: real walk multiplicities grow as |N|^T while true F_2 perturbation cancels even-parity walks (e.g. Rule 150 at T=2^k has Hamming weight 3 vs real walk sum 3^{2^k})."
    ),
]

results = {}
for pid, title, text in PAPERS:
    cmd = ["python3", "-I", "-B", TOOL, "--title", title, "--text", text, "--json"]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        print(f"ERROR on {pid}: rc={proc.returncode} stderr={proc.stderr[:400]}")
        results[pid] = {"error": proc.stderr[:400]}
        continue
    data = json.loads(proc.stdout)
    results[pid] = data
    # Summarize compactly
    pillars = data.get("pillar_summary") or data.get("pillars") or {}
    hits = data.get("top_hits") or data.get("hits") or data.get("matches") or []
    print(f"\n=== INTERPOSE {pid} | keys={list(data.keys())} ===")
    if isinstance(pillars, dict):
        print("  pillars:", {k: (v.get("count") if isinstance(v, dict) else v) for k, v in pillars.items()})
    elif isinstance(pillars, list):
        print("  pillars:", pillars[:7])
    for h in hits[:5]:
        if isinstance(h, dict):
            print(f"  hit: score={h.get('score')} pillar={h.get('pillar')} title={str(h.get('title') or h.get('id') or '')[:90]}")

OUT_PATH.write_text(json.dumps(results, indent=2))
print(f"\nSaved full interpose JSON to {OUT_PATH}")

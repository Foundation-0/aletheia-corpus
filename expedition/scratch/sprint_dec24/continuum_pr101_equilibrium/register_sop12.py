#!/usr/bin/env python3
"""SOP-12 surgical append registration for LPI-421 (zero clobber, WIP cap enforced)."""
import json
from pathlib import Path

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition")
C = ROOT / "cartography"
D = ROOT / "scratch/sprint_dec24/continuum_pr101_equilibrium"

PI_TEXT = (
    "continuing earlier line of thought on universal laws and forces being derivative of the principle of equilibrium: "
    "entropy is a local artifact of equilibrium (local noise/chaos = zoomed out uniformity) and limited resolution - "
    "at laplace demon level of resoulution events are deterministic. these ideas are explored further in an extremely "
    "fascinating matter, that needs some slight finishing but also may converge very powerfully with our continuum "
    "theory work and also our ML work here, in foundation-0/continuum pr #101"
)

LEDGER = """
## Dec-29 `LPI-421` — Equilibrium-Derivative Laws, Resolution-Limited Entropy & `Foundation-0/continuum#101` (`SOP-9/12/16/18/19/27`, `2026-12-29T07:52Z`)

- **`LPI-421` — `ALIVE` (T⁰ EXCAVATED, DUAL-TRACK HANDOFF, ZERO OUTBOUND POSTS):** Verbatim PI insight: > "__PI_TEXT__"
- **PR `#101` T⁰ findings (`Foundation-0/continuum`, `research/entropic-madelung-session-20261229` -> `main` @ `5cc964c906658bd801d3234088987227ef74d7a8`, author `orda-aska`, OPEN, MERGEABLE, 1 commit, +1593/−0, 2 files, 35 CI checks all SUCCESS / `deploy` skipping):** **DOCUMENTATION-ONLY RESEARCH INTAKE — ZERO Lean code, ZERO `def`/`theorem`/`sorry`/`axiom`/`partial def`**. Files: `studies/entropic-madelung-equilibrium/README.md` (17 lines, acceptance boundary) + `sources/2026-12-29-google-ai-mode.md` (1,576 lines, 22-turn Google AI Mode transcript, SHA-256 `e6842f54f1f1ea8a68e5997396ed9572397a7d5832dab9af60abaea3bf775741`, last 3 replies failed to generate). One PR comment by `orda-aska` records 3 concrete algebraic obstructions: (1) printed `L_aux = Tr[log H − H + I − (H−I)X]` stationary at `H⁻¹=I+X` back-substitutes to `Tr[−log(I+X)+X] ≠ −Tr log(I+X)` (repair: replace `(H−I)X` by `HX`); (2) `−2βΛ√−g` cannot be varied w.r.t. independent local `Λ` (would force `√−g=0`); (3) IFT near-horizon `r₋(a)=r₀−a²Δ₂(r₀)/Δ₀′(r₀)+O(a⁴)` gives `Δ′(r₋(a),a)=Δ₀′(r₀)+O(a²)`, so `κ₋=0` is NOT automatic for small rotation. **CRITICAL LAW-5/I3 FINDING:** PR `#101` is an unverified AI-generated research transcript, NOT a proof or a Lean target; "slight finishing" is mathematical derivation (repair action + coupled equations + explicit rotating ansatz + inner-horizon surface gravity), NOT Lean proof completion. 17 open sibling PRs (`#23,#46,#47,#64,#67,#82,#89,#90,#94,#95,#96,#97,#98,#99,#100,#101`), 81 non-`main` branches (`main` @ `0a660aac0707`).
- **Steelman Track A (pure math / physics / Lean → `claude-opus-5-6 --scope pure-lean`, 0 ML):** Exact operator triad already certified in-expedition: `LPI-25` `P11` commutative coarse-graining `ΠΦ_micro = Φ_macro Π + R`, `‖R‖₁=0/1` symmetric vs `1/4` broken, telescope `‖ΠΦ_micro^T − Φ_macro^T Π‖₁ ≤ T‖R‖₁`, universal partition `ℓ₁` monotonicity + strict intra-block collapse `0<2` (28/28 `[]`-axiom Pure-`Init` Lean `4.36.0`); `V17` (`definition#57`, 616 thms) Kolmogorov cycle criterion for detailed balance vs Schnakenberg `Σ_alg = Σ_e 2J_e²/A_e = 0 ⟺ J=0`, discrete JKO, Onsager `L=Lᵀ`; repaired matrix relative entropy `L_aux = Tr[ln H − H + I − HX]` with `H⁻¹ = I + X`; Madelung polar `φ=√ρ e^{iθ/ℏ}` + `M_{μν}` + `G̃=g̃+αM̃−βR̃`; Wallstrom `∮∇_μθ dx^μ = 2πℏn`; near-horizon IFT obstruction. **Kill gates:** any `κ₋=0` claim from smooth nondegenerate perturbation; any `−2βΛ√−g` variation with independent local `Λ`; any non-prelude axiom / `sorryAx` / vacuous hypothesis; any `det G̃>0` asserted without spectral-domain proof.
- **Steelman Track B (ML / inference / architecture → `codex gpt-6.3-astra`, 0 Claude):** (B1) finite-resolution quotient projection `Π_ε` as exact quantization/codebook map with resolution-limited entropy gap `H(Π_ε μ_t) − H(μ_t) = D_KL(μ_t ‖ Π_ε μ_t)` as a *provable* KL regularizer (not metaphor); (B2) `LPI-411` point-observer inverse `y=H(x)+η` with Wiener/Tikhonov `E[x₀|x_t]=α_tΣ(α_t²Σ+σ_t²I)⁻¹x_t` as signal/noise separation of `Π_ε`; (B3) `V17`→`LPI-408` (`weft-loom#76`) steady non-reversible current variance/mixing separation as testable equilibrium-derivative inference law. **Kill gates:** matched reversible/equilibrium control at equal compute; `D_KL` gap zero or negative; no Holm-significant gain or speed/energy regression; any vocabulary-only "entropy/equilibrium" story without an exact typed map.
- **Pointers:** `scratch/sprint_dec24/continuum_pr101_equilibrium/PR101_T0_EXCAVATION_AND_INTERPOSE.md`, `pr101_files/`, `pr101.diff`, `interpose_hits.json`, `pr101_meta.json`, `open_prs.json`, `branches.json`, `pr101_checks.txt`; `cartography/PI_IDEAS_LEDGER.md` (`LPI-25` row 35, `V17` line 5069, `LPI-408` line 5071, `LPI-411` line 5213).
"""

INBOX = {
    "id": "LPI-421",
    "kind": "pi_insight",
    "ts_utc": "2026-12-29T07:52:00Z",
    "text": PI_TEXT + " [T0: Foundation-0/continuum#101 @ 5cc964c906658bd801d3234088987227ef74d7a8 is documentation-only research intake (2 files, 1593 lines, 0 Lean/theorems/sorry/axiom, 35/35 CI SUCCESS, 1 comment with 3 algebraic obstructions); exact operator anchors LPI-25 P11 Pi*Phi_micro=Phi_macro*Pi+R, V17 Schnakenberg Sigma_alg=0 iff J=0, LPI-411 y=H(x)+eta.]",
    "status": "ALIVE",
    "active_operators": [
        "deterministic_invertible_Phi_t",
        "finite_resolution_coarse_graining_Pi_eps",
        "D_KL(mu_t||Pi_eps mu_t)",
        "Pi_Phi_micro=Phi_macro_Pi+R",
        "delta_S=0_variational_equilibrium",
        "Tr_F(g ln G^{-1})",
        "H^{-1}=I+X",
        "Madelung_polar_phi=sqrt(rho)e^{i theta/hbar}",
        "Gtilde=gtilde+alpha Mtilde-beta Rtilde",
        "Wallstrom_2pi_hbar_n",
        "det_Gtilde>0",
        "Lambda_G=(1/2beta)Tr_F(Gtilde-I-ln Gtilde)>=0",
        "Kolmogorov_cycle_detailed_balance",
        "Schnakenberg_Sigma_alg=0_iff_J=0",
        "Onsager_L=L^T",
        "observer_inverse_y=H(x)+eta",
        "IFT_r_-(a)=r_0-a^2 Delta_2(r_0)/Delta_0'(r_0)+O(a^4)",
    ],
    "pointers": [
        "scratch/sprint_dec24/continuum_pr101_equilibrium/PR101_T0_EXCAVATION_AND_INTERPOSE.md",
        "scratch/sprint_dec24/continuum_pr101_equilibrium/interpose_hits.json",
        "scratch/sprint_dec24/continuum_pr101_equilibrium/pr101_meta.json",
        "https://github.com/Foundation-0/continuum/pull/101",
    ],
}

PORTALS = """
### `Foundation-0/continuum#101` — `LPI-421` Entropic Madelung Equilibrium Research Intake (2026-12-29T07:52Z)

- [`Foundation-0/continuum#101`](https://github.com/Foundation-0/continuum/pull/101) — `Research intake: entropic Madelung equilibrium and rotating horizons`, author `orda-aska`, branch `research/entropic-madelung-session-20261229` -> `main` (`0a660aac0707`), head SHA `5cc964c906658bd801d3234088987227ef74d7a8`, **OPEN / MERGEABLE**, 1 commit, +1593/−0, 2 files, **35 CI checks SUCCESS + `deploy` skipping (0 failures)**. Sibling open PRs: 17 total (`#23,#46,#47,#64,#67,#82,#89,#90,#94,#95,#96,#97,#98,#99,#100,#101`); 81 non-`main` branches.
- **Key T⁰ contents (100% verbatim read):** `studies/entropic-madelung-equilibrium/README.md` (17 lines, 5-point acceptance boundary) + `sources/2026-12-29-google-ai-mode.md` (1,576 lines, 22-turn Google AI Mode transcript, SHA-256 `e6842f54f1f1ea8a68e5997396ed9572397a7d5832dab9af60abaea3bf775741`, last 3 replies failed to generate). **Documentation-only: 0 Lean files, 0 `def`/`theorem`/`axiom`/`sorry`/`partial def`, 0 CI failures.** Core equations: `φ=√ρ e^{iθ/ℏ}`, `M_{μν}=ρ/ℏ²(∇_μθ)(∇_νθ)+1/(4ρ)(∇_μρ)(∇_νρ)+m²c²/ℏ² ρ g_{μν}`, `G̃=g̃+αM̃−βR̃`, `L_entropic=Tr_F(g̃ ln G̃⁻¹)=−Tr_F ln(I+αM̃g̃⁻¹−βR̃g̃⁻¹)`, `L_aux=Tr_F(ln G̃−G̃+I)−Tr_F[(G̃−I)(αM̃g̃⁻¹−βR̃g̃⁻¹)]`, `∮∇_μθ dx^μ=2πℏn`, `Λ_G=(1/2β)Tr_F(G̃−I−ln G̃)≥0`, `Δ_G(r₋)=Δ'_G(r₋)=0`. PR comment by `orda-aska` flags 3 obstructions: `L_aux` back-substitution yields `Tr[−log(I+X)+X]≠−Tr log(I+X)`, `−2βΛ√−g` not variable w.r.t. local `Λ`, and IFT `Δ'_G(r₋(a),a)=Δ₀'(r₀)+O(a²)≠0` for small `a`. "Slight finishing" = mathematical derivation/repair, NOT Lean compilation. Report: `scratch/sprint_dec24/continuum_pr101_equilibrium/PR101_T0_EXCAVATION_AND_INTERPOSE.md`.
"""

# 1. Ledger append
LEDGER = LEDGER.replace("__PI_TEXT__", PI_TEXT)
p = C / "PI_IDEAS_LEDGER.md"
s = p.read_text(encoding="utf-8")
assert "## Dec-29 `LPI-421`" not in s
p.write_text(s + LEDGER, encoding="utf-8")
print("LEDGER appended, end line", len((s + LEDGER).splitlines()))

# 2. Inbox append (1 valid JSON line)
p = C / "PI_INBOX.jsonl"
s = p.read_text(encoding="utf-8")
assert '"id": "LPI-421"' not in s
line = json.dumps(INBOX, ensure_ascii=False, separators=(", ", ": ")) + "\n"
p.write_text(s + line, encoding="utf-8")
print("INBOX appended, end line", len((s + line).splitlines()))

# 3. Queue: archive 2 closed rows verbatim + add 1 IN_PROGRESS row + update header
p = C / "EXPERIMENTATION_QUEUE.md"
lines = p.read_text(encoding="utf-8").splitlines(keepends=True)
assert lines[0].startswith("# Aletheia Automatic PI Experimentation Queue")
assert "EXP-Q-DEC29-LPI421-EQUILIBRIUM-PR101" not in "".join(lines)
row144 = next(l for l in lines if "EXP-Q-LPI420-B-V1-1-MOTH-BYTE-LAG" in l)
row145 = next(l for l in lines if "EXP-Q-LPI420-A1-QWEN-RSI-R8" in l)
assert "KILLED_STAGE1" in row144 and "KILLED_STAGE1" in row145
archived = [l for l in lines if l not in (row144, row145)]
# Find insertion point: last row of active table (before '## Recently Completed')
idx_completed = next(i for i,l in enumerate(archived) if l.startswith("## Recently Completed"))
# walk backwards from idx_completed to last '|' row
i = idx_completed - 1
while i >= 0 and not archived[i].startswith("|"):
    i -= 1
last_active_row = i
new_row = (
    "| 150 | **`EXP-Q-DEC29-LPI421-EQUILIBRIUM-PR101`** (`LPI-421`, SOP-9/12/16/18/19/27) "
    "| `2026-12-29` | `TBD` | `Foundation-0/continuum#101` @ `5cc964c906658bd801d3234088987227ef74d7a8` "
    "full T⁰ excavation + SOP-19 domain-stripped interposition (5/7 pillars) + dual-track handoff: "
    "PR #101 is documentation-only (2 files, 1593 lines, 0 Lean/theorems/sorry/axiom, 35/35 CI SUCCESS, "
    "3 algebraic obstructions in PR comment). Track A (`claude-opus-5-6 --scope pure-lean`, 0 ML): repair "
    "`L_aux=Tr[ln H−H+I−HX]` / `H⁻¹=I+X`, derive coupled Madelung-Bianconi equations, explicit rotating ansatz "
    "+ IFT near-horizon `κ₋` check; kill on vacuous hypothesis / non-prelude axiom / smooth nondegenerate `κ₋=0`. "
    "Track B (`codex gpt-6.3-astra`, 0 Claude): finite-resolution `Π_ε` as quantization projection with "
    "`D_KL(μ_t‖Π_ε μ_t)` gap + `LPI-411` observer inverse `y=H(x)+η` + `V17`/`LPI-408` steady-current "
    "variance/mixing separation; kill on no matched reversible control / Holm-significant gain. "
    "Report: `scratch/sprint_dec24/continuum_pr101_equilibrium/PR101_T0_EXCAVATION_AND_INTERPOSE.md`. "
    "| Local CPU/network (`$0`, 0 GPU/Lean, strict H4/H6) | **`IN_PROGRESS`** |\n"
)
archived.insert(last_active_row + 1, new_row)
# update header line 18 (index 17) to reflect exact WIP count
assert archived[17].startswith("## Active Ranked Queue")
archived[17] = archived[17].replace(
    "active WIP `24/25 <= 25`",
    "active WIP `25/25 <= 25` after `LPI-421` registration (23 counted open + 1 `RUNNING` + 1 reserved; 2 closed `KILLED_STAGE1` rows 144–145 archived verbatim below)",
    1,
)
# insert archived closed rows into the Recently Completed section
idx_comp2 = next(i for i,l in enumerate(archived) if l.startswith("## Recently Completed"))
arch_block = (
    "\n### Dec-29 `LPI-421` WIP-cap archival (2 closed `KILLED_STAGE1` rows moved verbatim, zero deletion)\n\n"
    "| Rank | Queue ID | Date (UTC) | `EV/cost` | Experiment / Falsifiable Kill Gate | Owner / Dispatch | Status |\n"
    "| :---: | :--- | :---: | :---: | :--- | :--- | :---: |\n"
    + row144 + row145
)
archived.insert(idx_comp2, arch_block)
p.write_text("".join(archived), encoding="utf-8")
print("QUEUE updated, end line", len(archived))

# 4. Portals append
p = C / "frontier_portals.md"
s = p.read_text(encoding="utf-8")
assert "### `Foundation-0/continuum#101`" not in s
p.write_text(s + PORTALS, encoding="utf-8")
print("PORTALS appended, end line", len((s + PORTALS).splitlines()))

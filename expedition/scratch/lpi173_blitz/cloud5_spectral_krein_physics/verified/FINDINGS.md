# FINDINGS: Lorentzian Causal-Reconstruction Saturation (`cloud5`)

- **Verdict:** `VERIFIED_PASS` (pure-`Init` Lean 4.36.0 kernel-checked + `3× R4` exact Python oracle + clean unpushed `math0` PR).
- **Theorem I (Pointwise Cut Reduction — `Causal.doubled`, `Causal.pointwise`):** For fixed anchored $s$ ($s_r=1$), $2H_G(s, s\oplus x) = \mathrm{cap}_{L_s}(x)$ via $2[x_i\lor x_j]=[x_i\ne x_j]+x_i+x_j$, giving $\Delta_s = \lambda_{L_s}(u,v)/2$ if $s_u=s_v$, else $\min\{\lambda_{L_s}(r,u),\lambda_{L_s}(r,v)\}/2$.
- **Theorem II (Saturation & Minimum Redundancy — `Causal.copies`, `Causal.uniform`, `Causal.minimumCopies`):** Appending $k$ target interval copies $M_{uv}$ gives $\Delta(k) = \min\{A+k, B\}$, where $A=\min_{x_r=0,x_u\ne x_v} C_G(x)$ and $B=\min_{c_r=0,\{c_u,c_v\}=\{+,-\}} W_G(c)$. Under $e$ substitutions and $z$ erasures (`Causal.channel`), recovery holds iff $B > 2e+z \land k \ge \max\{0, 2e+z+1-A\}$. Under opposite-sign promise, separation is $B$ (3-terminal multiway cut for $M=\emptyset$, realisable in $1+1$D).
- **Geometric Normalisation (`Causal.geometry`, `Causal.intervals`, `Causal.normalise`):** Exact reduction of $M_{ij}$ and $R_{ij}$ to parity/switching/anchor-coupled/loop edges for $h_i,h_j>0$ (Lean uses integer linear $d$; Python checks squared $D$ directly over $\mathbb{Q}$).
- **Lean 4.36.0 Kernel Receipt:** `lean -DwarningAsError=true` PASS; `leanchecker -v` & `leanchecker --fresh -v` PASS (**130 declarations**, 16 public theorems; also PASS on Lean 4.37.1); `#print axioms` $\subseteq$ `[propext, Quot.sound]` (0 `Classical.choice`, 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`).
- **Python `3× R4` Receipt:** 0 AST `Assert` nodes; identical exit-0 stdout across `-I -B`, `-I -O -B`, `-I -B -W error` (`2,187` graphs, `139,968` pairs, `10,935` $k$-tests, `448` channel tests, `A=3, B=6 -> [3,4,5,6,6,6]`, `12/12` negative controls rejected).
- **SOP-27 Peel (`SOP27_PEEL.md`):** True bedrock = nonempty anchor ($|T|=0 \implies \Delta_{\text{free}}(k)=\lambda_R(u,v)$ across all 729 graphs), $h_i>0$, target-only $M_{uv}$ (anchor pair $(M_{ru},M_{rv})$ breaks saturation to $\min\{A+k,B+2k\}$), unit weights for Lemma 2; `FALSE_BEDROCK_SUSPECT` = single vs multi-anchor, Euclidean embedding (lifts to arbitrary $D_{ij}\ge 0$), linear `d` in Lean `cone`, dominated-target saturation shape (binary-cut $B_{\text{dom}}$). Mixed graphs admit $B<A$ (witness $A=4,B=2$).
- **Staged `Foundation-0/math0` PR (NOT pushed):**
  - Repo: `/tmp/pr_math0_causal_recon` | Path: `studies/lorentzian-causal-reconstruction/`
  - Branch: `feat/lorentzian-causal-reconstruction-saturation` | Commit: `9906dad69b8afaf018ea2a4bfb77d28c0dd08e1d`
  - Author/Committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` | `lake build` + `leanchecker -v` PASS | Zero-leak grep PASS | `HEADLINER_ENTRY.json` valid (`title,tex,text,evidence,url,problem`).
- **SHA-256 Receipts (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud5_spectral_krein_physics/verified/`):**
  - `LorentzianCausalReconstruction.lean`: `f185f004f6e6c35f94456bdfaa212c91d0c3536d3ca53028fbc75e2e88aad0c4`
  - `verify_causal_reconstruction.py`: `84b957a5e8c963e46245beb2523d8a88fd776d6a2bae292156e6134c9a8f8439`
  - `SOP27_PEEL.md`: `c180216cf175695220e542eed769749df5ae910960db2f8c6dd9a23f985a774e`
  - `PR_BODY.md`: `acfb4546cdcc7d8f50ee517178c632949a85756cc3b23800cecbfe085b182e6b`
  - `HEADLINER_ENTRY.json`: `b0d50965c383c50e73e7378775770445456134b53a729da724f46a9782c3557e`

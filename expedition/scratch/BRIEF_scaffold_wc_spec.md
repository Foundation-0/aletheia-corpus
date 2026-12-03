# Brief: `scaffold-wc-spec` (Scaffold Private Team Repo `Foundation-0/wc-spec` — HALO Specialization Training Track / Play B)

## Mission
Scaffold the newly created private team repository **`Foundation-0/wc-spec`** with our clean, collaborator-ready HALO `ft-*` specialization training ideas (centered on **Contamination-Proof Lean 4.36.0 Formal Verification Post-Training** + geometry-guided fine-tuning + Partner Track synergy), verified links to our public Lean/interpretability/SiliStack research, 3-seed AWS-retrainable eval protocols, and 3 starter GitHub Issues so our external team of researchers, hackers, and mathematicians (who bring their own Lean harnesses alongside Aletheia) can collaborate directly on GitHub.

## Strict Safety, Privacy & Command Rules (`SOP-20`)
1. Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (bounded slices).
2. **Verify Repo Visibility First (Standalone `gh`):**
   - Run `gh repo view Foundation-0/wc-spec --json isPrivate,defaultBranchRef,nameWithOwner` standalone. Confirm `isPrivate == true` (this is an explicit private team repo created by the user!).
3. **ZERO LEAKS:**
   - **ZERO secrets, API keys, credit redemption codes, promo codes, invite links, or `unix_home_path` leaks!**
   - **ZERO references to private/unattributed `[REDACTED_EXCLUDED:peer_doc]` peer GDoc or private `[REDACTED_EXCLUDED:recon_ref]` recon!**
   - Every external link to our prior research MUST point ONLY to **verified live public repos (`isPrivate == false` checked via `gh`)** or public HF repos — verify each URL before writing so zero 404s or private links leak in!
4. **Standalone Git/GH Commands:** Run `git -C ... push` and `gh ...` standalone (no `&&`/`;`/`||`/`$(...)`). CPU-only, low RAM, `PYTHONDONTWRITEBYTECODE=1`.

## Sources to Ground On (Read Boundedly)
- `$HOME/Projects/expedition/scratch/PORTAL_374_WHITECIRCLE_HALO.md` (exact `whitecircle/halo@competition` `v1.3.0` `ft-*` rubric: `35%` 3-seed fresh contamination-checked eval, `20%` usefulness, `20%` data/eval rigor, `25%` writeup, **top-5 retrained on AWS**; HALO footguns `#340` loop-sample, `BOS=2`, paced `WhiteCircleScorer` `#327/#322` `5 req/s`; Partner Tracks `white-circle`, `modal`, `nebius`, `baseten`, `firecrawl`, `openrouter`, `lovable`, `AWS Best Overall`; cutoff `Dec 10 22:59 UTC`; Meta credits expire `Dec 9 3PM PST`).
- Enumerate verified public repos under `Foundation-0`, `Moissanite-Labs`, `siliconcordat` (`gh repo list <org> --visibility public --limit 50 --json nameWithOwner,description,url`) so all links (`Foundation-0/ground0` `6,043` Pure-`Init` Lean 4.36.0 decls, `Foundation-0/continuum`, `Foundation-0/math0`, `Moissanite-Labs/transverse-interp` `8/8` core arms / `906` Lean decls, `SiliStack`, `whitecircle/halo`) are 100% live and public!

## Files to Scaffold in `Foundation-0/wc-spec` (clone into `$HOME/Projects/wc-spec` cleanly!)
1. `README.md`: Crisp team hub — HALO `ft-*` rubric (`35%` 3-seed fresh contamination-checked eval, `20%` usefulness, `20%` data/eval rigor, `25%` writeup, AWS top-5 live retrain) + Partner Track multipliers, our flagship specialization thesis (**Contamination-Proof Lean 4.36.0 Formal Proving & Verification Post-Training**, uniting Aletheia + collaborators' Lean harnesses!), repo layout, and active Discussion Issue links.
2. `docs/BRAINSTORM_SPEC.md`: Concrete, high-leverage specialization training directions (explicitly inviting the team's Lean harnesses, proof datasets, and RL/SFT perspectives!):
   - **Flagship Thesis — Lean 4.36.0 Constructive Prover & Formal Auditor Post-Training (`ft-gemma` / `ft-inkling` / open vote):**
     - **Why this sweeps the rubric:** Fresh, synthetically/parametrically generated Lean 4.36.0 proof obligations verified deterministically by the live Lean kernel are **100% mathematically contamination-proof**, eliminate LLM-as-judge noise, showcase genuine utility (fast local formal-verification specialist), and reproduce cleanly across **3 AWS retrain seeds**!
     - **Training Corpus & Harness Synergy:** Unify `Foundation-0/ground0` (`6,043` Pure-`Init` Lean 4.36.0 decls, `0` Mathlib / `0` `Classical.choice`) + **collaborators' Lean harnesses, proof trees, & tactics** into a multi-stage SFT -> RLVR (Lean-kernel binary + `collectAxioms` purity + proof-conciseness reward) pipeline!
   - **Geometry-Guided Post-Training Bridge (`transverse-interp`):**
     - Optional ablation using our verified `Moissanite-Labs/transverse-interp` (`8/8` arms) findings: unembedding-whitened (`W_white`) geometry & non-normal Henrici layer sensitivity (`Gemma-4` `20.4x` vs `Inkling` `PR=19.9`) for spectral LoRA rank / LR preconditioning!
   - **HALO `v1.3.0` Known Footguns to Guard Day 1:**
     - `#340` loop-sample, `BOS=2` tokenizer guard, paced `WhiteCircleScorer` (`#327/#322`, `5 req/s`), 3-seed deterministic AWS retrain packaging!
   - **Partner Track Stack:**
     - **White Circle (`$500`):** Dual-gate anti-reward-hacking & proof-safety scoring (`WhiteCircleScorer` + Lean kernel `collectAxioms` banning `sorry`/`native_decide`/`unsafe`/axiom smuggling).
     - **Modal (`$200`) / Nebius (`$150`) / Baseten (`$200`):** Parallel Lean-kernel RLVR verifier sandboxes + fast live inference serving.
     - **Firecrawl (`10k`) / OpenRouter (`$15`) / Lovable (`100cr`):** Fresh post-cutoff problem/spec scraping & interactive live Lean-verification playground for judges!
3. `docs/PRIOR_WORK_AND_REFERENCES.md`: Verified public links to `Foundation-0/ground0` (`6,043` decls), `Foundation-0/continuum`, `Foundation-0/math0`, `Moissanite-Labs/transverse-interp` (`8/8` arms), `SiliStack`, and `whitecircle/halo`.
4. `docs/EVAL_AND_CONTAMINATION_PROTOCOL.md`: Exact 3-seed AWS-retrainable benchmark protocol, zero-leak synthetic/fresh theorem generation spec, anti-reward-hacking oracle (`R1–R5` negative controls catching `sorry`, `Classical.choice`, `native_decide`, `unsafe`, tautologies, vacuous goals), and a clean adapter interface so collaborators can plug in their own Lean harnesses directly!
5. `docs/DAY1_TO_DAY8_ROADMAP.md`: Concrete Day 1–8 sprint schedule (`Dec 2 -> Dec 10 22:59 UTC`; noting Meta `$100` expires `Dec 9 3PM PST`; ZERO redemption codes!).
6. `CONTRIBUTING.md` + `.github/ISSUE_TEMPLATE/training_proposal.md` + `.github/ISSUE_TEMPLATE/lean_harness_integration.md`: Open, peer-to-peer GitHub-first collaboration guide.

## Starter GitHub Issues to Open on `Foundation-0/wc-spec`
1. `[Track & Scope] Base Model Selection (ft-gemma / ft-inkling / others), AWS 3-Seed Retrain Constraints & Partner Track Strategy`
2. `[Lean Harnesses & Corpus] Fusing ground0 (6,043 Pure-Init Decls) + Collaborator Lean Harnesses for SFT/RLVR Post-Training`
3. `[Eval & Anti-Hacking] 100% Contamination-Proof Fresh Lean 4.36.0 Benchmark + R1–R5 / WhiteCircleScorer Verification Gate`

## Verification & Handoff (`SOP-17`)
1. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-spec" --safety-scan --include-host-hygiene` (must be 0 findings, 0 host path leaks, 0 secrets!).
2. Commit cleanly to `main` (check existing commits on `Foundation-0/wc-spec` first so we never clobber anything!) and fast-forward push (standalone `git -C "$HOME/Projects/wc-spec" push origin main`).
3. Open the 3 GitHub Issues cleanly (standalone `gh issue create`), save receipt (commit SHA + 3 issue URLs + file SHA-256s) to `$HOME/Projects/expedition/scratch/SCAFFOLD_WC_SPEC_RECEIPT.md`, and append a concise receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
4. In your final turn, call `post_message` (`<=8L`, `<=1500 B`, `@coordinator [done]` + commit SHA + 3 issue URLs + `audit-check` verdict + receipt SHA) and `swarm_wait` in the same turn.

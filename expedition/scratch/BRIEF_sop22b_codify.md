# Worker Brief: `aletheia-sop22b-codify` — Codify Exhaustive Thread-Pulling & Multi-Thread Braiding into Aletheia Method (`SOP-22`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.

## Objective
Permanently codify the PI's standing principle into **The Aletheia Method** across:
1. `$HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` (CRITICAL CONSTRAINT: final byte size MUST remain **strictly `< 24,000 B`** — currently `23,905 B`, `95 B` headroom! Tighten `SOP-22` concisely without dropping ANY existing rule/gate/clause!).
2. `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md` (add full **SOP-22b: Exhaustive Thread-Pulling & Multi-Thread Emergent Braiding** protocol under `SOP-22`, keeping `SKILL.md < 24,000 B`).
3. `$HOME/.gemini/config/plugins/aletheia-research/skills/aletheia-research/QUICK_REFERENCE.md` (add concise 3-4 line summary under `SOP-22`).

## Exact Principle to Codify (`SOP-22` / `CS-31`)
- **Pull Every Promising Thread to Its Terminal End:** Never abandon a promising thread at an intermediate milestone (`PROMOTE_TO_STAGE2`, first prototype, or single-domain pass). Pull each surviving thread all the way to its **terminal end**: either (a) exact formal theorem + verified hardware/live production deployment, or (b) a tight, minimal impossibility/obstruction certificate (`Laws 3 & 4`).
- **Multi-Thread & All-Together Emergent Braiding:** Systematically braid surviving threads together — pairwise (`A×B`), triplewise (`A×B×C`), and **all-together** across pillars — stripping domain vocabulary (`Law 5` `Stage A→B`, zero smuggling) to test for **emergent higher-order invariants, failure-mode cancellations, and cross-domain value multipliers**. Subject every braid to falsifiable kill gates, matched nulls, and **destructive-interference checks** (honestly kill braids where mechanisms fight each other!).

## Verification (Mandatory before `[done]`)
1. Check exact byte sizes: `wc -c AGENTS.md SKILL.md` — BOTH MUST be `< 24,000 B`!
2. Run `agy plugin validate --strict $HOME/.gemini/config/plugins/aletheia-research` (must exit `0` / `PASS`).
3. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/.gemini/config/plugins/aletheia-research/rules/AGENTS.md --safety-scan` and same on `SKILL.md` (`0` leaks, `0` unix_home_path).
4. Append a 2-line entry in `$HOME/Projects/expedition/verification/AUDIT_LOG.md` with exact SHA-256s of modified files.
5. Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, byte sizes, SHAs, validation verdict) + `swarm_wait`.

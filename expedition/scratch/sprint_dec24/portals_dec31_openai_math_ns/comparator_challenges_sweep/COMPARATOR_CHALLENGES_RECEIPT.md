# Comparator Challenges Excavation Receipt
**Upstream:** `openai/math` (Dec 31), `lean/ComparatorChallenges/` — static analysis, no `lake build`.
## Deliverables
- `COMPARATOR_CHALLENGES_OPERATOR_ATLAS.md` — SHA256 `82f77144...dd72c`
- `verify_comparator_challenges_shadows.py` — SHA256 `3f577685...5dbb4`
- `SHA256SUMS.txt` — `sha256sum -c` PASS
## Inventory
504 `.lean` + 504 `.json` pairs (5,362,435 B). 0 custom `axiom`, 0 `admit` tactics, 504/504 `sorry` (expected). All JSON `permitted_axioms` = `[propext, Quot.sound, Classical.choice]`. `enable_nanoda`: 27T/467F/10 missing. 686 `theorem_names`.
## Shadow Verification (stdlib, exact `int`/`Fraction`, zero bare `assert`s)
- hygiene_parse (504 pairs): 2532 — PASS; balanced_ryser: 21 — PASS
- strong_thin_tree: 32 — PASS; amplitude_damping: 10 — PASS
- ball_packing: 15 — PASS; minimal_littlewood: 10 — PASS; covering_density: 15 — PASS
- **TOTAL: 2635 checks — PASS**
## 3-Mode Parity
`-I -B` / `-I -O -B` / `-I -B -W error`: all RC=0, stderr=0 B, stdout byte-identical. `PYCACHE=0`.
## SHA256
```
$ sha256sum -c SHA256SUMS.txt
COMPARATOR_CHALLENGES_OPERATOR_ATLAS.md: OK
verify_comparator_challenges_shadows.py: OK
```

# LPI-425 SOP-12 Registration + Door 1/3/4 + Door 4 Audit Receipt — 2026-12-29T13:35Z

**PI Directive (verbatim):** "lets reverse engineer this. instead of all this complicated maneuvering that we did to arrive at this pair of definitions, now that we know them, what if we start with them as the bedrock? as the base definition/assumption? where can we work our way to from this as a fundamental starting point?"

**Program:** axiomatic shtuka-first — `(ShtukaCondition, ShtukaOf)` as bedrock axioms, forward derivation (Axioms 1+5⇒6, `fixed_iff_feasible`, Dyck-like nonnegative-prefix jet walk, Tannakian $G$-shtukas, Scholze Gestalten/Cartier/Twistor-$\mathbb{P}^1$ bridge).

**New T⁰ portals registered:**
- Scholze `Jugendtraum.pdf` (69 pp., Last-Modified `2026-12-29T09:54:36Z`) SHA-256 `6d7e95abfee8d1224ce0c8243555dfe02827fadfaea371e49f58841913e226a0` — verified on disk; Footnote 6 p.15 cites `constantterm/gln`, relation open; fulltext `Jugendtraum_fulltext.txt` SHA-256 `f04cf33879e3...`.
- `lsernau/abc-lean` (Sernau + Claude single-tree Mathlib simplification; axioms `propext`/`Classical.choice`/`Quot.sound` only).

**Completed verified milestones recorded:**
- Door 1: `ShtukaLegsToy.lean` SHA-256 `23698e71c174...`, pure-`Init` Lean 4.24.0/4.36.0, 0 `sorry`, 18 audits, 3/3 R4 exact-$\mathbb{Q}$; `World.exists_packing` + mean-rigidity + cap-saturation `56/56`.
- Door 3: `DOOR3_BARE_OPERATOR_COMPUTE_BREAKTHROUGHS.md` SHA-256 `49cef2f8185f...`, 12/12 R4 exact runs (`nearSpan` jump `1/b`, singular error `⌈D/m⌉/D`, mixer error `1`, isolation `0` drift / 2,048 steps).
- Door 4: `ExtremalRigidityShtuka.lean` SHA-256 `5730b6097775d4e7d2e7797475901033adb6af2bd36475a1b8b6b2f62b80cd72`, `verify_extremal_rigidity_engine.py` SHA-256 `641b8685245482de93db62b8357ccf9c335ded4854abe757b771d978206220c2`; Lean 4.33.1 pure-`Init` `-DwarningAsError=true`, 0 `sorry`, `Family.rigidity` 0 axioms, 3/3 R4 `b93a44580dee`, $M_2$ height `25/2`, legs `9,930/9,930`, `quotient-lp` optimum `5`.
- Opus T⁰ audit: `OPUS56_ABSOLUTE_SHTUKA_LEGS_AUDIT.md` SHA-256 `8bb200e77c22...` (honest provenance: requested `claude-opus-5-6`, routed `claude-opus-5-5`; layers S1/S2/S3, F1–F9 $\mathbb{F}_1$ certificate, Liu `2612.0205` `VOCABULARY_ONLY_NO_BRIDGE` + `G3` cleared).
- `Foundation-0/aletheia#176` @ `0dfc1cc` (stacked on `#171`, R4 3/3 `67 passed / 336 subtests`, `apros 0/0`).

**Ledger writes (zero deletions, history preserved):**
- `cartography/PI_INBOX.jsonl`: `LPI-425` appended; 461/461 lines valid JSON; `LPI-425` unique.
- `cartography/PI_IDEAS_LEDGER.md`: `### LPI-425` section appended + `LPI-424` progress line (Doors 1/3/4 + Opus audit complete).
- `cartography/frontier_portals.md`: Scholze PDF + `abc-lean` entries with SHA-256 and Law-4 scope tags (`N0`).
- `cartography/EXPERIMENTATION_QUEUE.md`: row 153 `EXP-LPI425-AXIOMATIC-SHTUKA-FIRST` added `QUEUED`; row 149 `EXP-Q-LPI420-E-QWEN-28L-RSI-ZOO` closed `DONE / DO_NOT_PROMOTE` 1-for-1 (Stage-2 eval verdict disk-backed, `verdict_e.json` SHA-256 `66a52059...`).
- `verification/AUDIT_LOG.md`: SHA-256 receipt entry appended.

**Validation:** JSONL 461/461 valid; open WIP (QUEUED/IN_PROGRESS/READY/RUNNING incl. rows 150/151) = `25/25 <= 25` PASS (verified by explicit row scan).

# VERDICT: LPI425_AND_DOOR4_REGISTERED

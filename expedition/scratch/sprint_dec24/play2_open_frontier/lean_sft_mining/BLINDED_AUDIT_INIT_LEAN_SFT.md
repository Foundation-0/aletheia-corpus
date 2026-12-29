## VERDICT: PASS_WITH_CAVEATS

Blinded 7-gate independent audit of `init-lean-437-sft-v1` dataset and miner deliverable. Read-only on both targets; scratch directory used and fully cleaned up post-audit.

| Gate | Name | Result | Key Evidence |
|------|------|--------|--------------|
| 1 | Checksums, Clean Tree, Offline Loading | PASS | 59/59 dataset + 21/21 deliverable SHA256 OK (pre+post); zero `__pycache__`/`.pyc`/`.lake`/weights/bare `assert`; 1307/597/817=2721 rows; schema identical JSONL vs Parquet; 100% row parity; all 5 types in every split |
| 2 | Leak/Secret/Host-Path/Internal-ID Scan | PASS | 79 files scanned; 12 raw hits all benign: seal script blocklist regex (8), builder sanitization filter (1), relative project paths (3); zero username/token/project-code/host-path leaks |
| 3 | Prose Gate + Card Metadata | PASS | `verify_apros_gate.py --dupes --strict`: README.md 0/0, RUN.md 0/0; `card.md.in` is `.md.in` template (extension rejection expected, not a `.md` file); YAML frontmatter parses cleanly (license, task_categories, language, tags, configs/data_files all present); Riemann-8K cited as inspiration only ("No code or data from that project was used"); both source studies attributed |
| 4 | Structural, Split-Leakage, Reconstruction | PASS | Type distribution exact (553/443/501/671/553); zero theorem-ID overlap; zero module overlap across splits; zero forbidden axioms (`sorryAx`/`Classical.choice`/`ofReduceBool`/`trustCompiler`); zero `sorry`/`admit`/`native_decide` in gold; 2721/2721 byte-exact reconstruction vs source files; 553/553 repair rows have distinct non-empty buggy vs gold + non-empty diagnostics |
| 5 | Live Lean 4.37.1 Spot Verification | PASS | 10 stratified rows (2/type, all 3 splits, 3 repair); 10/10 gold reconstruct+compile RC=0; 3/3 repair broken files fail RC!=0 with error matching stored diagnostic; run under resource guard with lean pool |
| 6 | Miner Code R4 Parity & Tests | PASS | 6/6 unit tests pass in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `PYTHONDONTWRITEBYTECODE=1`; identical results across modes |
| 7 | Scope Honesty, Cleanup, Final Verdict | PASS | README makes zero training/generalization claims; explicit disclaimer "little evidence about performance with Mathlib"; no unmeasured speedup ratio; post-audit checksums 100% OK both dirs; scratch fully cleaned |

### Caveats

1. **Eim1Cert provenance**: README describes Eim1Cert as "a sealed project snapshot identified by its SHA-256 digest" (manifest SHA-256: `5fc123da...`). LubellRigidity has a full Git commit hash (`f8dc5e40...`) in its citation. If a public Git revision or PR hash exists for Eim1Cert, it should be added to the card before public upload for provenance parity. If Eim1Cert genuinely has no public Git history, the SHA-256 digest approach is honest and sufficient.

2. **Gate 2 `../` hits**: Three relative path references (`../work`, `../deliverable/miner/`) in RUN.md and build_init_lean_sft.py reveal internal project directory structure but no absolute host paths or usernames. Classified as benign; consider whether RUN.md should use placeholder paths before public release.

### Notes

- Exercise type names in data differ slightly from brief terminology: `proof_continuation` (not "continuation"), `proof_with_hints` (not "hinted proof"), `proof_repair` (not "repair"), `intermediate_lemma`, `full_proof`. Counts match exactly.
- Null/empty fields in data are by-design conditional fields (e.g., `broken_proof`/`diagnostic`/`mutation` only populated for `proof_repair` rows). All core required fields are 100% non-null across all 2,721 rows.
- Reconstruction schema is uniform across all 5 types: `prompt_prefix + completion + prompt_suffix` = original source file (SHA-256 verified).

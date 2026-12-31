# Flash polish receipt: eim1 metallic clock smith factors

All 11 P2 findings from the R1 blinded audit are fixed and the bundle is resealed.

1. Attribution: dropped the unverifiable video and Lean citations; added confirmed prior work (Schmidt 1980, Hama and Imahashi 1997, Ito and Rao 2005) and a what-is-new paragraph.
2. Prefix: README now explains `eim1` as the public study-series label; the nine filenames are unchanged.
3. Environment: all scripts check Python 3.10+, the runner also checks POSIX, and README documents the symlinked-path refusal.
4. Symlink guard: `bundle_directory()` lstat guard added to the three engines; symlinked script and root both refuse with exit 4.
5. Tautologies: removed the rational-count, cycle-population, and probe-bound checks; return rows now compare fixed classes with a fully enumerated residue kernel.
6. Probes: both engines enumerate all q^2 residue pairs at q=180,240,720,1440 and compare the kernel with the two-factor count (fault-injection tested).
7. Evidence: PYCACHE is now measured after replay; the unreachable crash_as_kill field and test are removed; kill-check labels are sealed per engine.
8. Exit codes: 0 pass, 2 math or bundle rejection, 3 certificate rejection, 4 environment refusal, 1 other; codes 2, 3, 4 observed live.
9. Timeouts: child limit 300s and outer replay limit 1200s replace the flat 90s.
10. AST scan: blocks eval, getattr and kin, dunder attributes except __name__, and exec or compile outside the mutation runner; 18 controls now.
11. Manuscript: replay scope states q<=4; symbols disambiguated (t, r, e, f; Smith factors renamed delta_1, delta_2); Theorems 2 and 3 gained displayed statements with hypotheses.

Verification: `--write` exit 0; all 3 modes exit 0 with empty stderr and identical stdout SHA-256 47c57783702fe962a3bf940f6a73afa628bb9573cfd6e6aa80702ecd884750cd.
Manifest `sha256sum -c`: 8/8 OK after every run. Read-only 0444/0555 copy: `--check` PASS with the same digest.
apros gate `--dupes --strict` on README.md and MANUSCRIPT.md: 0 failures, 0 warnings. PYCACHE=0. Zero host home paths, tracking IDs, em or en dashes, and spaced double hyphens across all 9 files.
Mutants: 34/34 semantic, 15/15 certificate, 6/6 crash controls rejected in both engines.

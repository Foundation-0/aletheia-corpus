# Fix receipt: cubic_surface_27_lines_albert_d4_lifting_obstruction (R1 reseal)
All audit findings closed (P1-1, P1-2, P2-1..P2-10); bundle resealed.
- P1-1 README.md: lead claim qualified "preserving the cubic norm" (lines 3, 17).
- P1-2 verify_bundle.py: match statements banned, ast.parse restricted to its one call site,
  .value limited to plain-Name receivers; 5 live negative controls (ast_rejections 76->81).
- P2-1: "reconstructs or directly verifies" (MANUSCRIPT.md:5, README.md:31).
- P2-2: crashes scored via rejection() before authentication; live misclassification controls
  prove crash_as_kill>0 fails closed; 11 exception classes (runtime_crashes 44).
- P2-3: huge-int, deep-nesting, unreadable certificates return CERT-REJECT in both engines
  (certificate_cases 25, certificate_rejects 50).
- P2-4: shallow asserts/count guards removed; 3 checker-expectation pairs replaced by datum
  mutations; primary re-derives stored EVEN_PROOF; all 17 pairs caught by math body (34 rejects).
- P2-5/P2-6: -O parity via --emit bytes vs CERTIFICATES.json and suite stdout across modes;
  oracle CLI/path/certificate scaffolding decoupled, zero shared code preserved.
- P2-7: start_new_session + os.killpg reaping, cancel_futures=True, descendant-sleeper control.
- P2-8: Tits 1966 (J. Algebra 4, 96-116) and Curtis-Wiederhold-Williams 1974 (LNM 418, 31-47)
  cited after web verification; simply-connected/adjoint scope stated.
- P2-9/P2-10: projective dims 52/62/53 listed (computation-verified); -K notation throughout;
  minimality claims scoped to deletion.
Counts: pairs 17, math_rejects 34, cert_cases 25, cert_rejects 50, crashes 44, crash_as_kill 0, wrongly_scored_crashes 2, ast_rejections 81, path_rejections 12, manifest_rejections 6.
3 modes (plain, -O, -W error) after reseal: exit 0, empty stderr, byte-identical stdout SHA-256 8c2d6e241cc2231a29e3d634f2502b8a7c86b64f112515974f6eadf914892293; 0444/0555 RO copy identical. SHA256SUMS.txt 8/8 LF-only OK; apros 0/0 on README.md and MANUSCRIPT.md; PYCACHE=0; 9 files.

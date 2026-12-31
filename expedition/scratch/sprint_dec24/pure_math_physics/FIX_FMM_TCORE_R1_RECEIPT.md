# FIX FMM Tcore R1 Receipt

P1-1 closed: AST scanner now blocks negative/non-constant `**`, `pow`, `round`, `Decimal`, `sys.float_info`, `os.stat`, float attrs (`st_mtime` etc.), and `json.loads` without `parse_float`. 23 live negative controls (was 13).
P1-2 closed: pairs 1, 2, 7, 13 redefined to inject identical conceptual errors in both engines. 28/28 semantic kills, 0 survivors.
P2-1 closed: 24 crash controls (6 classes x 2 stages x 2 engines: OSError, ValueError, TypeError, KeyError, IndexError, RuntimeError). crash_as_kill=0. Live self-check confirms crash-as-kill detection works (crash_selfcheck=2).
P2-2 closed: README narrowed to "recompute the complete numerical certificates from the manuscript tables." apros gate: 0 failures, 0 warnings on README.md and MANUSCRIPT.md.
Counts: 14 pairs / 28 mutants / 28 kills / 0 survivors; 14 cert cases / 28 refusals; 12 math + 12 cert crash controls; 2 cert-stage bypasses; 68 guards (36 path, 9 manifest, 23 AST).
3-mode stdout SHA-256: 211ecc9e8b4c56664b8d208f43e738a5013ad9957617067ee47828bc4f1d70f2 (exit 0, empty stderr, byte-identical across -I -B, -I -O -B, -I -B -W error).
RO copy (0444/0555) in /dev/shm: same stdout SHA-256, exit 0, empty stderr. Cleaned up.
8/8 SHA-256 manifest entries OK. PYCACHE=0. Exactly 9 files. Zero /home/ paths, zero model/vendor/CLI names.

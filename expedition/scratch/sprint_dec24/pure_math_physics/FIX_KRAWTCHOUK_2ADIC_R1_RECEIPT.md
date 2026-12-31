# Fix receipt: krawtchouk_zeros_exact_2adic_valuation R1

Audit verdict PASS_WITH_FIXES (P0:0, P1:2, P2:10). All 12 findings closed; bundle resealed.

- P1-1: both-even delta>=0 scope corrected and proven. delta>0: T_0 unique minimum. delta=0: T_0,T_1,T_2 all valuation 0, later terms >=1, three odd numerators sum to odd, so v2(K)=v2(C(n,k)) exactly and K!=0. New witnesses K(2,6,2)=4 and K(2,22,2)=188 (valuation 2 = baseline). Open cases restricted to odd-index delta=0 and both-even delta<0. MANUSCRIPT.md, README.md, CERTIFICATES.json and both engines updated.
- P2-7: both-even delta>=0 region verified exhaustively across the full grid in both engines: 668 triples, 0 counterexamples.
- P1-2: scanner bypasses closed. ast.Pow and pow banned (sources rewritten with bit-shifts and parity expressions); only `from fractions import Fraction` allowed (`import fractions` and re-exported modules banned); every json.loads/json.load requires a parse_float guard. Eight new live negative controls, 24 AST controls total.
- P2-1: manifest digest-mismatch and malformed-line negative controls added, 8 manifest controls total.
- P2-2: crash controls cover all 7 exception classes at both math and certificate stages, 14 per engine, 28 total.
- P2-3: timeouts raised generously, 300s outer subprocess, 60s per engine run.
- P2-4: distinct exits preserved through both orchestrators: 10 math-reject, 11 certificate-reject, 12 guard-reject, 13 timeout; child rejections propagate with label and code.
- P2-5: -O parity genuinely tested: both engines run plain and with -O inside verify_bundle and must agree byte-for-byte; mutator children inherit sys.flags.optimize.
- P2-6: summary values computed from live runs: counterexamples from engine counts, engines from actual runs, SHA-256 n/8 from the manifest check, PYCACHE from a filesystem scan.
- P2-8: README states the exact sufficient theorem and non-vanishing condition, defines every symbol on first use, boundary means delta=0.
- P2-9: manuscript cites Kummer 1852, Krawtchouk 1929, standard coding-theory background, Krasikov-Litsyn and Stroeker-de Weger on integer zeros; the 9 and 2k+9 constants explained.
- P2-10: split-fragment label denylist removed from public verify_bundle.py; only generic hygiene remains (host home paths, control characters, non-ASCII bytes).

Counts: theorem region 4236 (3040 odd-index delta<0 + 528 odd-index delta>0 + 668 both-even delta>=0) plus 8 high witnesses; grid 93665 coefficients, 1184 excluded zeros, 67632 normalized terms; both-even open delta<0: 484; witnesses 27; counterexamples 0.
Controls: 24 source mutants, 28 certificate rejections, 28 crash controls, 72 guard rejections (40 path + 8 manifest + 24 AST), crash_as_kill=0.
Validation: all 3 modes (-I -B; -I -O -B; -I -B -W error) exit 0 with empty stderr and byte-identical stdout, SHA-256 dae61b438f217621689123185c9b082ef1fec2915da5bb3ef97b51f533bfa13e; fresh 0444/0555 read-only copy in /dev/shm produced the identical digest with empty stderr and was deleted cleanly.
Seal: sha256sum -c SHA256SUMS.txt 8/8 OK, LF-only manifest with 8 entries; exactly 9 public files; apros gate --dupes --strict gives 0 failures and 0 warnings on README.md and MANUSCRIPT.md; PYCACHE=0; zero host paths, internal IDs, and model/vendor names; all files pure ASCII.

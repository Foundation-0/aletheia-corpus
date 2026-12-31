# Fix receipt: signed F3 Coxeter mark bundle, referee round R1

Verdict closed: P0 0, P1 5/5, P2 10/10. Bundle resealed and re-verified.

| Finding | Closure |
|---|---|
| P1-1 | Oracle builds W, F, F^-1 and the dual sequence; D and E from their definitions, pairing identity checked per basis pair, ordinary signs from omega-dual eigenvalues. |
| P1-2 | Hensel lifting for cube roots (oracle) versus brute force (primary); transvection order by iteration; sheet exponent pairs (i,e) under w -> zeta w derive both inertia controls; invariant margin count by enumeration. |
| P1-3 | Cohomology solves raw-vector cocycle constraints; cycles use transfer along cycles; margins verify equivariance on the generator-closed grid group. |
| P1-4 | run_group in both runners: pthread_sigmask, start_new_session, SIGTERM then unconditional SIGKILL on group and all descendants via /proc, subreaper, waitpid, PID-death verification; inner 30 s below outer 60 s; sleeper control uses the same helpers. |
| P1-5 | 15 paired mutants, 30 kills, 0 crashes, crash_as_kill 0, all 10 fields covered (F^-T dual, boundary subtraction, central -1, deck translation, iso, g^2 in H); parity-bucket mutant replaced; wrong scorer self-check on math and cert stages. |
| P2-1 | Divisibility hypotheses $3\mid j$, $3\mid d$, $3\mid s$ added where used. |
| P2-2 | Introduction now bounds the smallest orbit by three. |
| P2-3 | translation field redescribed as central-minus fixed dimensions. |
| P2-4 | geometry table marks node and plane lists as generated inputs, completeness from the proof. |
| P2-5 | Notation fixed: \mathrm{Sha}, (D_-,D_+), Delta_V. |
| P2-6 | Pinned per-engine tamper diagnostics, collect-then-assert, crash_as_kill across math and cert stages, wrong scorer on the cert stage. |
| P2-7 | Lint allow-lists math names, bans attribute calls and aliased builtins, minimum 15 pairs. |
| P2-8 | Context added: point Q with 3Q=P, no-quotient statement, x^3=t refutation target, Néron–Severi torus named. |
| P2-9 | Full Shepherd-Barron title, Milne I.4.20, README states Python 3.10+, runtime, 30 s and 60 s limits, wall-clock concurrent timing. |
| P2-10 | j=3 cohomology row added; branch rows cycle V types (2,10),(1,11),(1,1,1,9) giving Delta_V = 2,0,-2. |

Counts: paired_mutations 15, semantic_kills 30, semantic_crashes 0, crash_as_kill 0, certificate_tampers 10, path_controls 16, staged_crashes 4, cert_crash_controls 2, wrong_scorer_crash_kills 6, sleeper_pid_deaths 2, live_timeouts 1.

Gates: apros 0 failures 0 warnings; sha256sum 8/8 OK; 3-mode --check parity exit 0, 0 B stderr each; read-only /dev/shm replay exit 0, 0 B stderr; PYCACHE=0; exactly 9 files, no orphans.
Shared 4-replay stdout SHA-256 (three modes plus read-only copy): c8d475d58feea7c938e59e99fa55b417ce1848e1c8181a73db3b2bcfc50cfd30; certificate SHA-256: dabdc38ff43a8e8fa40d4b0a2763c29f73e3eefe21f7d16c4d6e9fb2e0423cef

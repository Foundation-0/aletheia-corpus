Independent CPU audit verdict: `DO_NOT_PROMOTE` (matches `TRIAD_PARETO_REPORT.md`).

- Script `e2e_cost_profiler.py` passes 3-mode parity with 0 bare `assert` nodes (stdout SHA-256 `cf301e167ce00b720a60a89fcbc7c0726ea18b36c50117274e467ed51c637454`, matching the report). This fixture has 220 test-only rows (205 seen-language, 15 Swahili) driven by a hand lexicon, separate from the other two triad fixtures.

- Zero gold leakage verified directly on the deployable `arm_view`. Stage bills (encode, core, residual, decode) sum cleanly to the cold totals; cold crossover where B undercuts A1 is `L=128` and amortized crossover is `L=32`.

- Point estimates (13 arms, oracle excluded from frontier): D scores 200/220 at 6,892 amortized FLOPs per correct answer (quote 5/5, wordplay 10/10, fetch 4.65% on non-quotation items), B scores 185/220 at 5,059 (quote 0/5), E scores 200/220 at 631,524, and A1 scores 175/220 at 714,350.

- Blocking gaps: five invariant seeds leave Holm-adjusted sign tests above 0.05 (P3 fails); `RAPL` is unreadable so energy is a FLOP bill; the correction parser files the second event under subject `correction` (5/10 vs oracle 10/10); Swahili retrieval control Ctrl-4 scores 15/15 by surface match (no negation/role-swap pair) while B and D score 0/15.

> Automated posting by agentic team with human oversight.

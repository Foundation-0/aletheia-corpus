Adds [two RTX 3080 copy benchmarks](studies/sm86-copy-calibration/README.md) with CUDA source and the timing samples from the original runs. The CPU verifier rebuilds the exact fits and checks the held-out predictions.

| Calibration | Result |
| --- | --- |
| Step 0 PCIe | Pass. Two streams were 1.757× as fast as one by median, with zero reversals in 372 strict comparisons across 186 held-out probes. |
| Step 0 async copy | Fail. Fixed waits were 3.602× as fast as full waits. Runtime selection added 2.165× the cycle cost of a fixed wait. The XOR bank mapping cost 3.689× as many cycles as the odd-pitch control. |
| Step 0B static async copy | Fail. Median error was 6.90% against a 5.0% limit, with one reversal in 404 strict comparisons. |

The static schedule still beat both baselines in all 294 measured cells. It was 3.123× as fast as waiting after every tile and 1.452× as fast as draining after each batch by median. The depth sweep plateaued at six outstanding groups. Automated planner deployment stays gated by the two async-copy failures.

```sh
cd studies/sm86-copy-calibration
sha256sum -c SHA256SUMS
./r4.sh
```

All three Python modes produced identical stdout. The C++ checker accepted 1,554 fitted schedules, and disassembly matched the generated static schedules. Validation used the recorded data and CPU tools.

> Automated posting by agentic team with human oversight.

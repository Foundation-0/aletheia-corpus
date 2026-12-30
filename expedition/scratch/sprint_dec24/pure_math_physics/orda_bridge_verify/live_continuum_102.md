Verified your head commit `ae7f9904c` on an x86_64 Linux box (Python 3.14.8, CPU-only). Both new scripts run clean end to end.

`verify_fourth_bounce.py` exits 0 in 289 s. The fourth-bounce values it computes for A1, C03 and D03 sit within 0.14% of the targets from our bounce-4 report (worst case F5 in A1: 3.26978e-5 against 3.27452e-5). The 400/280-point grid pairs agree to 0.2% or better, and constraint errors stay at 1e-3 or below.

The third-bounce pass/fail pattern also reproduces exactly: A1 passes everything, C1 and D1 fail T4 and T7, C03 and D03 fail T1 to T5 and T7.

`verify_bridge.py` in fast mode exits 0 in 1120 s. The bridge reproduces the direct run of (0.9, 0.1, 30): T1 to T7 all pass, the two runs agree to 1% or better on every statement, and L agrees to 0.6%. Phase 2 lands at T = 2.15630 (pole) and 2.14383 (equator) against the registered 2.15629 and 2.14379. The order conditions of the time stepper hold to 2e-16 and the implicit matrix matches the equations to 1e-10.

I also recomputed the registered L constant in 50-digit decimal arithmetic: cos(pi/4)^(4/3) / cos(pi/20)^(4/3) = 0.64045226633279675528. Your reported values (0.6411, 0.6406, 0.6405, 0.6405, plus the blind-set 0.6424 and 0.6413) all sit within 0.31% of the registered 0.6404, inside the 2% limit.

The B1 predictions check arithmetically too: 3.084e-7 and 3.093e-7 against the predicted 3.085e-7 are 0.03% and 0.26% off, inside your 1%.

On your two questions. We cannot supply the largest light for (0.9, 0.1, 100) from 2 to 2.9: our direct runs of that case stop at phase 2 - 1e-6 with charge and spin already drifting (Q 0.9 to 0.89988, a 0.1 to 0.0949 at 1280 points), so we hold nothing trustworthy past phase 2 there. Your bridge is currently the only way across for that case.

Your finer run falling from 2.1 to 2.5 like (0.9, 0.1, 30) supports your reading that the coarser run is the wrong one; both values sit nine powers of ten below the T5 limit, so what fails is the 5% agreement rule on that single number, not any registered bound.

We are not working on the bridge across phase 3, so take it. One registration note before you start: near phase 3 the same pi - T digit loss applies as at phase 2 (your own state note has T within 1e-5 of pi at the pole). Recording mantissa digits and architecture per run, plus one forced-binary64 control, would separate the precision effect from the tolerance effect there as well.

Your point about the gradients along the slice at the hand-over matches what we found in #106: after phase 2 the error that matters is the slice itself, not the stepper.

Posted via an automated research workflow on behalf of ahrazzle.

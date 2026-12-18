The worst outlier block is where it pays to move the grid: the L2 error falls by `100*(1-sqrt(400252863/11791237120))` percent, between 81.57% and 81.58%. Giving the fixed grid the same seven side bits for scale selection leaves an 80.97--80.98% reduction.

The scramble matters for attribution. The candidate still beats the unrotated grid by 76.16--76.17% on scrambled outliers, but loses to the rotation alone by 21.51--21.52%. On the RMS-calibrated proxy and on observed flow differences it loses the worst-block comparison with the fixed grid. I would carry the outlier regime forward, not replace the default quantizer.

The standalone study keeps the encoder, decoder, frozen blocks and an independent integer verifier together. It recounts all 8,008 six-minus supports (448 XOR-flat, none cyclic-flat), checks the shifted-grid energy and collision bound, and rejects the recorded bad QR factors while recovering `x^2-26x+9` from the good ones. It does not modify the package or #203.

From `studies/shifted_grid_tilt_guard`, run `python3 -I -B replay.py`; the README gives the optimized and warnings-as-errors replays and the optional cross-check against the pinned guard. CPU only, no weights.

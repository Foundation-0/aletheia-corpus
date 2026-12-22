# W31 Tidepool staging: incomplete

The clean mode, patch, build, three-arm smoke test, and 220-second command are not complete. Do not use the staging tree for an experiment.

A clean copy of Makefile and src is at /tmp/tidepool_v26d_stage. Its src matched the project tree on inspection. The prior staging directory was preserved under /tmp with a timestamp suffix. The original binary SHA-256 before and after was 01acba059cf8832b3746225d1b7cd24925854cd4ed1b26ff10ed80570c36e456.

Five consecutive invocations of the original binary with CUDA_VISIBLE_DEVICES empty and OMP_NUM_THREADS=4 each reported self-test-v2 PASS (279 checks). Complete output is in /tmp/w31_replay_1.log through /tmp/w31_replay_5.log. The fixed seed and fixture in the check do not establish that every computation is deterministic. The historical failure recorded no numerical values; these five passes cannot establish its cause or exclude an intermittent defect. No tolerance or seed was changed.

The existing v26_c_index maps bypass coefficients into V25_OFF_E0, while the v26 model disables TwinHead. Thus combining the existing bypass with TwinHead aliases and changes its parameters. A valid implementation requires separate bypass storage, gradient and optimizer state, serialization, and accounting. Matched dimensional random-null evaluation and runtime rank handling also need explicit implementation and verification. Existing v26 flags cannot establish the requested clean control.

No staged compilation, matched-dimension unit tests, 16-step smoke, throughput measurements, or orthogonality measurements were performed. No benchmark was run. No valid patch or ready-to-run experiment command is available.

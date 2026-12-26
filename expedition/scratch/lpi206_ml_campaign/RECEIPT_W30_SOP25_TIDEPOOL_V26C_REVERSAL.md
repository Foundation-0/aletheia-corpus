# W30 receipt

1. Reversal: confounded by TwinHead removal, v2.6 n-gram half-step/clamp and periodic OBD; causal attribution unproven. `src/v26_pilot.hpp:7`, `src/model.hpp:102`, `src/optimizer.hpp:103,126`.
2. Full: per-step B refresh and per-site projection cost are observed; higher R_ret does not establish better G5 accuracy. `src/optimizer.hpp:141`, `src/model.hpp:155,556`, `src/experiment.hpp:793`.
3. Flake: seeded centered difference failed once; recorded evidence does not establish root cause or justify a one-line fix. `src/self_test_v2.hpp:695-718`, W29 `guard.log:56`.
4. Proposed: OBD-off and block-frozen C with K=8, alone and combined, against paired controls; kill on orthogonality >1e-6, certificate violation, or failure of report quality gates.
5. No training, GPU, or Tidepool edits; em=0 en=0.

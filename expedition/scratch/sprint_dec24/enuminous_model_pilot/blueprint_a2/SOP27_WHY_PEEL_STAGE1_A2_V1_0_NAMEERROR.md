# SOP-27 · Blueprint A2 v1.0 · T1 implementation failure

The guarded run stopped after 34.654 s (exit 1). After extracting WikiText features, the fit worker called `gpu_peak` at line 733. At `pilot_a2_stage1.py:644`, `NameError: name 'validate_peak' is not defined` stopped execution before readout training. No calibration, search, held-out scoring or measured Zoo evaluation occurred. The external directory contains only start and failure records. See [traceback](checks_gpu/stage1_error.log).

The port retained the A1 helper's callers in GPU capture and offline replay but omitted its definition. CPU dry-run and Zoo fixtures bypassed these paths. The failure provides no transfer evidence.

Before freezing v1.1, restore the finite, positive peak check with the pinned 6.5 GiB ceiling. Check every scope, cross-module reference and internal call signature including GPU-only paths, exercise the peak boundary and serialize the complete search trace on CPU. Use separate worker receipt files so library stdout cannot corrupt JSON.

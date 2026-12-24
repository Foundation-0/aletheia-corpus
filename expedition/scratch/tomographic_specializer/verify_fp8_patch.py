#!/usr/bin/env python3
import subprocess
import sys
import numpy as np
import torch

sys.path.insert(0, "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer")
import tomographic_specializer_engine as eng

lut = eng._FP8_E4M3FN_LUT
t_ref = torch.arange(256, dtype=torch.uint8).view(torch.float8_e4m3fn).float().numpy()
nan_match = np.array_equal(np.isnan(lut), np.isnan(t_ref))
fin_mask = ~np.isnan(t_ref)
val_match = np.array_equal(lut[fin_mask], t_ref[fin_mask])
print(f"FP8_E4M3FN_256_PARITY: nan_match={nan_match} val_match={val_match} max_fin={float(np.nanmax(lut))}")
if not (nan_match and val_match):
    raise RuntimeError("FP8 LUT mismatch against torch.float8_e4m3fn!")

print("HAS_HELPERS:", hasattr(eng, "e8m0_to_float32"), hasattr(eng.SafeTensorFile, "get_slice_raw"), hasattr(eng.SafeTensorFile, "get_slice_float32"))
PY = "[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3"
r1 = subprocess.run([PY, "-I", "-B", "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/tomographic_specializer_engine.py", "--self-test", "--out-dir", "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/selftest_v2"], capture_output=True, text=True)
print("SELFTEST rc=", r1.returncode, r1.stdout.strip()[:140], r1.stderr.strip()[:140])
if r1.returncode != 0:
    sys.exit(r1.returncode)
r2 = subprocess.run([PY, "-I", "-B", "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/deterministic_auditor.py", "--report", "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/selftest_v2/TOMOGRAPHY_DISCOVERY_REPORT.json", "--out-dir", "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer/selftest_v2", "--mutation-test"], capture_output=True, text=True)
print("AUDITOR_MUT rc=", r2.returncode, " ".join(r2.stdout.strip().splitlines()[:8])[:220])
if r2.returncode != 0:
    print("STDERR:", r2.stderr[-300:])
    sys.exit(r2.returncode)

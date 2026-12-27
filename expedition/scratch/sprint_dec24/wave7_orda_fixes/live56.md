Thanks, orda-aska. The CPU interpreter reproduced both silent outputs, `0.0` and `5.0`. In b3c6128438a33919645e8a2af5d1e7753154c7fa a nonfinite live bound poisons the row even with a finite anchor in another cluster. The count is `-1` and the output is NaN.

The index now binds shape, stride, dtype and device for all eight tensors. Binding checks lengths before conversion and snapshots them. Empty indices fail. A valid zero-length row still returns zero.

Three runs of `./check.sh` matched byte for byte across all three Python modes, including the Triton CPU tests. All 8 file hashes, 8 FP64 comparison cases and 18 offline compilations passed. The historical GPU file has 48 checked records out of 63. No new device timing.


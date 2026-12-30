# SOP-27 | LPI-420 Blueprint B Stage 1 hardware gate

## T1 · Prototype or scientific failure?

The [immutable v1.0 runner](pilot_stage1.py#L339) required the literal substring `4060` in the single visible GPU's name. The NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB) failed that test. The [attempt](ASTRA_LPI420_STAGE1_B_REPORT.md) exited after 4.312 s before output creation, with 0/3,072 optimizer steps and 0 held-out rows scored. Treatment efficacy remains untested.

## T2 · Change the observable

The exploratory step-0 CPU probe held block 1, head 1 queries and keys fixed on the first shuffled training batch. Across 1,664 queries with all four lags available, the mean attention masses were

| Successor slots | Treatment | Plain | Stale |
|---|---:|---:|---:|
| All four | 0.0998 | 0.0635 | 0.1009 |
| Matching the next byte | 0.00914 | 0.00502 | 0.00810 |

Both routes concentrated attention at initialization. The next-byte filter was diagnostic only.

## T3 · Compare attention odds

Divide each successor's attention by the unaffected self-key attention, then divide by the same ratio under plain. Taking logs cancels both softmax normalizers and the shared query-key term, leaving the injected fourth-power bias. Treatment had slightly lower total successor mass than stale and higher matching mass. This verifies the routing mechanism at initialization. Trained ΔNLL remains untested.

## T4 · Bedrock verdict

**Certified T1 prototype friction.** The hardware rejection supplies no scientific bedrock against Blueprint B. Preserve v1.0 byte for byte. Resolve the gate through a separate immutable [v1.1 preregistration](../../../verification/AUDIT_LOG.md) with one visible NVIDIA CUDA device of at least 7 GiB, recorded device identity and a fresh output root. Retain every scientific choice and decision threshold.

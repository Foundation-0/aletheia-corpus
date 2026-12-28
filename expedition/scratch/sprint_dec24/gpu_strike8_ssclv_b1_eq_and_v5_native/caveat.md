### Scope of the shared weight reads

Each packed matrix uses one kernel across the whole block. Its threads reuse the same weight pair at every position. This statement concerns the operations in the kernel. The measurements do not count physical memory transactions.

The uncompressed adapters and state update retain single-token calls. With random inputs to the 77 actual maps, ordinary batched multiplication changed 1,611,108 of 51,814,400 outputs. All 38 down projections and the state update differed at every tested width. These differences are a separate check of the proposed optimisation.

One missing pass has 782,708,736 bytes of packed projections and 94,371,840 bytes of these serial matrices. The output layers add 948,658,176 and 44,040,192 bytes respectively. The implementation therefore falls short of reading every matrix only once. The inventory reports tensor bytes in the checkpoint, separate from access counts.

# W14-A · Peel 7 · What changes the answer, and why did Q improve?

[LPI-210 · Peel 6](SOP27_WHY_PEEL_W13A_CHANGED_CODE_AND_PREFIX_Q.md) · [Probe](scripts/probe_w14a_unembed_scalpel_and_q_inversion.py) · [Results](w14a_results.json) · [Receipt](RECEIPT_W14A.md)

**The digit-to-spoken subtraction result needs both components at the tested gain.** The full h23 digit contrast steers B and I to the target word on 30 and 48 of 150 trials. Each component alone scores zero. The combined margin shift exceeds the sum of the isolated shifts by 2.818 and 3.988 logits. In reverse, even a contrast orthogonal to both the raw and gain-weighted answer rows can steer a few digit outputs. This rules out a single explanation based on the amount of energy along the unembedding.

**The corrupted readout is already repairable before MLP23.** With prefix deletion still active, replacing y23 reproduces every native ADD prediction, errors included. Restoring six h23 coordinates recovers 5 of 13 and 4 of 9 losses. Layers 0–11 contribute most of the loss in the three-band experiment.

**The same edit weakens B/I subtraction and strengthens Q subtraction.** B and I lose confidence on 31/32 each. B’s narrowest surviving margin is 0.00504. Q’s seven corrections all displace the same token, `1`. Removing the value contribution on opposition sites recovers the exact seven. Removing opposition at just the two operands instead drops Q to 17/32. The operator and the first sixteen layers deserve particular attention.

All pairs are B then I. These are finite interventions on three specific checkpoints. The [T4 ledger](#t4--certificate-ledger) separates observed effects from mechanisms that remain unresolved.

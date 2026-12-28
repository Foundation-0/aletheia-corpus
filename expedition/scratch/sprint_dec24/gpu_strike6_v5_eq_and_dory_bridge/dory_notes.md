## Why a better third pass still changes the continuation

Rank 128 had the best isolated agreement. Rank 256 gave the lowest text loss and KL. Both fit a correction to the third state. The small network used 128 hidden units and a GELU activation. All timings use rank 256.

The fixed graph produced 19.42 tokens per second. The margin rule reached 20.42. The stress rule reached 20.85 but kept just 36 of 384 generated positions. No rule cleared 20.5 with high agreement.

To measure feedback, each policy ran again with the fixed graph's outputs as inputs. The margin rule missed five tokens on those prefixes. With its own prefixes it missed 214. For cosine the counts were four and 118. The first cosine disagreement came at position nine of prompt one. Both other prompts matched throughout.

All nine mismatches for the two conservative rules on fixed prefixes occurred on tokens that ran all four passes. A correct early token can still leave a wrong state for the next step. On this trace the distinction matters more than the immediate accuracy of the bridge.

The alternating exit control holds the input and bridge schedule fixed. Copying third pass attention keys and values alone flipped one of the next 64 full predictions. Freezing the fourth pass convolution and recurrent state alone flipped ten.

The model has three fourth pass attention cache pairs and 22 other recurrent tensors. The control isolates those two groups on one 128 token sequence. It does not assign every live error to one group.

The probe and cached quality rows cover different test positions. The probe starts from a fresh beginning token. The cached rows cover four blocks of 128 targets after a prefix. Timed generation uses three other prompts. Peak memory in the timing table covers decode only.

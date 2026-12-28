## Why raw perplexity and teacher agreement differ

On Qwen, grouped v5 scored 8.478 PPL and 132.60 tokens per second. It beat NF4 on all five checks. The five speeds ranged from 131.96 to 133.72. Both formats kept dense embeddings. Version 5 used 4.263 bits per projection weight. The sign vector already in the input transform carries the inverse activation scale, so the change adds no kernel launch or vector read.

Qwen used the same 4,096 test targets as the earlier benchmark. Scoring the head in batches of 32 and resolving tied tokens can affect the last digits. Version 5 won seven of eight windows against NF4. On Gemma, grouped v5 won 26 of 32 windows covering 16,384 targets. These are small samples from different texts.

Let p be the teacher distribution, y the observed next token as a one-hot vector and Δz the change in logits after quantisation. Subtracting the two log probabilities gives an identity for each prediction.

```text
change in text loss = KL(teacher || quantised) + (p - y) · Δz
```

The residual column gives the last term in nats. For Qwen, NF4 cost 0.00708 more KL than adaptive. The residual fell by 0.01612, giving a net gain of 0.00904 in text loss. For Gemma against v4, the corresponding numbers were +0.01144 and −0.02850. Against BF16, NF4 paid 0.31453 KL and gained 0.38713 through the residual. That explains its 0.07260 lower mean loss.

### Tests of the mechanism

* Qwen NF4 reduced the average logit spread from 2.939 to 2.904. Adaptive reached 2.906. Matching the teacher’s spread at every position left NF4 ahead of adaptive by 0.071 PPL. The ratio column averages the teacher spread divided by the candidate spread across positions.

* Gemma NF4 increased the spread from 2.817 to 2.917 while raising entropy from 1.025 to 1.134. A single shrinkage factor cannot account for both observations. Validation temperature fitting put BF16 ahead of NF4 by 1.768 PPL and v4 ahead by 0.267. Grouped v5 reached 55.775, ahead of all three.

* Replacing group scales with row scales raised Qwen NF4 PPL from 8.643 to 9.276. On Gemma it lowered PPL from 172.391 to 169.565 while doubling KL. NF4 and v4 already used groups of 64 in the original comparison. Group size alone cannot explain their ordering.

* Restoring high activation columns switched the Qwen ranking between NF4 and adaptive. The same intervention left Gemma NF4 ahead of v4 on raw PPL. These columns matter, but the experiment does not identify a single cause across models.

We also summed squared column errors weighted by mean squared validation input. This estimate ignores correlations between channels. On Qwen, the top 1% accounted for 60.59% of v4’s weighted error and 7.87% of v5’s. On Gemma those shares were 37.39% and 16.83%. The repair rows use extra precision and are excluded from the joint gate.

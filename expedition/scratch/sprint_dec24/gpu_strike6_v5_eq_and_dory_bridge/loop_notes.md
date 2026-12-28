Each model has 15,273,984 parameters and saw 3,145,728 training tokens. The same seed produced the same batch sequence in all three arms. Each speed and efficiency ratio compares a rule against the same model at four passes. The tables give means and sample standard deviations across three seeds.

The standard arm rose from 82.53 PPL at four passes to 147.96 at eight. Arm B stayed at 83.05 and C stayed at 83.23. Their depth stability came with a small increase in mean four pass PPL relative to A.

Arm B passed both rules on every seed with no test flips and all 3,072 generated tokens intact. The strict rule checked pass three on seeds 11 and 22 and pass two on seed 33. That difference accounts for much of the variation in speed. The 0.5% rule checked pass two throughout and reached 1.863 times the speed.

Arm C passed the 0.5% rule on all three seeds. It kept 3,068 of 3,072 live choices at 1.883 times the speed and 1.878 times the tokens per joule. All four differences occurred at the end of one completion on seed 22. Its strict rule kept all 3,072 positions but fell short at 1.140 times the speed.

The small models often repeated tokens. Each seed generated 16 short completions. These numbers measure agreement with the fixed decoder on those prompts. They do not measure how useful the text was. The strong step cap also leaves little room for later passes to improve the model. A separately trained two pass baseline would answer a different question about training efficiency.

The gate checks the hidden state once at the selected pass. The table reports validation and test flips out of 4,096 each and live matches out of 1,024. A rule can be exact on validation and still change a generated sequence. Each timing includes the host decision and one vocabulary projection per token.

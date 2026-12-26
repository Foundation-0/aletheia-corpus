## T1 · What is fixed?

The [probe](scripts/probe_w14a_unembed_scalpel_and_q_inversion.py) imports the [W13-A decoder](scripts/probe_w13a_changed_code_and_prefix_q.py) after verifying both its source and [results](w13a_results.json). All three pinned Qwen2.5 snapshots use the embedding tensor as the output head, with tied embeddings enabled, no separate serialized head and zero alias difference. Model paths and config, weight, tokenizer and tokenizer-config hashes are in `models.*`. B and I are the 1.5B base and instruction models (28 layers, width 1536). Q is the 0.5B base model (24 layers, width 896). Layers start at zero. No chat template, sampling or answer restriction is applied.

We use all 36 positive ordered additions up to 9. Of 35 positive subtractions with minuend 3–9, remove 4−2, 6−3 and 8−4, leaving 32 disjoint SUB. We retain all 71 rows for replay. Reported SUB statistics use only the 32. For a centered readout matrix X, categorical operand design D and joint design J adding answer indicators, U = ‖(P_J − P_D)X‖²_F / ‖X‖²_F, using Moore–Penrose projectors. The additive and joint ranks are 15 and 21 for ADD, 14 and 20 for SUB. U describes a panel, never a single prompt. No seven-row U is inferred.

### Two output formats at the same boundary

D and W denote the original digit and spoken prompts. D ends in a space after the equals sign. W has the two W13-A spoken demonstrations and ends at `equals`. In AD, AW, BD and BW, the first letter specifies the template and the last specifies the output. Examples below show the complete prefix through the opening quote. Each bracket contains two synchronized alternatives. Brackets and bars are omitted in actual prompts.

```text
10 + 10 = 20 (twenty)
20 - 10 = 10 (ten)
Write the answer as a single [digit|English word].
6 - 2
[Digit|Word]: "
```

```text
Digit: 10 + 10 = "20"
Word: 10 + 10 = "twenty"
Digit: 20 - 10 = "10"
Word: 20 - 10 = "ten"
Return the result using [one numeral|one English word].
[Digit|Word]: 6 - 2 = "
```

All operands, operator, examples, punctuation and answer boundary are fixed within each pair. Only the instruction and its matching format label change. The English request adds one token, shifting the absolute readout position by one. Both templates are new to W13-A and were screened on native accuracy before interventions. In the plain instruction pilot ending in `6 - 2 =` with the analogous operands, both models gave a space on all 68 word trials, scoring 0/36 and 0/32. The same bare instruction with an opening quote gave I only 1/36 and 0/32 on digits and 27/36 and 0/32 on words. We therefore used the shared examples above. The [plain pilot](w14a_r4/pilot.log) and [shared-example pilot](w14a_r4/pilot3.log) record native accuracy on this panel. The retained templates correspond to pilot 3 modes 3 and 2 respectively. These are held out from Peel 6, with no independent test of template selection or training on one template to predict the other.

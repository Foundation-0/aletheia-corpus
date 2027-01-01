# A small model but a strong agent

Ajax is a fine-tuned Qwen 3.5 9B. It is better at searching the web, reading pages and files, and calling tools through the Odysseus harness, and it runs entirely on your own hardware.

9B

parameters, small enough to serve from a single GPU

26.2 → 54.7%

GAIA score, from the untuned base in the stock OpenClaw harness to Ajax: +13.5 points from the Odysseus harness (26.2 → 39.7%), then +15.0 from training (39.7 → 54.7%)

4-bit

A smaller version with little loss: 52.2% on GAIA, against 54.7% at full size (−2.5 ±4.3, within the margin of error). BrowseComp 35.3%, WideSearch 49.3

Where the gain came from

020406026.2+13.5+15.0+28.5harness + training54.7%GAIAaccuracy8.0+5.0+18.0+23.0harness + training31.0%BrowseCompaccuracy32.3+12.0+7.0+19.0harness + training51.3WideSearchitem F1

Base model (ablated Qwen 3.5 9B, no training) in OpenClawOdysseus harnessTraining (weights)

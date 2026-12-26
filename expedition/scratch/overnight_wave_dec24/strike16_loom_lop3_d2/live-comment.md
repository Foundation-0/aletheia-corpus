[siliconcordat/loom#14](https://github.com/siliconcordat/loom/pull/14) measured the cost of converting bits to floats between layers on an RTX 3080 Laptop GPU. Keeping the same network packed cut the time for 1,024 images from 78.36 to 31.30 us and raised sustained efficiency from 214,269 to 961,279 images/J.

The two-gate path took 24.37 us against 24.20 us for three gates. It missed the strict speed target in both runs. All 35,192 two-gate tables and 65,536 Shannon tables matched the CPU.

The four-bit counter used five LOP3.LUT instructions and zero spill bytes. At 2^24 counts it reached 391.11 billion counts/s, 5.55x the byte sum rate and 0.988x the packed adder rate. On Fashion-MNIST, two gates led at equal width and one gate led at equal instruction budget.


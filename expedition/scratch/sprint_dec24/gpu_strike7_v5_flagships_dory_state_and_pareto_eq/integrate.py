from pathlib import Path
result="""**Gate 3 PASS for fused batches of 2,048. FAIL at batch one and 512.** With zero flips across 6,144 paired predictions, adaptive inference delivered 1.313× to 1.319× speed and 1.313× to 1.322× tokens per joule over fixed four. Every easy example used two passes and every hard example used four. The single-query speedups were 1.210× to 1.215×.

On the synthetic test, all three adaptive models solved 1,024/1,024 hard cases at overall PPL near 1.0001. The shallow controls solved 52, 53 and 47 at PPL near 4.02. The larger batch was an engineering follow-up after earlier timing misses. This finding concerns aggregate throughput on independent programs. It does not establish a single-stream generation speedup of 1.25×."""
p=Path('notes.md')
x=p.read_text().replace('TRACKING_VERDICT',result)
p.write_text(x)
p=Path('head.md')
x=p.read_text().replace('VERDICTS',Path('verdicts.md').read_text().replace('TRACKING_VERDICT',result).strip())
p.write_text(x)

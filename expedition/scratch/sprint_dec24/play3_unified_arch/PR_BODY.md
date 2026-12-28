## What this adds

The [graph-conditioned inference experiment](https://github.com/Moissanite-Labs/weft-loom/issues/61) tests two CUDA decoders against the same typed memory. On three- and four-hop questions, the frozen 4B baseline answered 9/32 correctly. The hybrid answered 32/32 at 0.899× baseline throughput.

## Record (experiments/, audit/, incidents/)

- Question. Does exact composition survive fresh entity names and live edits, and what does it cost per answer?

- Status. Pilot on one RTX 3080 Laptop GPU. Five rewires averaged 2.8125% across 64 multi-hop questions. Most rewired paths had no unique endpoint.

- Preregistration. The brief fixed the decision thresholds. The implementation and corpus sizes were not preregistered.

- Rerun from the experiment folder with Python 3.12, SM 86, the external v4 checkpoint and the host guard described in the README.

```sh
python3 -I -B -m unittest discover -s tests
python3 -I -B src/verify.py
bash run.sh mixed
bash run.sh core
python3 -I -B src/corridor.py
python3 -I -B src/score.py
```

- Limits. The graph gets typed facts and supplies the label. A fifth neural pass alone solved the swap task. The integer alphabet gate failed on all 202 codebooks.

- [ ] Row added to experiments/README.md
- [ ] Raw output committed or linked with SHA-256

Uncontrolled laptop. Board only, excluding CPU and RAM. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Disclosure

Codex wrote the integration and tests, ran the guarded benchmarks, and drafted the record. The package includes the per-query decisions and NVML samples without model weights.

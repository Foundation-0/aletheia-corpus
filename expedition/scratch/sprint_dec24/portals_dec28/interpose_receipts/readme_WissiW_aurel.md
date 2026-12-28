# Aurel

Aurel is a compact Othello AI whose learned evaluation weights (`weights/aurel.q8`) fit in `19,452 bytes` (`19.00 KiB`). It evaluates positions with 4 steps of an INT8 damped ray-Green differential equation on an 8x8 board (zero MLPs, zero lookup tables), paired with host PUCT search, an `sm_120` Tensor-Core CUDA batch kernel, and an exact endgame solver.

![Aurel v1.0 vs Egaroucid: 19.00 KiB vs 34.85 MiB learned weights, 51.20% over 2,000 unseen Othello games](assets/aurel-v1-launch-card.png)

## Sealed 2,000-Game Match Result & Hardware Disclosure

`weights/aurel.q8` (`SHA-256: a4c566ff5e87becccba6cb5a5d852366d7f3c92b87c614cd58f4ff2b1c272527`) was frozen before generating `1,000` fresh canonical 8-ply openings (`seed = 20261228`, 16-way symmetry-disjoint from all development suites). Each opening was played twice with colors reversed (`2,000` games total) at `35 ms/move` with opening books disabled on both sides.

Equal clock is not equal hardware:
- **Aurel v1.0:** NVIDIA RTX 5080 GPU (`sm_120`, 4 blocks/SM 3-term Ozaki FP16 Tensor-Core PDE kernel, `~1.31M` midgame `evals/s`, `~52,000` MCTS visits/move) + Ryzen 7 9800X3D host PUCT + exact endgame root solver (`<= 22` empties).
- **Opponent:** 16-thread `Egaroucid L20` (`Egaroucid -gtp -quiet -nobook -t 16 -movetime 35`, `35 ms/move` search on Ryzen 7 9800X3D, `36,547,114-byte` / `34.85 MiB` pattern table `eval.egev2`).

| Suite | Games | W - D - L | Score (`50%` = even) | Paired 95% CI | Aurel Moves <= 35.0 ms |
|---|---:|---|---:|---|---:|
| **Sealed qualification match** | `2,000` | `962W - 124D - 914L` | **`51.20%`** (`+48` net wins) | **`[50.051%, 52.349%]`** | `51,233 / 51,234` (`99.998%`)* |
| **Solver-off pure-neural check (`--exact-empties 0 --no-mpc`)** | `200` | `91W - 22D - 87L` | **`51.00%`** (`+4` net wins) | `[47.892%, 54.108%]` | `5,043 / 5,043` (`100.0%`) |

*\*One move out of `51,234` (`0.002%`) took `39.10 ms` (`0` search playouts, static fallback) during an OS background CPU spike in Slice 4; Slices 1-3 had `0` overruns across `38,388` moves.*

![Detailed 4-slice score breakdown, zoomed 95% paired CI, and solver-off ablation](assets/aurel-v1-match-card.png)

## Verify All 2,200 Games in 2 Seconds (No GPU Needed)

`scripts/verify_match.py` uses only the Python 3 standard library. It verifies the byte size and SHA-256 of `weights/aurel.q8`, replays every single move of all `2,000` qualification games and `200` solver-off games from the initial 4-disc board under World Othello Federation rules, verifies paired color-swaps against `matches/unseen_1000_openings.txt`, and recomputes the score and paired 95% confidence interval:

```bash
python scripts/verify_match.py
```

## Build & Reproduce

CPU build and full workspace test suite (no CUDA toolkit required):

```bash
cargo build --release --no-default-features
cargo test --workspace --no-default-features -- --test-threads=1
```

CUDA Tensor-Core build (`sm_120` Blackwell by default; set `CUDA_ARCH=sm_89` or `sm_90` for Ada/Hopper):

```bash
CUDA_ARCH=sm_120 cargo build --release
```

Run a paired GTP match against Egaroucid at `35 ms/move`:

```bash
python scripts/match.py \
  --openings matches/unseen_1000_openings.txt --pairs 1000 \
  --time-ms 35 --strict-ms 35 \
  --a "target/release/aurel gtp --model weights/aurel.q8 --loops 4 --threads 16 --batch 336 --time-ms 35 --exact-empties 22 --mpc --host-mcts --wave-mode snap168" \
  --b "Egaroucid -gtp -quiet -nobook -t 16 -movetime 35"
```

## How Every Byte of `aurel.q8` (`19,452 B = 19.00 KiB`) Is Spent

Instead of storing multi-megabyte phase-indexed pattern lookup tables (`eval.egev2` is `36.5 MB`, `1,879x` larger), Aurel evolves a `338`-channel complex-like wave state `(u, v)` across the 8x8 board for `K = 4` untied damped PDE steps with `D4` symmetry-tied 8-ray Green propagation, zero MLPs, and zero LayerNorm:

| Component | Representation | Bytes |
|---|---|---:|
| Header, step scales, damping `(gamma, omega)`, phase gates | Magic `CRBNQ8v9` + FP16 scalars | `454 B` |
| Input encoder (`5` tactical bitboard planes -> `338` channels) | INT8 + per-channel scales | `2,366 B` |
| `K = 4` untied `D4`-symmetric ray-Green PDE operators | Low-rank (`r = 12`) INT8 factors | `16,272 B` |
| Policy + dual WDL/margin value readout + 1-ply tactical epilogue | INT8 + FP16 readout | `360 B` |
| **Total `weights/aurel.q8`** | **`19.00 KiB` (`19.45 KB` decimal)** | **`19,452 B`** |

## Selected Ablations on Held-Out 400-Game Unseen Suite (`35 ms/move` vs 16T Egaroucid)

| Experiment | Size | Result (`/ 400g`) | Outcome |
|---|---:|---|---|
| FP32 CUDA baseline (`31,161` visits/move) | `19.00 KiB` | `46.75%` (`174W-26D-200L`) | Search-limited |
| Dynamic contempt utility (`--dyn-utility`) | `19.78 KiB` | `15.25%` (`27W-7D-166L` / `200g`) | Rejected (minimax backup distortion) |
| 4-ply root shortlist (`--shortlist-4ply`) | `19.00 KiB` | `41.75%` (`78W-11D-111L` / `200g`) | Rejected (`-8 ms` PUCT budget tax) |
| **`sm_120` 4-blk/SM Ozaki Tensor-Core kernel** | **`19.00 KiB`** | **`50.75%` (`189W-28D-183L`)** | **Kept (`+66.7%` visits -> `51,945/mv`)** |
| Intra-wave dedup / `D4` eval cache / `StateTT` | `19.00 KiB` | `49.38%` / `50.62%` / `49.88%` | Rejected (overhead > hit savings) |
| **Super-teacher DAgger + 3-way WDL corridor soup (`Aurel v1.0`)** | **`19.00 KiB`** | **`51.25%` (`193W-24D-183L`)** | **Frozen for 2,000-game gate (`51.20%`)** |

## Credits & Community Inspiration

Aurel is a clean-room MIT implementation shaped by open experiments shared across the Othello and tiny-physics community:
- `Nyanyan` (Takuto Yamana, [`Nyanyan/Egaroucid`](https://github.com/Nyanyan/Egaroucid)): open-sourcing the world-champion Egaroucid Othello engine.
- `@cirnosad` (Koro, [`evaccorp`](https://github.com/evaccorp)): kicking off the tiny-physics challenge and warning off pure self-play.
- `@Elitedes5` (Delise): boundary-only wave math and weight pruning.
- `@fabrisiq`: tiny pair layers and equation extraction.
- `@Revedelune9`: sub-KB Othello engines and direct weight math.
- `@jrl351`: root + ply-1 GPU batch warmstart.
- `@cirnohappy`: training for win rate over raw disc margin.
- `@doutorjoaovitor`: contracting fixed-point loops.
- `@smochinesp`: looped transformer policy vs value split.
- `@whyarethis`: bounded spherical memory math.
- `@kayh_online` and `@BoopysnekY`: early zero-bulk physics Othello replications.
- `@cMinh08907988`: in-cache GPU kernel benchmarks and open credit note.

Thanks also to [Hermes Agent](https://github.com/NousResearch/hermes-agent).

*If you are credited here and prefer a different handle, link, or removal, open an issue on this repository.*

## License

MIT License (`LICENSE`). All code and `weights/aurel.q8` in this repository were written and trained clean-room from scratch.

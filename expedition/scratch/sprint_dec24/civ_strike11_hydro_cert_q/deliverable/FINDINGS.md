# HydroCert-Q findings

HydroCert-Q checks four water hammer claims for engineers reviewing a discrete 1D method of characteristics (MOC) model. An independent Python checker verifies rational bounds on every stored node and step. Head H and gauge pressure head H minus elevation are in metres of water.

## 1. Penstock closure
On the 12 km penstock, adding the Joukowsky rise to the initial valve head gives 82650/109 m, below the 780 m limit. Adding it to the reservoir head gives 89050/109 m, above both simulated peaks. Both peaks exceed the limit by more than 25 m.

| Reaches | First valve breach | Peak step | Peak H in the 24 s run |
|---|---|---|---|
| 20 | Step 23 at 11.5 s | 40 | 805.3878 to 805.3879 m |
| 40 | Step 44 at 11 s | 80 | 806.1434 to 806.1435 m |

## 2. Pump trip and column separation
The liquid model with cavitation disabled stays below 210.11 m pressure head for all steps on both grids, even though it permits pressures below vapour. With the vapour clamp, the pump exceeds its 250 m rating after the first cavity closes. Collapse and peak occur at different steps.

| Reaches | Pump cavity opens / closes | First pump breach | Peak H at the pump within six transit times |
|---|---|---|---|
| 16 | 3 / 37 | 66 | 324.0959 to 324.0960 m at step 67 |
| 32 | 5 / 75 | 131 | 323.8787 to 323.8788 m at step 133 |

## 3. Two closures of the same 96 s duration
For the 8 km gravity main with eight reaches, wave speed varies by ±5%, friction by ±15% and reservoir head by ±3%. Across the entire box, the linear run reaches at least 212471/2048 m above reservoir head at the valve. Closing to 22% opening at 16 s limits the rise everywhere to 35805/1024 m for all steps. The minimum margin above vapour is at least 567361/102400 m.

The reduction is at least 20123/30353 (66.29%) above reservoir head. Relative to the initial valve head, it is at least 44.17% within each cell and 41.45% across cells. The linear window ends one step after the cell's latest closure. It gives a lower bound. An exploratory floating-point search suggested the knee. Its optimality remains open.

## 4. Sensitivity to knee timing
At nominal data with 16 reaches, delaying the knee from k/65536 to (k+1)/65536 seconds changes the verdict over 160 s. For k = 3786679, peak H crosses 127.5 m. For k = 4040963, minimum pressure head falls below −10 m while H stays below 163 m. The margins near these thresholds are 15 to 24 micrometres of head. These pairs establish no discontinuity.

## Scope and reproduction
Each wave speed has its own time grid. The bounds apply only to the discrete model. They give no error estimate for the continuous PDE and exclude 3D fluid-structure interaction. Cavity spikes and timing thresholds can depend on the grid. [Methods](METHODS.md) gives the equations, horizons and assumptions.

From this directory with CPython and its standard library, the full audit checks 291,598 node samples, 261 mutations in each pin mode and 10 controls. The verification digest is `2b19d73e221d14bfb90b7ae205ef2be41b068a02625906f4ea51abc88aaff9cd`.

```sh
export CUDA_VISIBLE_DEVICES=""
python3 -I -B verify_hydro_certs.py
python3 -I -B run_all.py
sha256sum -c SHA256SUMS
```

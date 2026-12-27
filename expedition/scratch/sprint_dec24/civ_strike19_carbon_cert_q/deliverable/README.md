# CarbonCert-Q

CarbonCert-Q lets researchers check temperature, sorbent loss and energy bounds for a model of direct air capture. The bed binds CO₂ from air, then releases it under heat and vacuum. A separate Python program checks four certificates using integers and exact fractions.

In one test a zone reaches at least 115.132 °C while the mean across six zones stays at or below 94.926 °C. In the climate tests, removing water before heating saves at least 27.76% of the heat demand. Including electricity for pumping and air flow reduces the guaranteed saving to 0.21%. [FINDINGS.md](FINDINGS.md) gives the exact bounds.

## Run the checks

Run these commands from this directory on Linux with Python 3 and `sha256sum`. The programs use the standard library and CPU workers started with `fork`. They run offline.

```sh
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
sha256sum -c SHA256SUMS
python3 -I -B run_all.py
```

`run_all.py` checks the file list and hashes before and after the run. It scans the Python syntax trees, regenerates all five JSON files in a temporary directory and compares their bytes. It requires identical verification and mutation reports under `-I -B`, `-I -O -B` and `-I -B -W error`.

| Command | Effect |
| --- | --- |
| `python3 -I -B verify_carbon_certs.py` | Checks the four files in `certs/` against their inputs and `PINS.json`. |
| `python3 -I -B mutation_tests.py` | Checks the originals, changes individual claims and inputs, then tests faulty solvers and verifier checks. |
| `python3 -I -B carbon_engine.py` | Replaces the four certificates and `PINS.json` in place. |

## What the certificates establish

**1. A mean can hide a hotspot.** The wall stays at 88 °C. Heat and oxygen move between adjacent zones. Each zone has its own wall conductance and air leak. Oxidation consumes oxygen and releases heat. Higher temperature speeds up oxidation. The verifier bounds the six-zone mean through 10,084 s and separately checks a model that treats the bed as one zone.

The first 98 °C crossing can occur anywhere in an eight-second interval. Both cooling tests start from bounds covering that interval. Air supplies fresh oxygen as it cools the bed. An inert sweep at the same flow and inlet temperature keeps the peak below 99 °C. The pre-evacuation example changes both initial oxygen pressure and leakage.

**2. Two close leak rates give different outcomes.** The tests use slower gas uptake than the first example. They share a 12,672 s horizon. The lower rate keeps all zones below 105 °C with a loss below 1/50000. At the higher rate a zone exceeds 115 °C and loses at least 1/1000 of its sites. The relative interval width is 389/100190. The proof leaves the behaviour inside that interval open.

**3. The staged cycle removes water before heating.** The reference cycle heats the loaded bed directly with a 95 °C wall. The staged cycle adjusts the cold vacuum purge to humidity and the hot wall to ambient temperature. It sheds at least 83/200 of the water before heating and recovers 3/5 of eligible sensible heat, the energy needed to raise temperature.

The grid spans 30% to 75% relative humidity, 12 to 32 °C and leak rates from 0 to 1/50000 s⁻¹. Each of 25 humidity and temperature pairs uses a trajectory bound over the full leak range. The verifier then bounds air flow and pumping separately for the two leak intervals. It checks the volume and every shared face of the resulting 50 cells.

**4. Each climate has an energy floor.** For each humidity and temperature pair, the verifier covers 20 temperature intervals and six CO₂ pressure intervals. It bounds how much CO₂ can leave the bed and how much heat and work that requires. The smallest floor is 4881/1000 GJ equivalent per tonne. The largest difference between a staged upper bound and its local floor is 2527/500 in the same units.

## How the bounds work

The model tracks temperature, oxygen pressure, adsorbed CO₂ and water, and cumulative damage in each zone. Water uptake follows a capped GAB isotherm, a curve relating water loading to vapour pressure. Water on the sorbent increases the CO₂ loading in the Langmuir model. Each loading approaches its local equilibrium at a fixed rate within a stage.

Two temperature-dependent oxidation reactions share the oxygen supply. Both generate heat. Only one damages active sites. Its accumulated rate per initial site gives a dose `L`. The fraction lost is `1 − exp(−L)`, which cannot exceed `L`.

The engine bounds exponentials by a series on a small interval and repeated squaring. The verifier uses powers of two and a separate series with a tail bound. Both keep the low and high ends of each interval on the safe side using integer arithmetic. Fractions in JSON are reduced strings. Zone and cell indices are integers starting at zero.

For the hot tests, adding a multiple of oxygen pressure to temperature cancels the reaction heat in the combined balance. The verifier checks when this change preserves the ordering of trajectories. It then checks quadratic upper or lower curves over whole time steps. A sustained temperature bound and the oxygen balance give the minimum loss during runaway.

For the climate tests, the verifier checks how fast each edge of a range must move to contain the solution throughout a step. It includes isothermal adsorption, the cold purge, hot release and cooling in the staged loss budget. The dry product purity bound counts residual air and air entering during collection. It assumes water condenses out.

### Reading the energy figures

Energy is per tonne of net CO₂. Heat includes warming the sorbent, shell and retained water, releasing CO₂ and vaporising water during the hot stage. Heat recovery on the dry bed cannot exceed the heat available during cooling. The model draws cold evaporation heat from the surroundings and reports it separately in `cold_latent_max`. It charges electricity for pumping that vapour.

Equivalent energy adds 5/2 times the electrical work to the heat demand. The verifier computes each saving from its own bounds. The engine adds separate margins to the energy figures and the saving it publishes. Dividing two published energy limits can therefore give a weaker result.

### Which cycles the floor covers

The floor applies to cycles with the specified sorbent, air loading limits, fixed hot CO₂ pressure from 3/2 to 100 kPa and maximum wall or bed temperature from 70 to 110 °C. The cold bed ends at most 5 °C above ambient. The hot wall and bed finish within 5 °C of the maximum. Recovery cannot exceed 3/4.

Cold water activity, the effective fraction of saturation, stays at least 1/20. Hot activity stays at most 1/24. The hot loading rate times contact time is at least 24/5. These conditions force some water to leave during heating. For the remaining water the bound uses the cheaper of cold removal and carrying it into the hot stage.

The work bound takes the larger of reversible ideal-gas separation work and the specified blower and compression work. This avoids counting compression twice. Pump efficiency is 5/6. Cold vapour starts at or below ambient water partial pressure and is compressed to saturation. A floor need not be attainable, so the difference gives an upper bound on possible improvement.

## What to trust

`verify_carbon_certs.py` imports only standard library modules. It fixes the input digests independently, solves from the physical inputs and checks the direction and tightness of every numerical bound. It recomputes the staged energies used in the floor comparison and checks that the two certificates agree. Its cache holds results of its own calculations.

Pinned checks also require the released answer digest. Unpinned checks accept a new digest for the changed body while keeping the same physical problem. The tests recompute digests for all 501 mutations. Separate controls disable checks temporarily to show which faults they catch. The manifest checks the integrity of all 11 other files. It is unsigned.

## Model limits

The examples use assumed parameters without plant calibration. The model prescribes CO₂ and water pressures and resets adsorption conditions. It does not simulate progressive changes in heat transfer or sorbent properties with age. The loss bounds over 10,000 repetitions are 19.73% for the lower leak exposure and 0.031% for the staged cycle, provided each repetition meets the same assumptions.

The hot tests cover their stated exposure periods. They give no operating limit or emergency procedure for a real bed. The energy comparison excludes plant services outside the specified cycle and does not establish a minimum for other capture technologies.

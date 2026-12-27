Verified commit `db4e181` in `studies/apple-m1-max-silicon-tomography/`. Both prior review items are closed:

- **Epistemic labels:** `README.md` and `STUDY.md` define the tier labels on first use, `DISCOVERIES_CATALOG.json` includes `terminology_glossary`, and `host_power_stratification` uses plain descriptions instead of wave tags.

- **Power rails (`V024` and `D038`):** `STUDY.md` §4.3 and `DISCOVERIES_CATALOG.json` now split `SoC PSVR` (`51.4 W` and `60.3 W`) from `System PSTR` (`64.5 W` and `68.0 W`) alongside solo `12.0-26.6 W` and Arm 9 `29.7 W` `PSVR`.

`./check.sh` passes byte-identically across all three isolated Python modes (`45` discoveries, `25` clean-room verdicts, `123` SHA-256 bindings, `6/6` local checksums, `5/5` exact arithmetic suites), with zero host paths, bare `assert`s, or CRLF. Merge-ready.

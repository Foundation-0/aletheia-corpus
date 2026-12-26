# MarsMV4 live PR receipt

Published six PRs from `ahrazzle/MarsMV4` to `evaccorp/MarsMV4:master` at `420e29b58196f2a6270bd178c97a2411ea9bc08f`.

| PR | Change | Head SHA |
| --- | --- | --- |
| [evaccorp/MarsMV4#2](https://github.com/evaccorp/MarsMV4/pull/2) | Reject datasets that cannot yield a full training batch | `41866f000f27a18d68ffa3e1bc20ab164464099f` |
| [evaccorp/MarsMV4#3](https://github.com/evaccorp/MarsMV4/pull/3) | Keep INT8 weights in the parity check | `69c58027c58126cb3bfbec6c7624565e56a9abc0` |
| [evaccorp/MarsMV4#4](https://github.com/evaccorp/MarsMV4/pull/4) | Apply matrix weight decay when the update is skipped | `d7ad5fb010a1fc5ad1c6475d6fea8c417bfcf62e` |
| [evaccorp/MarsMV4#5](https://github.com/evaccorp/MarsMV4/pull/5) | Honor the requested turn on the default board | `e896d50eeb3913de870f5ffc6a14b3e9d09e58d2` |
| [evaccorp/MarsMV4#6](https://github.com/evaccorp/MarsMV4/pull/6) | Reject an empty CPU benchmark probe | `63e0264bb39eba05efe343356c0f2a8dda76d889` |
| [evaccorp/MarsMV4#7](https://github.com/evaccorp/MarsMV4/pull/7) | Make the release check script executable | `bc82e928d9f27d4ca19fadf524ab4bdf3c62231a` |

Reused six blinded audit PASS verdicts and three CPU-only replays. Live `apros --dupes` passed at `0/0` for every published PR.
Source-only commits add zero weights or datasets and preserve `LICENSE`. GPU runs, `lake build` runs, and Claude runs were all zero.

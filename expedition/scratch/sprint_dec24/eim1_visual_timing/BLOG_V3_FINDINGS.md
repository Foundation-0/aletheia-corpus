# Blog V3 findings: post 05, timed dial and rest of the archive
- **Commit:** `04755023326d7513f7ac47778f9754264783d2ec` on `content/blog-eim1-bronze-dial-and-other-artifacts`, parent `f194310`. Pushed and live in the open PR [Foundation-0/math0#351](https://github.com/Foundation-0/math0/pull/351). This file and `PR_BODY_DRAFT.md` are local records.
- **Figures:** 35 in post 05 (25 kept + 10 new), 59 on the blog. `site/js/heroes.js` needed no change.

| Fig. | Name | Independent check in `scripts/test_heroes.js` |
|---|---|---|
| 26 | `dial-linearizer` | 65/29/23 and 65/44/41 cycles; 6,048/6,048 sorted programs; fewest fences by full search |
| 27 | `buffer-knee` | closed form = least fixed point on 2,160 machines; 199/810 and 652/652 |
| 28 | `half-duplex` | legal on 384; buffer law by full search 72/72; six gain rows; 24 -> 18 by search |
| 29 | `carry-avalanche` | 542 of 5,000 streams, 537 cured by a lead of at most 7; forward = backward |
| 30 | `twin-summaries` | 9 and 0 clashes over 159; first box twins at 13 (4); PTE pair; Thue-Morse k = 1..6 |
| 31 | `bank-trap` | all strides 1..66 on both maps; 15.33/15.36; pigeonhole; odd stride = 0 |
| 32 | `draw-order` | stroke order = program order; same 28 strokes; 16 moved |
| 33 | `text-dial` | archive hashes of the blank grid and all 108 dials; 23 broken by three ties |
| 34 | `halo-squares` | quarter-squares; exact 110/255 and 0.3543 |
| 35 | `seed-gap` | minimum 7,576,300 at step 68; denominators 68, 537; 188 shared by enumeration |

**Gates**
- `node scripts/test_heroes.js`: `test_heroes: 59 figures, 19757 checks passed`; 10/10 damaged figures rejected.
- `scripts/test_build_blog.py`: `Ran 36 tests ... OK`, in a venv with `scripts/requirements-site.txt`. System `python3` exits 1, `build_blog: missing packages`.
- `scripts/build_blog.py`: `wrote 6 posts with 59 figures`, no warnings; browser: 0 script errors, 0 formula errors, 0 broken in-page links.
- `verify_apros_gate.py --dupes`: post and PR draft both `PASS`, `0 failure(s), 0 warning(s)`. Added lines: 0 em dashes, internal IDs, home paths or banned terms.
**Differs from the brief:** (1) `N > B and 2B <= B_c` is sufficient, not an exact boundary. (2) The 72/72 grid checked here (a<=6, b<=4, P<=3) has 6 exceptions; the source grid has 7. (3) `OTHER_ARTIFACTS_WHYPEEL.md` section 6 lists other Holm values; the post uses the receipt's. (4) 542 and 338 late streams come from two generators. (5) The Lean optimality proof assumes reads in tile order; Lean was not rerun.
**SHA256SUMS**
```
fc80ccf60a3b7cd737673d82777ff11ce121c29f2e1313ad2a4fd5b141d146b7  content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md
d97d48a74aed93870612a91de4abb6edf3fd010b6dd408fbf259975b07a1edd6  content/blog/INDEX.md
8bf258b828b71ea4a63ce0cc7e338ab88ae72c519acbf9f04eb6608633567438  scripts/test_build_blog.py
56aabd037868704a2af71b52e0956c598ba100bd2a14c74187c61ffe15ebf913  scripts/test_heroes.js
ff1f1f46abe25a1a45b532ba2c20bcdb34a713b90a1cc18c8fa39efc88e317c8  site/js/heroes/bank-trap.js
e257dfa021366c032650cb8a33d111804b8c228a02a303f045e2b6971e84857a  site/js/heroes/buffer-knee.js
d43817c6e28712a8e965a9373bc5640df368e4146a68b96ac845c4a44130d4f0  site/js/heroes/carry-avalanche.js
cc9162bdba2d9eb2c5756db976e55e38d99f4730a8623379dbbaae369a7cca14  site/js/heroes/dial-linearizer.js
a793944a5ada129f4877d067665f846597e86956178e8868e8039f15fa647c50  site/js/heroes/draw-order.js
62d92219c3679a1d5e5adb24f64e1bf72d4f29b0598cc79027510014127d2c7b  site/js/heroes/half-duplex.js
09e2317f2469d607d5949b8367c17ca13aac54ee5a13093537b84539555e6b54  site/js/heroes/halo-squares.js
996f724f4c7f5e2b6ebfff8d3ec1b61e4b8817e86f26ba5177f018c0691b00b9  site/js/heroes/seed-gap.js
ce45da557b7f0588103bbdc18839878b68600556caf4d9705bb0515fa8b2ecef  site/js/heroes/text-dial.js
a8313bcad72844639f47a762e59f8b484ba310c5b7d00cfd27a3c27216ccf4b3  site/js/heroes/twin-summaries.js
```

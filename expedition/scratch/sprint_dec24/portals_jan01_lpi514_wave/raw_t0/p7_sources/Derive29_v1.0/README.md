# Deriving 29 Standard Model parameters from one (or zero) in LdGS, v1.0 (1 January 2027)

Jaroslaw Duda, Jagiellonian University. All versions: doi:10.5281/zenodo.25867382. The main paper: doi:10.5281/zenodo.25397022

paper/     the article (PDF, TeX, figures)
graphic/   page 1 as an image, and a wide graphic for posts
code/      all programs; `python3 run_all.py full` repeats every number (about 30 minutes on two cores), without `full` about 15 minutes
code/results/   output of the programs in a clean folder; check.txt has the comparison with the text (597 of 597)
code/data_vector.csv, code/covariance.csv   the 23 numbers besides v, computed and measured, and their covariance
CHANGES.md the full list of changes since version 0.1

Needs python3 with numpy, scipy, matplotlib, and gcc.

Programs for Sec. 8, one and zero, and the second route for the down quark
- level.py      one level above the tensor: the spinor of a 4x4 frame, norms of the turn of one plane, the cube, the smallest current of a spinor, the three waves on a sphere, a frame as lengths, angles and hidden turns, the vacuum tensor under it, the turn of three planes that the tensor makes (Secs. 3, 4, 8)
- locked.py     N channels on a line: stiffness, spectral flow; slips of N locked phases, exact levels against exp(-sqrt(8) N) (Secs. 5, 8)
- darkcount.py, darkcount96.py   how many dark tens the forces and the masses count (Sec. 8)
- beads.py      the factor in front of the dark energy for a line of grains and six other cuts (Sec. 8)
- nonumber.py   all 24 numbers with 1/delta^2 = 96 and the factor (4/pi)^2; the chance that one of the cuts hits (Secs. 6, 8)
- feedback.py   two turns of a coloured wave that act on each other: the repair of the down quark (Sec. 6)
- onezero.py    all numbers for delta = 0.102153 and for 1/delta^2 = 96 side by side, and how little the mass of the dark doublet matters (Table 7, Sec. 8)
- ksens.py      how sharply the neutrinos test the form of K, what may change it, and errors of the steps for the angles (Secs. 4, 5)
- fig_level.py  Fig. 8

More programs
- icons.py, poster.py   page 1 (writes poster.tex from the computed numbers)
- strongcp.py   the two-loop flavour traces of the strong CP phase for our matrices, and how well the up quarks have to be aligned (Sec. 3)
- ends.py       the end of the line at 1 + delta, what H cancels, the squares of c (Sec. 4)
- fixby.py      which five data fix the five numbers of K, and what follows from them (page 1, Sec. 4)
- condbits.py   what Eq. (7) says beyond the powers of delta, in bits (Sec. 4)
- asked.py      digits of delta, Higgs mass with and without the dark doublet, life of the proton, ratios of light quarks, quarter of a winding
- zero.py       K written as two turned states of spin 1 (the hint in Sec. 12)
- rounds89.py   the sums of squared charges, Eq. (11) with the full matrices, what Y^-2 does, the product without v (Secs. 6, 8, 9)
- loops.py      what the loops of matter add to the strength of the forces (Sec. 8)
- qwen.py       the exact 9, T H_Lambda, the spread of gamma, the classes of Q8


Main programs
- running.py     measured masses and couplings up to v_R (Standard Model, two loops, three for the strong force)
- above.py       from M down to 173 GeV: forces, top, parts of the top's partner, neutrino factors, heavy W
- model.py       lengths, the matrices K and Q, light masses and mixings, neutrinos
- fit.py, low.py, final.py, export.py   chi^2, values where they are measured, the rows of page 1, the two csv files
- fast.py        chi^2 for any matrix K
- kdata.py, kchoice.py, kchance.py, krobust.py   the five numbers of K, other rules for the quarks, the price in bits, other data and errors
- stretch.py, waves.py   Eq. (8) with random waves; simple waves that fail
- carriers.py, share.py, structure.py, struct_rel.py, common.py, form23.py, versions.py, last.py   forces without matter, shares, structure, Koide, theta_23, Table 3, the dark doublet
- vclock.py, eon.py, finite.py, turns.py, line.py, critical.py   v from the twist, the best rate, an eon that ends, waves on a line, the critical point
- count.py, index.py, balance.py   the last number as a count
- blind.py, scan.c, scan5.c, scan18.c, relations.py, bits.py   blind searches and the price
- check.py       compares every number of the text with a fresh calculation

run_all.log is from a run of all programs from a fresh unpack, without `full`, on 1 January 2027: no failed step, 580 of 580 checks, and the same output as in results/ (but for the 1000 made-up matrices in place of 4000). After it ksens.py was added, and poster.py, fig_social.py and check.py were changed and run again (run_after.log).

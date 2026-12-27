Thanks, orda-aska. The general speedup and conflict-free claims do not hold. In e817fc673f887d444f74643caaf2023623184889 matching 2-opt on both buses cuts the isolated L3 EDP ratio from 3.3477x to 1.9997x. Refitting both with boundary costs gives 1.3860x with a shield. With adjacent groups S8 loses on area-EDP, at 0.7949x against matched six-wire coding and 0.9389x against fixed Sign-Gray.

Gray order flips the isolated winner to offset coding on both histograms. At stride 64, base 64 is two-way. Only 2,048 of 32,768 bases are one-way. The README now limits the base rule to the tested strides and corrects the rounding.

Three CPU runs of `./check.sh` matched across all three isolated Python modes, including the escape round trips and six synthetic traces. All 3 file hashes passed. The original transmission order and device timings remain unknown.


# Status

**Work in progress.** The verification is not finished. No conclusion about the certificate should be based on it.

<!-- BEGIN summary -->
State of 31 December 2026: **328 of 866 conditions** (38 %) are proved on the data of the certificate. Stages 1 to 5 are complete. Stage 6 is partly complete. No condition of stages 7 to 14 is proved.
<!-- END summary -->

The numbers refer to the version of the program under development on that day. Its source code is not in this repository yet.

## The stages

<!-- BEGIN stages -->
| stage | content | status | proved / total |
|---|---|---|---:|
| 1 to 3 | [Mesh, parameters and weight functions](STATUS.md#stages-1-to-3-mesh-parameters-and-weight-functions) | complete | 133 / 133 |
| 4 | [Structure of the stored fields](STATUS.md#stage-4-structure-of-the-stored-fields) | complete | 102 / 102 |
| 5 | [Bounds for the second model](STATUS.md#stage-5-bounds-for-the-second-model) | complete | 55 / 55 |
| 6 | [Coefficients of the quadratic form](STATUS.md#stage-6-coefficients-of-the-quadratic-form) | partly complete | 38 / 52 |
| 7 | [Polynomial models on the cells and pointwise estimates](STATUS.md#stage-7-polynomial-models-on-the-cells-and-pointwise-estimates) | computation in progress | 0 / 55 |
| 8 | [Approximation of the forcing fields and generators](STATUS.md#stage-8-approximation-of-the-forcing-fields-and-generators) | computation in progress | 0 / 14 |
| 9 | [Quadratic form of each cell](STATUS.md#stage-9-quadratic-form-of-each-cell) | implemented, not yet run | 0 / 130 |
| 10 | [Row tests, symmetry plane, unresolved labels and exterior](STATUS.md#stage-10-row-tests-symmetry-plane-unresolved-labels-and-exterior) | computation in progress | 0 / 115 |
| 11 | [Forcing fields and generators](STATUS.md#stage-11-forcing-fields-and-generators) | computation in progress | 0 / 45 |
| 12 | [Residual and adjoint fields](STATUS.md#stage-12-residual-and-adjoint-fields) | computation in progress | 0 / 68 |
| 13 | [Elimination and count of negative directions](STATUS.md#stage-13-elimination-and-count-of-negative-directions) | computation in progress | 0 / 64 |
| 14 | [Final inequalities](STATUS.md#stage-14-final-inequalities) | implemented, not yet run | 0 / 33 |
| | **all** | | **328 / 866** |
<!-- END stages -->

The number of conditions does not measure the amount of work. The largest computations belong to stages 11 to 13.

## How the conditions are counted

The conditions are the fields of the Lean hypothesis `CellSystemCondition` and of the structures that it contains, together with 22 conditions on the base point of the elimination ([README.md](README.md#how-it-relates-to-the-paper-and-to-the-other-repositories) names the version of the Lean text). A field whose content is another structure is not counted itself, unless it also makes a statement of its own; the fields of that structure are counted.

- A condition is one such field, for one kind of object to which it applies. If a field is required of two different objects and is verified for them separately, it counts twice.
- Most conditions are statements about all cells, all labels or all parameters. Each of them counts once.

## When a condition counts as proved

A **run that counts** satisfies all of the following:

- it used the data of the certificate, and the checksums of the files that it read agree with the list of checksums that belongs to the data set;
- it was made with the present version of the program, or its result has been carried over as described in the next section;
- the results on which it relied count as well;
- it reported the condition as proved, and no other run that counts reports the opposite.

A **trial** is a run on the data of the certificate that was made with an earlier version of the program or outside the final sequence. A trial shows that a test can succeed on these data. It is reported below, but it does not count. A test on **constructed data** uses small artificial data. It checks the program and says nothing about the certificate.

## Results of earlier versions

All conditions that are counted as proved were established with earlier versions of the program, not with the present one. Such a result is carried over under these rules:

- A program compares the data, the settings, the files and the statements on which the result depends with the present version.
- Where a file on which the result depends has changed, the old and the new text were compared, and the change was judged not to affect the result. This judgement is a reading of the two texts. No test confirms it.
- Any further change of such a file makes the judgement void.

The comparison therefore has to be repeated as the program develops. In a later version, which is not finished, 33 of the 328 conditions do not count until it has been repeated for them.

## Terms

| term | meaning |
|---|---|
| profile | the approximate solution, in similarity variables, that is stored in the data of the certificate; it depends on 48 real parameters in a box |
| second model | a simpler field close to the profile, which replaces it in the quadratic form |
| residual | what remains when the profile is inserted into the equations; it would be zero for an exact solution |
| quadratic form | the form in a perturbation of the profile that has to be bounded from below |
| coercivity | the lower bound for the quadratic form by a positive multiple, here 3/50, of a squared norm of the perturbation, after finitely many directions are fixed |
| cell, mesh | a rectangle in the variables (r, z); the mesh consists of 2,548 cells |
| exterior | the region outside the mesh |
| label | a pair of integers that numbers a Fourier mode in the angle and in time |
| resolved, unresolved label | a label that is treated by matrices on a cell, or one that is not |
| weight functions | the functions with which the parts of the quadratic form are weighted |
| adjoint fields | 48 stored fields with which the 48 parameters are controlled |
| forcing fields | 48 stored fields that enter the equation for the perturbation as forces |
| generators | 48 stored fields that define the finitely many side conditions on the perturbation |
| elimination | the successive removal of unknowns from the joined matrices of all cells, by which the negative directions of the quadratic form are counted |
| base point | an admissible perturbation that the Lean statement requires for every parameter; here it is always the zero perturbation |
| receipt | the record of a run, see [README.md](README.md#how-the-verdict-is-formed) |

## The stages in detail

### Stages 1 to 3: Mesh, parameters and weight functions

<!-- BEGIN stage 1 to 3 -->
**Status: complete. Proved: 133 of 133.**

| part | conditions | proved | held in a trial (not counted) |
|---|---:|---:|---:|
| mesh and parameters | 82 | 82 |  |
| weight functions | 51 | 51 |  |
<!-- END stage 1 to 3 -->

**What is verified.** The cells do not overlap, and the unknowns on neighbouring cells fit together. The parameter box and the periods are admissible, and the constants have the values that the Lean statement requires (coercivity 3/50, weight 1000 of the side conditions). The weight functions are piecewise polynomials in suitable variables whose pieces join smoothly. They are nonnegative and have the required symmetry and decay, and they are constant or flat near the origin where this is required.

**Done.** All conditions are proved.

**Remaining.** Nothing except the confirmation for the final version (see [below](#what-must-happen-before-the-verdict)).

### Stage 4: Structure of the stored fields

<!-- BEGIN stage 4 -->
**Status: complete. Proved: 102 of 102.**
<!-- END stage 4 -->

**What is verified.** The stored coefficients define fields with the required smoothness, periodicity, symmetry and decay, and the second model is divergence free. The profile, its pressure and the adjoint fields in the Lean statement are the fields built from these coefficients. Checksums bind the later stages to the same fields.

**Done.** All conditions are proved.

**Remaining.** Nothing except the confirmation for the final version. One further condition, which this stage shares with stage 11, is counted there.

### Stage 5: Bounds for the second model

<!-- BEGIN stage 5 -->
**Status: complete. Proved: 55 of 55.**
<!-- END stage 5 -->

**What is verified.** Upper bounds hold for the vorticity of the second model and its gradient at all points, angles and times. Upper bounds also hold for each of its Fourier components, with their gradients, vorticity and vorticity gradients. With these bounds the pointwise conditions on the weight functions are satisfied; among them are a bound for a ratio of weights and positive lower bounds for certain frequencies.

**Done.** All conditions are proved. The bounds were computed on 35,015 pieces.

**Remaining.** Nothing except the confirmation for the final version.

### Stage 6: Coefficients of the quadratic form

<!-- BEGIN stage 6 -->
**Status: partly complete. Proved: 38 of 52.**

| part | conditions | proved | held in a trial (not counted) |
|---|---:|---:|---:|
| weights as they enter the form | 33 | 33 |  |
| choice of unknowns eliminated in advance | 5 | 5 |  |
| lower bounds for the coefficients | 14 | 0 | 14 |
<!-- END stage 6 -->

**What is verified.** The weights, in the form in which they enter the quadratic form, satisfy the conditions of regularity, positivity and decay with the coercivity constant 3/50. The coefficients of the quadratic form that are made from the weights and the bounds of stage 5 are valid for every resolved label and for the unresolved labels coupled to a cell. Every other label is covered as well, and all coefficients lie above stated lower bounds. Five conditions concern unknowns that may be eliminated in advance. The program chooses no such unknowns, and the five conditions hold for this reason.

**Done.** The conditions on the weights and on the choice of unknowns are proved. In a trial the remaining 14 conditions held. The same trial left open 732 tests of a table of coefficients that stage 7 uses. They belong to none of the 14 conditions, but the verdict requires them. They passed later in a separate trial.

**Remaining.** Runs that count for the 14 conditions on the coefficients and for the additional tests of the table.

### Stage 7: Polynomial models on the cells and pointwise estimates

<!-- BEGIN stage 7 -->
**Status: computation in progress. Proved: 0 of 55.**

| part | conditions | proved | held in a trial (not counted) |
|---|---:|---:|---:|
| errors of the polynomial models and the constants that compensate for them | 32 | 0 | 30 |
| sizes of groups of Fourier modes | 4 | 0 | 4 |
| pointwise estimates | 19 | 0 | 8 |
<!-- END stage 7 -->

**What is verified.** On each cell the second model is replaced by a polynomial model. The errors of velocity, vorticity, strain and vorticity gradient are at most stated numbers. Constants in the quadratic form compensate for these errors, and an energy inequality then holds at every point of the cell for every resolved label.

**Done.** Trials have been made for all three parts. Of the conditions that did not hold there, two in the first part and three in the third rested on stored numbers that the program had not yet proved. The other eight conditions of the third part have not been tested on the data of the certificate.

**Remaining.** First runs for these eight conditions, and runs that count for all conditions of the stage.

### Stage 8: Approximation of the forcing fields and generators

<!-- BEGIN stage 8 -->
**Status: computation in progress. Proved: 0 of 14.**

| part | conditions | proved | held in a trial (not counted) |
|---|---:|---:|---:|
| approximation of the forcing fields and generators | 14 | 0 | 14 |
<!-- END stage 8 -->

**What is verified.** On each cell the forcing fields, their gradients and the gradients of the generators are replaced by stored polynomials. The weighted squared error of this replacement, together with the cost of the row tests (stage 10), stays below one global bound.

**Done.** The approximation errors have been computed. In a trial all conditions held.

**Remaining.** A run that counts. It depends on stage 7.

### Stage 9: Quadratic form of each cell

<!-- BEGIN stage 9 -->
**Status: implemented, not yet run. Proved: 0 of 130.**

| part | conditions | proved | held in a trial (not counted) |
|---|---:|---:|---:|
| lower bound for the form of a cell | 105 | 0 | none recorded |
| removal of redundant pressure constants | 23 | 0 | none recorded |
| order of the angular symmetry, symmetric second derivative | 2 | 0 | none recorded |
<!-- END stage 9 -->

**What is verified.** For each cell, the matrices used in stage 13 lie below the exact quadratic form of the cell. This includes the estimates for the unknowns inside the cell and for the unresolved labels that are coupled to it. Constants of the pressure that do not change the form are identified and removed in a consistent way. The order of the angular symmetry is positive, and the second derivative of the second model is symmetric.

**Done.** The programs are written, and parts of them have been tested on constructed data. The program that treats a single cell has not yet run as a whole.

**Remaining.** For some conditions a part of the argument or of the program is still missing, so that the present version could not prove them even in a complete run. The program for the last two conditions in the table is written, but it is not yet part of this version. After that, all runs on the data of the certificate. They depend on stages 7 and 8, on the row tests of stage 10 and on the matrices of stage 13.

### Stage 10: Row tests, symmetry plane, unresolved labels and exterior

<!-- BEGIN stage 10 -->
**Status: computation in progress. Proved: 0 of 115.**

| part | conditions | proved | held in a trial (not counted) |
|---|---:|---:|---:|
| row tests | 18 | 0 | 18 |
| patches at the symmetry plane | 28 | 0 | none recorded |
| unresolved labels on the cells | 17 | 0 | none recorded |
| exterior of the mesh | 52 | 0 | none recorded |
<!-- END stage 10 -->

**What is verified.** The stage has four parts. The *row tests* are finitely many divergence-free test functions on each cell, which give linear relations between the unknowns; they must be admissible, and their weights must be bounded. At the *symmetry plane* z = 0 the form gains from estimates on ten rectangles, called patches. For the *unresolved labels* the form is nonnegative at every point of the cells. In the *exterior* the form is nonnegative for all labels.

**Done.** The conditions of the row tests held in a trial. The estimates on the ten patches passed in a separate computation on the data of the certificate, but the program that tests the 28 conditions of this part has not run on them. It cannot prove these conditions before the constants of stage 7 take the patches into account. The programs of the other two parts have run on constructed data only.

**Remaining.** The change in stage 7 that the patches require, first runs on the data of the certificate for three parts, and runs that count for all four.

### Stage 11: Forcing fields and generators

<!-- BEGIN stage 11 -->
**Status: computation in progress. Proved: 0 of 45.**
<!-- END stage 11 -->

**What is verified.** The forcing fields have bounded support inside the mesh and contain only the permitted labels, and the sum of their squared L² norms is bounded. The generators and their potentials have the stated form and symmetry, and the cells on which the generators are given form an admissible mesh.

**Done.** The preparatory computations are finished on the data of the certificate: the L² norms of the forcing fields, and the pairings of the forcing fields with the adjoint fields.

**Remaining.** The run that tests the conditions.

### Stage 12: Residual and adjoint fields

<!-- BEGIN stage 12 -->
**Status: computation in progress. Proved: 0 of 68.**

| part | conditions | proved | held in a trial (not counted) |
|---|---:|---:|---:|
| adjoint fields | 42 | 0 | none recorded |
| residual of the profile | 26 | 0 | none recorded |
<!-- END stage 12 -->

**What is verified.** For all parameters in the box, the residual of the profile is bounded, and so is the effect of replacing the profile by the second model. For each of the 48 adjoint fields there are bounds for its norm, for its defect in a dual norm (how far it is from solving the adjoint equation) and for its quadratic term.

**Done.** The computations are divided into portions. About half of the portions have been computed; most of the largest ones are still to come.

**Remaining.** The other portions, their collection, and the tests of all conditions.

### Stage 13: Elimination and count of negative directions

<!-- BEGIN stage 13 -->
**Status: computation in progress. Proved: 0 of 64.**

| part | conditions | proved | held in a trial (not counted) |
|---|---:|---:|---:|
| structure of the elimination and base point | 30 | 0 | 29 |
| elimination and count | 33 | 0 | none recorded |
| justification of every relation that the elimination reads | 1 | 0 | none recorded |
<!-- END stage 13 -->

**What is verified.** For every cell and every block of labels there is a matrix that bounds the quadratic form from below. The matrices of all cells are joined, and the unknowns are eliminated with proved bounds for all errors. Every relation that the elimination reads must be justified. The number of negative directions that remain must not exceed the number of directions that the side conditions fix. Then the quadratic form is coercive once these directions are fixed.

**Done.** In a trial, 29 of the 30 conditions on the structure of the elimination and on the base point held. The elimination itself has run on constructed data only. A sample of the matrices has been computed on the data of the certificate. For some matrices of the sample the program could not establish the required bound. The cause is not established, and the method is being revised.

**Remaining.** The revision of the method, the matrices for all cells, the elimination and the count. The program for the last condition in the table is written, but it is not yet part of this version.

### Stage 14: Final inequalities

<!-- BEGIN stage 14 -->
**Status: implemented, not yet run. Proved: 0 of 33.**
<!-- END stage 14 -->

**What is verified.** The numbers of the earlier stages satisfy the inequalities that close the argument. Among them are the following: the residual is small compared with the coercivity, three smallness conditions hold, one inclusion holds for each of the 48 parameters, and the profile is not trivial.

**Done.** The program has run on constructed data.

**Remaining.** The run on the data of the certificate. It needs the results of the earlier stages.

## What must happen before the verdict

1. The programs for the last three conditions, two of stage 9 and one of stage 13, are joined to the others.
2. The method for the matrices of stage 13 is settled.
3. The missing parts of stages 9 and 10 are completed.
4. The computations of stages 12 and 13 are finished, and their portions are collected and checked.
5. The programs are brought to one final version. The results that were obtained with earlier versions are either shown to be valid for it, by the rules above, or computed again.
6. All remaining stages run with the final version on the data of the certificate.
7. The final program reads all receipts and forms the verdict. Until then the verdict is not YES, whatever the number of proved conditions.

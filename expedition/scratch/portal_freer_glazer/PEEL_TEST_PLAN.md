# Finite tests fixed before the independent implementation

This plan follows source inspection and the existing regression results. It makes no claim of blind prediction.
1. Compare the Hall cut with all legal incidence-table demands for k=6..25, n=0..48, all degrees. Check both parities at the frontier, large k through 10^6 and exact edit duality on selected larger quotients. Reject on one spurious split, gap or invalid witness. Delete one required link as a control.
2. Minimise capacities over all small pair assignments up to five pairs with row exchange, and with and without a compulsory test. Vary masks and allow aliases. Compare against explicit distinct-value bounds. Kill any exact-image loss, including a neutral alias.
3. Enumerate the two-owner two-pair-per-owner cross graphs. Check diameter, the one-owner case and adding a cone. Use the Mycielski graph of a pentagon as a finite positive marker. Compare with a three-colourable base. Reject if any marker survives in a non-apex neighbourhood.
4. Check the degree-seven Moore kernel, the dimension drop at 10, and finite flag orbits under monomial versus full flag action including a shear. Test a repeated level and a chain, including the distinction between unit scaling and permutation. Reject if the supposed obstruction already fails in finite linear algebra. No end theorem is certified by these tests.

# What the lift proves

Write four equal-norm addresses as rows xᵢⱼ = uᵢ + cⱼ. For any one matrix W, the alternating sum of the four reads is

    (x₀₀ − x₀₁ − x₁₀ + x₁₁) W = 0 W = 0.

The signed XOR targets (+1, −1, −1, +1) sum with these signs to +4. A correct strict logit margin on each cell would also give a positive sum. Thus a fixed linear read cannot fit all four. The same argument applies to any 2×2 XOR subtable with two alternating values. It gives no <15% bound on individual queries. A constant prediction of a known participating value already gets 50% on a balanced binary grid. The experiment samples unknown byte codes for each episode. Guessing uniformly across the full alphabet gives 1/256. Knowledge of the participating set alone raises uniform chance to 1/n.

## Product and normalization

Let S roll a row right by one coordinate. The unnormalized product is x ⊙ Sx. Its alternating sum is

    (u₀ − u₁) ⊙ S(c₀ − c₁) + (c₀ − c₁) ⊙ S(u₀ − u₁).

This can vanish. The cloud CPU checks actual integer examples in both sizes using rows of a permuted 64-coordinate Walsh matrix. The rows are mutually orthogonal and each raw key has squared norm 128. Initial normalization and the nonzero product scale just rescale the two column blocks. After final row normalization, cancellation of the *linear* block would force all four normalizing factors to agree by independence of u₀,u₁,c₀,c₁. With equal factors, the nonzero integer product contrast still cannot cancel. The normalized alternating row therefore has rank one in each witness.

An alternating row has rank at most one. Whole-table rank is a different test. A nonzero minor modulo 1,000,003 certifies a nonzero integer minor. The cloud witnesses give linear ranks 3 and 15 (upper bound 2n−1), and lifted modular ranks 4 and 44. The latter certifies at least 44 over the reals. The 8×8 sampled witness does not certify full row rank. The code records the last permutation after up to 40 attempts to find a full-rank example. These are existence checks, separate from the random continuous frames in the recall trials.

**A constructive full-rank example.** For even n, walk an Euler circuit of the complete bipartite graph with n entities and n attributes. All vertices have even degree n. Record the starting vertex of each of its n² edges in cyclic order. In dimension n², encode each vertex by the indicator of its positions in this list. Distinct vertices have disjoint support and each has n/2 ones. The sum of an entity and attribute indicator has n ones. Its product with a one-step cyclic shift has exactly one nonzero entry, where the circuit traverses that pair's unique edge. The product submatrix is a permutation matrix up to scale. It has rank n², preserved by normalization. For n=8 this uses d=64 and D=128. This construction is analytic and uses the same shift as the script. It is not a measured recall result.

For the compact d=32 input, the common-phase 8×8 design has rank at most 15+32=47 even after row rescaling. Perfect top-1 accuracy can require less rank than exact interpolation. For live reads, position-dependent RoPE changes the addresses and per-chunk decay changes the readout. The fixed-W proof does not apply to that whole experiment. The fixed control uses one phase and a single state immediately after the writes. The paired comparison changes both phase and elapsed decay, so it does not identify their separate effects.

## Invariance, cost, and control design

For a positive per-vector gain g, normalize(gx) = normalize(x) above the numerical floor. Independent coordinate-wise gains within a vector need not cancel. In row convention a basis O maps each vector to xO, each rotation R to OᵀRO, and the two projections to Oᵀ and OᵀS. Hence the lifted features transform by diag(O,I), which leaves Ridge scores unchanged with isotropic regularization. This is covariance under a matched coordinate change, including reflections. The learned LM as a whole is not tested for arbitrary input transformations.

The lift uses one cyclic shift and a pointwise product in O(d). A streaming Gram and cross update costs O(D²+Dv) for value width v. Maintaining a factor or inverse with rank-one updates costs O(D²) per write between boundaries. The actual batched implementation factors D×D matrices per fixed-size chunk and uses a causal triangular solve inside it. The factorization term is O(D³/C) per token for chunk length C. The parallel prefix scan uses logarithmically many rounds. There is no full sequence attention matrix. The synthetic shortcut diagonalizes a Gram over only the first m ≤ 64 writes and was cross-checked against the 4,096-position scan. In chunk b an eigenvalue s contributes γᵇ/(γᵇs + λ∑ⱼ₌₀ᵇ γʲ). No query or blank position writes information.

A uniform permutation of balanced definitions preserves a fraction 1/n in expectation, even for ideal lookup. A value derangement changes every value. Swapping the whole definition list across episodes preserves byte marginals and leaves only 1/256 chance overlap. All three use original targets. Only the requested within-context random shuffle determines the hard zero.

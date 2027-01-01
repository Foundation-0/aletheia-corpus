module SymmetricOzakiSchur

# Symmetric slice product for a Stage-13 Gram update A * A'.
#
# At order n = 152642 the binary64 exponent budget is
# beta = floor((53 - ceil(log2(n))) / 2) = 17. Six slices cover 102 bits.
# The symmetric schedule evaluates A_i * A_j' only for i <= j (21 products of
# inner length n). Off-diagonal blocks are completed by M + M' in a wide
# accumulator. A classical sum of one-slice products stays inside (-2^52, 2^52),
# so those products are exact binary64 integers. Sum-first pairing of two
# saturated slices is not: n * (2^18 - 2)^2 exceeds 2^53.
#
# The AMX-INT8 tile contract used by the same elimination is recorded here as
# integers: K_BLOCK_MAX = 131056, unreduced step 130944, and
# 130944 * 128^2 <= typemax(Int32). This module does not emit tdpbssd.

using LinearAlgebra

export BETA, SLICES, STAGE_ORDER, K_BLOCK_MAX, TILE_STEP
export slice_matrix, symmetric_gram, symmetric_gram_float64
export saturated_slice_dot, selfcheck

const BETA = 17
const SLICES = 6
const STAGE_ORDER = 152642
const K_BLOCK_MAX = 131056
const TILE_K = 128
const TILE_STEP = (K_BLOCK_MAX ÷ TILE_K) * TILE_K
const INT8_CORNER = 128 * 128

function slice_matrix(A::AbstractMatrix{<:Integer}, beta::Int, slices::Int)
    m, k = size(A)
    mask = (one(BigInt) << beta) - 1
    parts = [zeros(BigInt, m, k) for _ in 1:slices]
    for i in 1:m, j in 1:k
        value = BigInt(A[i, j])
        signbit = value < 0 ? -one(BigInt) : one(BigInt)
        mag = abs(value)
        for t in 1:slices
            parts[t][i, j] = signbit * (mag & mask)
            mag >>= beta
        end
        mag == 0 || error("entry does not fit in the slice budget")
    end
    return parts
end

function reference_gemm(A::AbstractMatrix, B::AbstractMatrix)
    m, k = size(A)
    k2, n = size(B)
    k == k2 || error("inner dimensions differ")
    out = zeros(BigInt, m, n)
    for i in 1:m, j in 1:n
        acc = zero(BigInt)
        for t in 1:k
            acc += BigInt(A[i, t]) * BigInt(B[t, j])
        end
        out[i, j] = acc
    end
    return out
end

function symmetric_gram(A::AbstractMatrix{<:Integer}; beta::Int=BETA, slices::Int=SLICES)
    parts = slice_matrix(A, beta, slices)
    m = size(A, 1)
    acc = zeros(BigInt, m, m)
    calls = 0
    for i in 1:slices
        for j in i:slices
            product = reference_gemm(parts[i], transpose(parts[j]))
            calls += 1
            scale = one(BigInt) << (beta * (i + j - 2))
            if i == j
                acc .+= scale .* product
            else
                acc .+= scale .* (product .+ transpose(product))
            end
        end
    end
    return acc, calls
end

function symmetric_gram_float64(A::AbstractMatrix{<:Integer}; beta::Int=BETA, slices::Int=SLICES)
    # Slice the integer matrix first. A Float64 matrix cannot hold a 102-bit
    # Stage-13 entry, and round(Int, ...) overflows past 2^63. Each slice digit
    # fits in an exact binary64 integer. BLAS mul! is exact while every
    # classical partial sum stays inside (-2^52, 2^52).
    parts = slice_matrix(A, beta, slices)
    exact_limit = (one(BigInt) << 53) - 1
    for part in parts
        for value in part
            abs(value) <= exact_limit || error("slice digit is not an exact binary64 integer")
        end
    end
    m = size(A, 1)
    acc = zeros(BigInt, m, m)
    calls = 0
    buffer = Matrix{Float64}(undef, m, m)
    for i in 1:slices
        left = Matrix{Float64}(parts[i])
        for j in i:slices
            right = Matrix{Float64}(parts[j])
            mul!(buffer, left, transpose(right))
            for value in buffer
                isinteger(value) || error("binary64 slice gemm is not an integer")
            end
            calls += 1
            scale = one(BigInt) << (beta * (i + j - 2))
            rounded = BigInt.(round.(Int64, buffer))
            if i == j
                acc .+= scale .* rounded
            else
                acc .+= scale .* (rounded .+ transpose(rounded))
            end
        end
    end
    return acc, calls
end

function saturated_slice_dot(n::Integer, beta::Integer)
    return BigInt(n) * ((one(BigInt) << beta) - 1)^2
end

function selfcheck()
    dot = saturated_slice_dot(STAGE_ORDER, BETA)
    dot < (one(BigInt) << 52) || error("one-slice dot is not below 2^52")
    dot == 2622329577952322 || error("saturated slice dot changed")
    paired = BigInt(STAGE_ORDER) * ((one(BigInt) << (BETA + 1)) - 2)^2
    paired > (one(BigInt) << 53) || error("paired slices do not overflow binary64")
    TILE_STEP == 130944 || error("tile step")
    TILE_STEP * INT8_CORNER <= typemax(Int32) || error("tile step overflows int32")
    K_BLOCK_MAX * INT8_CORNER <= typemax(Int32) || error("K block overflows int32")
    (1 << 17) * INT8_CORNER == (1 << 31) || error("131072 corner")
    base = BigInt[1 2 -3; 4 -5 6; 7 8 -9; -2 3 1]
    signs = BigInt[1, -1, 2, 3]
    high = copy(base)
    for i in 1:size(high, 1)
        high[i, :] .+= signs[i] * (one(BigInt) << 85)
    end
    gram, calls = symmetric_gram(high)
    calls == SLICES * (SLICES + 1) ÷ 2 || error("expected 21 slice products")
    exact = reference_gemm(high, transpose(high))
    gram == exact || error("symmetric gram disagrees with the integer product")
    any(abs.(high) .> typemax(Int64)) || error("selfcheck matrix fits in Int64")
    floated, float_calls = symmetric_gram_float64(high)
    float_calls == SLICES * (SLICES + 1) ÷ 2 || error("float schedule count")
    floated == exact || error("float64 slice product is not exact")
    small = BigInt[1 -2 3; 4 5 -6; -7 8 9]
    floated_small, small_calls = symmetric_gram_float64(small, beta=8, slices=2)
    small_calls == 3 || error("short float schedule count")
    floated_small == reference_gemm(small, transpose(small)) ||
        error("short float64 slice product is not exact")
    return "SYMMETRIC_OZAKI_SCHUR_OK"
end

end

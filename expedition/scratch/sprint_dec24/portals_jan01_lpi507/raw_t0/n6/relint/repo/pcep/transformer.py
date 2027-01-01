"""The reference transformer as a predictive coding network.

A pre-norm transformer of N_BLOCK blocks with three vertices per block, in the order (a_0, h_0, f_0, a_1, ...):

    a_l = f_{l-1} + Attn_l(LN(f_{l-1}))     stream after attention     (Wq, Wk, Wv, Wo; f_{-1} is the embedding)
    h_l = gelu(LN(a_l) W1 + b1)              MLP hidden layer           (W1, b1)
    f_l = a_l + h_l W2 + b2                  stream after the MLP       (W2, b2)

`predictions` gives the prediction of every vertex from its parents; `forward` is the state at which every prediction
error is zero, the ordinary forward pass. The layer norms inside the blocks have no affine parameters and a variance
floor NORM_EPS. Queries and keys are normalised as q / sqrt(|q|^2 + d_head), with logit scale QK_SCALE, and the
embedding is layer-normalised. The output layer (`psi`: affine layer norm and linear head) maps f_{N_BLOCK-1} to the
logits and is part of the cost.
"""
import jax
import jax.numpy as jnp

N_BLOCK, D_MODEL, N_HEAD, T_MAX = 6, 128, 4, 64      # set by configure()
FFN_RATIO = 4
NORM_EPS = 0.1          # variance floor of the layer norms inside the blocks
QK_SCALE = 4.0          # attention logit scale
LN_EPS = 1e-6           # variance floor of the output layer norm


def configure(n_block=6, d_model=128, n_head=4, t_max=64):
    global N_BLOCK, D_MODEL, N_HEAD, T_MAX
    assert d_model % n_head == 0
    N_BLOCK, D_MODEL, N_HEAD, T_MAX = int(n_block), d_model, n_head, t_max


def vertices():
    return tuple(f"{v}{l}" for l in range(N_BLOCK) for v in "ahf")


def init_params(key, n_token):
    """theta: embeddings and the blocks; psi: the output layer. Matrices are N(0, 1 / fan_in)."""
    D = D_MODEL
    d_ffn = int(D * FFN_RATIO)
    k_emb, k_pos, k_head, *kb = jax.random.split(key, 3 + N_BLOCK)
    lin = lambda k, m, n: jax.random.normal(k, (m, n)) * (1.0 / jnp.sqrt(m))
    theta = {"tok_emb": jax.random.normal(k_emb, (n_token, D)) * 0.2,
             "pos_emb": jax.random.normal(k_pos, (T_MAX, D)) * 0.2}
    for l in range(N_BLOCK):
        ks = jax.random.split(kb[l], 6)
        theta[f"b{l}"] = {"Wq": lin(ks[0], D, D), "Wk": lin(ks[1], D, D), "Wv": lin(ks[2], D, D), "Wo": lin(ks[3], D, D),
                          "W1": lin(ks[4], D, d_ffn), "b1": jnp.zeros((d_ffn,)),
                          "W2": lin(ks[5], d_ffn, D), "b2": jnp.zeros((D,))}
    psi = {"ln_g": jnp.ones((D,)), "ln_b": jnp.zeros((D,)),
           "Wd": jax.random.normal(k_head, (D, n_token)) * (1.0 / jnp.sqrt(D)), "bd": jnp.zeros((n_token,))}
    return {"theta": theta, "psi": psi}


# ------------------------------------------------------------------ layers
def norm(x):
    """Layer norm over the channels, without affine parameters."""
    mu = x.mean(-1, keepdims=True)
    var = x.var(-1, keepdims=True)
    return (x - mu) / jnp.sqrt(var + NORM_EPS)


def embed(theta, tok):
    """Token ids (B, T) -> layer-normalised token + position embedding (B, T, D)."""
    return norm(theta["tok_emb"][tok] + theta["pos_emb"][None, :tok.shape[1]])


@jax.custom_jvp
def fa_dot(x, W, B):
    """x @ W whose reverse-mode rule sends the gradient with respect to x through B^T instead of W^T. The
    physics-aware training baseline uses it to run the forward pass on the chip's weights W and the backward pass
    through the ideal weights B."""
    return x @ W


@fa_dot.defjvp
def _fa_dot_jvp(primals, tangents):
    x, W, B = primals
    tx, tW, _ = tangents
    lin = jax.custom_derivatives.linear_call(lambda res, v: v @ res[0], lambda res, g: g @ res[1].T, (W, B), tx)
    return x @ W, lin + x @ tW


def _dot(x, th, name):
    """x @ th[name], with th["B" + name[1:]] as the matrix of the backward pass when the block carries one."""
    B = th.get("B" + name[1:])
    return x @ th[name] if B is None else fa_dot(x, th[name], B)


def _heads(t):
    B, T, D = t.shape
    return t.reshape(B, T, N_HEAD, D // N_HEAD).transpose(0, 2, 1, 3)      # (B, H, T, D_head)


def _unheads(t):
    B, H, T, Dh = t.shape
    return t.transpose(0, 2, 1, 3).reshape(B, T, H * Dh)


def attention(th, x):
    """Causal multi-head self-attention of LN(x) with normalised queries and keys."""
    u = norm(x)
    Q, K = _heads(_dot(u, th, "Wq")), _heads(_dot(u, th, "Wk"))
    c = float(Q.shape[-1])
    Q = Q * jax.lax.rsqrt(jnp.sum(Q * Q, -1, keepdims=True) + c)
    K = K * jax.lax.rsqrt(jnp.sum(K * K, -1, keepdims=True) + c)
    logits = jnp.einsum("bhqd,bhkd->bhqk", Q, K) * QK_SCALE
    T = x.shape[1]
    logits = logits + jnp.where(jnp.tril(jnp.ones((T, T), dtype=bool)), 0.0, jnp.asarray(-1e4, logits.dtype))[None, None]
    # the values take their own layer norm of x: the same forward pass as reusing u, with the gradient summed in the
    # order of the runs of the paper
    V = _heads(_dot(norm(x), th, "Wv"))
    return _dot(_unheads(jnp.einsum("bhqk,bhkd->bhqd", jax.nn.softmax(logits, axis=-1), V)), th, "Wo")


# ------------------------------------------------------------------ the three predictions of a block
def pred_a(th, f_prev):
    return f_prev + attention(th, f_prev)


def pred_h(th, a):
    return jax.nn.gelu(norm(a) @ th["W1"] + th["b1"])


def pred_f(th, a, h):
    return a + h @ th["W2"] + th["b2"]


def predictions(theta, z, x_inj, mlp=None):
    """The prediction of every vertex from its parents, in the layout of z. `mlp(l)`, when given, returns the
    (hidden, output) predictions of block l that replace pred_h and pred_f."""
    out, prev = [], x_inj
    for l in range(N_BLOCK):
        th = theta[f"b{l}"]
        hid, fout = (pred_h, pred_f) if mlp is None else mlp(l)
        a, h, f = z[3 * l: 3 * l + 3]
        out += [pred_a(th, prev), hid(th, a), fout(th, a, h)]
        prev = f
    return tuple(out)


def forward(theta, x_inj, mlp=None):
    """The state at which every prediction error is zero: the forward pass."""
    out, prev = [], x_inj
    for l in range(N_BLOCK):
        th = theta[f"b{l}"]
        hid, fout = (pred_h, pred_f) if mlp is None else mlp(l)
        a = pred_a(th, prev); h = hid(th, a); f = fout(th, a, h)
        out += [a, h, f]; prev = f
    return tuple(out)


# ------------------------------------------------------------------ output layer and cost
def readout(psi, f):
    """Next-token logits (B, T, n_token) from the last vertex."""
    mu = f.mean(-1, keepdims=True)
    var = f.var(-1, keepdims=True)
    return ((f - mu) / jnp.sqrt(var + LN_EPS) * psi["ln_g"] + psi["ln_b"]) @ psi["Wd"] + psi["bd"]


def _nll(psi, z, y):
    logp = jax.nn.log_softmax(readout(psi, z[-1]), axis=-1)
    return -jnp.take_along_axis(logp, y[..., None], axis=-1)[..., 0]          # (B, T)


def ce_loss(psi, z, y):
    """Mean cross-entropy per token; exp(ce_loss) is the perplexity."""
    return jnp.mean(_nll(psi, z, y))


def cost(psi, z, y):
    """The cost C of the nudge: per sample the mean cross-entropy per token, summed over the batch."""
    return jnp.sum(jnp.mean(_nll(psi, z, y), axis=1))

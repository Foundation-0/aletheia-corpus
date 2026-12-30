"""Common teacher and S23 window batching."""

from engine import *
from lock import *


def dataset():
    proof = read(RES / "overlap.json")
    check(
        proof["freeze"] == sha(FREEZE) and proof["sha256"] == sha(TMP / "windows.json"),
        "corpus",
    )
    return read(TMP / "windows.json")


def streamed():
    # The active layer alone is on device in addition to the tied head and small shared modules.
    m = teacher()
    c = m.model
    for mod in (
        c.embed_tokens,
        c.rotary_emb,
        c.per_layer_model_projection,
        c.per_layer_projection_norm,
        c.norm,
    ):
        push(mod)
    m.lm_head.weight = c.embed_tokens.weight

    class Host(torch.nn.Module):
        def __init__(self, emb):
            super().__init__()
            self.emb = emb

        def forward(self, idx):
            return (
                F.embedding(idx.cpu(), self.emb.weight).cuda()
                * self.emb.embed_scale.cuda()
            )

    c.embed_tokens_per_layer = Host(c.embed_tokens_per_layer)

    def register(layer):
        state = layer.state_dict()

        def up(mod, args):
            mod.load_state_dict(
                {k: v.cuda() for k, v in state.items()}, assign=True, strict=True
            )

        def drop(mod, args, y):
            mod.load_state_dict(state, assign=True, strict=True)

        layer.register_forward_pre_hook(up)
        layer.register_forward_hook(drop, always_call=True)

    for layer in c.layers:
        register(layer)
    return m


def batches(data, key):
    windows = data["eval"][key]
    if key == "long":
        # Match release batches including the extra context-independent row in the last batch.
        extra = next(iter(data["eval"]["wiki"]))
        windows = windows + [extra + data["eval"]["wiki"][1]]
        yield (*batch(windows[:1]), 512)
        for j in range(1, 32, 4):
            yield (*batch(windows[j : j + 4]), min(4, 32 - j) * 512)
    else:
        yield (*batch(windows), 2048)


def hidden(m, data, key):
    items = []
    for ids, _, n in batches(data, key):
        h = m.model(input_ids=ids.cuda(), use_cache=False).last_hidden_state
        items.append(h.flatten(0, 1)[:n].cpu())
    return torch.cat(items)


def run(cal):
    data = dataset()
    m = streamed()
    result = {}
    for domain in SETS:
        states = {}
        for key in SPLITS:
            states[key] = hidden(m, dict(eval=data[domain]), key)
            print("teacher", domain, key, states[key].shape)
        result[domain] = store("ref_" + domain, states)
    return result

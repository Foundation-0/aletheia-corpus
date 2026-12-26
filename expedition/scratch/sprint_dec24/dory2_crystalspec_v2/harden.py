"""Reproduce the runtime from the immutable prototype."""
from pathlib import Path

root = Path.home() / 'hf-releases'
prototype = root / 'dory2-4b-crystalspec-stage1b'
dest = root / 'dory2-4b-crystalspec-v2'
source = (prototype/'modeling_dory2.py').read_text()


def change(old,new):
    global source
    if source.count(old) != 1:
        raise ValueError(old)
    source = source.replace(old,new)


change('class Dory2Cache:', '''def _kv_dtype(name):
    if name not in ("bfloat16", "float16", "q8_0"):
        raise ValueError("Use bfloat16, float16 or q8_0 KV. Four-bit keys amplify attention noise.")
    return name


def _greedy(logits):
    # argmax returns the lowest index on a tie. Never use topk indices to break ties.
    return logits.float().argmax(dim=-1)


class Dory2Cache:''')
change('def __init__(self, kv_cache_mode: str = "per_loop") -> None:',
'''def __init__(self, kv_cache_mode: str = "last_loop", kv_cache_dtype: str = "bfloat16") -> None:
        self.kv_cache_dtype = _kv_dtype(kv_cache_dtype)
        self.scales = {}''')
change('    def get_seq_length(','''    def clear(self):
        self.tokens = 0
        for table in (self.key_cache, self.value_cache, self.scales, self.conv_states, self.recurrent_states):
            table.clear()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.clear()

    def fork(self):
        # Attention, convolution and GDP replace their states out of place.
        other = type(self)(self.kv_cache_mode, self.kv_cache_dtype)
        other.tokens = self.tokens
        for attr in ("key_cache", "value_cache", "scales", "conv_states", "recurrent_states"):
            setattr(other, attr, getattr(self, attr).copy())
        return other

    def _append(self, slot, key, value):
        for kind, table, x in (("k", self.key_cache, key), ("v", self.value_cache, value)):
            if self.kv_cache_dtype == "q8_0":
                groups = x.float().unflatten(-1, (-1, 32))
                scale = (groups.abs().amax(-1, True) / 127).clamp_min_(2**-24).half()
                x = (groups / scale).round_().clamp_(-127, 127).to(torch.int8).flatten(-2)
                if slot in table:
                    scale = torch.cat((self.scales[kind, slot], scale), 2)
                self.scales[kind, slot] = scale
            else:
                x = x.to(getattr(torch, self.kv_cache_dtype))
            table[slot] = torch.cat((table[slot], x), 2) if slot in table else x.contiguous()

    def _read(self, slot, dtype):
        def restore(kind, x):
            if self.kv_cache_dtype == "q8_0":
                x = (x.unflatten(-1, (-1,32)).float() * self.scales[kind, slot]).flatten(-2)
            return x.to(dtype)
        return restore("k", self.key_cache[slot]), restore("v", self.value_cache[slot])

    def get_seq_length(''')
change('    def kv_bytes(self) -> int:\n        total = 0',
       '    def kv_bytes(self) -> int:\n        total = sum(s.nbytes for s in self.scales.values())')
start = source.index('        if slot not in self.key_cache:',source.index('    def update_per_loop_kv'))
end = source.index('\n\n# ---',start)
source = source[:start]+'''        self._append(slot, key_states, value_states)
        return self._read(slot, key_states.dtype)

    def get_committed_kv(self, slot, dtype=torch.bfloat16):
        if slot not in self.key_cache or self.tokens == 0:
            return None, None
        return self._read(slot, dtype)

    def commit_last_loop_kv(self, slot, key_states, value_states):
        self._append(slot, key_states, value_states)
''' + source[end:]
change('cache.get_committed_kv(kv_slot)', 'cache.get_committed_kv(kv_slot, k.dtype)')
change('past_key_values = Dory2Cache(kv_cache_mode=kv_mode)',
'''past_key_values = Dory2Cache(kv_mode, kwargs.get("kv_cache_dtype", getattr(self.config, "kv_cache_dtype", "bfloat16")))''')
change('("num_loops", "kv_cache_mode", "use_gauge_adapter")',
       '("num_loops", "kv_cache_mode", "kv_cache_dtype", "use_gauge_adapter", "logits_to_keep")')
change('        kv_cache_mode: str | None = None,','''        kv_cache_mode: str | None = None,
        kv_cache_dtype: str | None = None,''')
change('                past_key_values = Dory2Cache(kv_cache_mode=mode)',
'''                past_key_values = Dory2Cache(mode, kv_cache_dtype or getattr(self.config, "kv_cache_dtype", "bfloat16"))
            _kv_dtype(past_key_values.kv_cache_dtype)
            if kv_cache_dtype is not None and _kv_dtype(kv_cache_dtype) != past_key_values.kv_cache_dtype:
                raise ValueError("Cannot change KV precision on a live cache")''')
change('        mode = self.config.recurrent_kv_cache_mode if kv_cache_mode is None else str(kv_cache_mode)',
'''        if kv_cache_dtype is not None:
            _kv_dtype(kv_cache_dtype)
        _kv_dtype(getattr(self.config, "kv_cache_dtype", "bfloat16"))
        mode = self.config.recurrent_kv_cache_mode if kv_cache_mode is None else str(kv_cache_mode)''')
change('    def prepare_inputs_for_generation(','''    def _step(self, ids, cache, loops):
        return self(ids, past_key_values=cache, num_loops=loops, use_cache=True,
                    logits_to_keep=1).logits[:, -1].float()

    @torch.inference_mode()
    def generate_self_spec(self, input_ids, max_new_tokens=64, draft_loops=1, target_loops=4,
                           sam=True, eos_token_id=11, return_stats=False, kv_cache_dtype="bfloat16"):
        """Single-stream suffix or one-loop draft, verified in greedy target order.

        Each step reads the full committed target cache. Serial verification keeps
        the one-token reduction order even when the logits are tied.
        """
        _require(input_ids.ndim == 2 and input_ids.size(0) == 1 and input_ids.size(1) > 0, "one prompt required")
        _require(0 < draft_loops < target_loops and max_new_tokens >= 0, "invalid budget")
        history = input_ids[0].tolist()
        suffixes = {}
        if sam:
            for i in range(4, len(history)):
                suffixes[tuple(history[i-4:i])] = history[i]
        accepted = proposed = copied = 0
        generated = []
        with Dory2Cache("last_loop", kv_cache_dtype) as cache:
            ids = input_ids
            for step in range(max_new_tokens):
                guess = None
                if step:
                    if sam and len(history) >= 4:
                        guess = suffixes.get(tuple(history[-4:]))
                    if guess is None:
                        with cache.fork() as draft:
                            guess = _greedy(self._step(ids, draft, draft_loops)).item()
                    else:
                        copied += 1
                    proposed += 1
                target = _greedy(self._step(ids, cache, target_loops)).item()
                accepted += int(guess == target)
                token = guess if guess == target else target
                if sam and len(history) >= 4:
                    suffixes[tuple(history[-4:])] = token
                generated.append(token)
                history.append(token)
                if token == eos_token_id:
                    break
                ids = input_ids.new_tensor([[token]])
        output = input_ids.new_tensor([history])
        stats = dict(accepted=accepted, proposed=proposed, suffix_hits=copied,
                     acceptance=accepted / max(1, proposed))
        return (output, stats) if return_stats else output

    @torch.inference_mode()
    def generate_direct_margin(self, input_ids, max_new_tokens=64, tau=1.0,
                               eos_token_id=11, return_stats=False, kv_cache_dtype="bfloat16"):
        """Approximate two-loop exit. Retry uncertain tokens from the original four-loop state."""
        _require(input_ids.ndim == 2 and input_ids.size(0) == 1 and input_ids.size(1) > 0, "one prompt required")
        _require(tau >= 0 and max_new_tokens >= 0, "invalid margin or budget")
        cache = Dory2Cache("last_loop", kv_cache_dtype)
        ids, generated, exits = input_ids, [], 0
        try:
            for step in range(max_new_tokens):
                if step == 0:
                    logits = self._step(ids, cache, 4)
                else:
                    trial = cache.fork()
                    logits = self._step(ids, trial, 2)
                    top = logits.topk(2).values
                    if (top[0, 0] - top[0, 1]).item() >= tau:
                        cache.clear()
                        cache = trial
                        exits += 1
                    else:
                        trial.clear()
                        logits = self._step(ids, cache, 4)
                token = _greedy(logits).item()
                generated.append(token)
                if token == eos_token_id:
                    break
                ids = input_ids.new_tensor([[token]])
        finally:
            cache.clear()
        output = torch.cat((input_ids, input_ids.new_tensor([generated])), 1)
        n = max(0, len(generated)-1)
        stats = dict(k2_exits=exits, k4_retries=n-exits, mean_selected_loops=(4*n-2*exits)/max(1,n))
        return (output, stats) if return_stats else output

    def prepare_inputs_for_generation(''')
change("    _supports_sdpa = True", """    _supports_sdpa = True

    def _get_dtype_plan(self, dtype):
        plan = super()._get_dtype_plan(dtype)
        plan.update(scales=torch.float16, A_log=torch.float32, dt_bias=torch.float32)
        return plan""")
(dest/'modeling_dory2.py').write_text(source)

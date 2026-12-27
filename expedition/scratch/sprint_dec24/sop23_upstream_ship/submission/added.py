if key_padding_mask is not None and not bool(key_padding_mask.all().item()):
    q_pos = torch.arange(past_len, kv_len, device=x.device)
    k_pos = torch.arange(kv_len, device=x.device)
    causal = k_pos[None, :] <= q_pos[:, None]
    k_valid = key_padding_mask[:, None, None, :]
    q_valid = key_padding_mask[:, past_len:kv_len]
    diag = k_pos[None, :] == q_pos[:, None]
    safe_self = (~q_valid[:, None, :, None]) & diag[None, None, :, :]
    global_mask = (causal[None, None, :, :] & k_valid) | safe_self
    if past_len == 0 and eos_token_id is not None:
        ends = (input_ids[:, :-1] == eos_token_id) & key_padding_mask[:, :-1]
        doc_ids = F.pad(ends.cumsum(dim=1), (1, 0))
        same_doc = doc_ids[:, :, None] == doc_ids[:, None, :]
        global_mask = global_mask & same_doc[:, None, :, :]
    if has_local:
        win = k_pos[None, :] >= q_pos[:, None] - (self.cfg.sliding_window - 1)
        local_mask = global_mask & win[None, None, :, :]

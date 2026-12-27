from __future__ import annotations

import json
import math
import re

from typing import Callable, Iterable, TYPE_CHECKING

import torch

if TYPE_CHECKING:
    from torch import Tensor

from .base import ModelBase, TextModel, gguf, logger


@ModelBase.register("ReasoningLMForCausalLM")
@ModelBase.example("plasmova/Superintelligence-1")
class SuperintelligenceModel(TextModel):
    model_arch = gguf.MODEL_ARCH.SUPERINTELLIGENCE

    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        hp = self.hparams
        if int(hp.get("mhc_streams", 0)) > 0:
            raise NotImplementedError("superintelligence: mhc_streams > 0 is not supported yet")
        rope_global = float(hp.get("rope_theta", 100000.0))
        rope_local = float(hp.get("rope_local_theta", rope_global))
        self.rope_parameters = {
            "rope_theta": rope_global,
            "sliding_attention": {"rope_theta": rope_local},
        }

    def _has_local(self) -> bool:
        return int(self.hparams.get("sliding_window", 0)) > 0 and int(self.hparams.get("global_attention_every", 1)) > 1

    def _is_local(self, il: int) -> bool:
        if not self._has_local():
            return False
        every = int(self.hparams.get("global_attention_every", 4))
        return (il + 1) % every != 0

    def _apply_extra_stop_tokens(self) -> None:
        gen_cfg_path = self.dir_model / "generation_config.json"
        eos_ids = None
        if gen_cfg_path.is_file():
            with open(gen_cfg_path, "r", encoding="utf-8") as f:
                eos_ids = json.load(f).get("eos_token_id")
        if eos_ids is None:
            eos_ids = self.hparams.get("eos_token_id")
        primary_eos = self.hparams.get("eos_token_id")
        if isinstance(primary_eos, list) and primary_eos:
            primary_eos = primary_eos[0]
        if isinstance(eos_ids, list):
            extra = [int(i) for i in eos_ids if i != primary_eos and i != self.hparams.get("bos_token_id")]
            if extra:
                self.gguf_writer.add_eot_token_id(extra[0])
                logger.info(f"gguf: eot_token_id = {extra[0]}")

    def _set_vocab_spm_from_tokenizer_json(self, tok_data: dict) -> None:
        vocab_map: dict[str, int] = tok_data["model"]["vocab"]
        merges = tok_data["model"].get("merges", [])
        first_rank: dict[str, int] = {}
        for rank, pair in enumerate(merges):
            a, b = pair if isinstance(pair, list) else pair.split(" ", 1)
            merged = a + b
            if merged not in first_rank:
                first_rank[merged] = rank

        added_by_id: dict[int, dict] = {}
        for item in tok_data.get("added_tokens", []):
            added_by_id[int(item["id"])] = item

        rev_vocab: dict[int, str] = {int(idx): tok for tok, idx in vocab_map.items()}
        for idx, item in added_by_id.items():
            rev_vocab[idx] = item["content"]

        n_vocab = int(self.hparams.get("vocab_size", max(rev_vocab) + 1))
        tokens: list[bytes] = []
        scores: list[float] = []
        toktypes: list[int] = []

        unk_id = int(self.hparams.get("unk_token_id", 0))
        bos_id = self.hparams.get("bos_token_id")
        eos_id = self.hparams.get("eos_token_id")
        if isinstance(eos_id, list) and eos_id:
            eos_id = eos_id[0]

        for idx in range(n_vocab):
            if idx not in rev_vocab:
                tokens.append(f"[PAD{idx}]".encode("utf-8"))
                scores.append(-100000.0)
                toktypes.append(gguf.TokenType.UNUSED)
                continue
            piece = rev_vocab[idx]
            piece_bytes = piece.encode("utf-8")
            tokens.append(piece_bytes)

            if idx == unk_id:
                toktypes.append(gguf.TokenType.UNKNOWN)
                scores.append(0.0)
            elif re.fullmatch(br"<0x[0-9A-Fa-f]{2}>", piece_bytes):
                toktypes.append(gguf.TokenType.BYTE)
                scores.append(0.0)
            elif idx in added_by_id:
                is_special = bool(added_by_id[idx].get("special", False)) or idx in (bos_id, eos_id)
                toktypes.append(gguf.TokenType.CONTROL if is_special else gguf.TokenType.USER_DEFINED)
                scores.append(0.0)
            else:
                toktypes.append(gguf.TokenType.NORMAL)
                scores.append(-float(first_rank[piece]) if piece in first_rank else 0.0)

        self.gguf_writer.add_tokenizer_model("llama")
        self.gguf_writer.add_tokenizer_pre("default")
        self.gguf_writer.add_token_list(tokens)
        self.gguf_writer.add_token_scores(scores)
        self.gguf_writer.add_token_types(toktypes)

        special_vocab = gguf.SpecialVocab(self.dir_model, n_vocab=n_vocab, load_merges=False)
        if special_vocab.chat_template is None:
            jinja_path = self.dir_model / "chat_template.jinja"
            if jinja_path.is_file():
                special_vocab.chat_template = jinja_path.read_text(encoding="utf-8")
        if special_vocab.chat_template:
            for item in added_by_id.values():
                if item.get("rstrip"):
                    tok_str = item["content"]
                    special_vocab.chat_template = special_vocab.chat_template.replace(tok_str + "\n", tok_str)
        special_vocab.add_to_gguf(self.gguf_writer)
        self.gguf_writer.add_add_bos_token(False)

    def set_vocab(self):
        if (self.dir_model / "tokenizer.model").is_file():
            self._set_vocab_sentencepiece()
            self.gguf_writer.add_add_bos_token(False)
            self._apply_extra_stop_tokens()
            return

        tok_json_path = self.dir_model / "tokenizer.json"
        if tok_json_path.is_file():
            with open(tok_json_path, "r", encoding="utf-8") as f:
                tok_data = json.load(f)
            model_cfg = tok_data.get("model", {})
            if model_cfg.get("type") == "BPE" and model_cfg.get("byte_fallback", False):
                self._set_vocab_spm_from_tokenizer_json(tok_data)
                self._apply_extra_stop_tokens()
                return

        self._set_vocab_gpt2()
        self.gguf_writer.add_add_bos_token(False)
        self._apply_extra_stop_tokens()

    def set_gguf_parameters(self):
        super().set_gguf_parameters()
        hp = self.hparams
        n_layer = self.block_count
        head_dim = int(hp.get("head_dim", hp["hidden_size"] // hp["num_attention_heads"]))
        self.gguf_writer.add_vocab_size(int(hp["vocab_size"]))
        self.gguf_writer.add_rope_dimension_count(head_dim)
        self.gguf_writer.add_layer_norm_rms_eps(float(hp.get("rms_norm_eps", 1e-6)))

        if self._has_local():
            self.gguf_writer.add_sliding_window(int(hp["sliding_window"]))
            self.gguf_writer.add_sliding_window_pattern([self._is_local(il) for il in range(n_layer)])

        softcap = float(hp.get("final_logit_softcapping", 0.0))
        if softcap > 0.0:
            self.gguf_writer.add_final_logit_softcapping(softcap)

        attn_res_blocks = int(hp.get("attn_res_blocks", 0))
        if attn_res_blocks > 0:
            block_size = max(1, math.ceil(n_layer / attn_res_blocks))
            self.gguf_writer.add_attn_res_block_size(block_size)

    @classmethod
    def filter_tensors(cls, item: tuple[str, Callable[[], Tensor]]) -> tuple[str, Callable[[], Tensor]] | None:
        name, _ = item
        if name.startswith("mtp.") or name == "inner.lm_head.weight":
            return None
        return super().filter_tensors(item)

    def tensor_force_quant(self, name: str, new_name: str, bid: int | None, n_dims: int) -> gguf.GGMLQuantizationType | bool:
        if (
            self.match_model_tensor_name(new_name, gguf.MODEL_TENSOR.ATTN_VRES_LAMBDA, bid)
            or self.match_model_tensor_name(new_name, gguf.MODEL_TENSOR.ATTN_RES_QUERY, bid)
            or self.match_model_tensor_name(new_name, gguf.MODEL_TENSOR.FFN_RES_QUERY, bid)
            or self.match_model_tensor_name(new_name, gguf.MODEL_TENSOR.OUTPUT_RES_QUERY, bid)
        ):
            return gguf.GGMLQuantizationType.F32
        return super().tensor_force_quant(name, new_name, bid, n_dims)

    def modify_tensors(self, data_torch: Tensor, name: str, bid: int | None) -> Iterable[tuple[str, Tensor]]:
        if name.endswith((".attn_res_a.key_norm.weight", ".attn_res_m.key_norm.weight", "final_attn_res.key_norm.weight")):
            return
        if name.endswith((".attn_res_a.query", ".attn_res_m.query", "final_attn_res.query")):
            kn_name = name[:-len(".query")] + ".key_norm.weight"
            if kn_name in self.model_tensors:
                data_torch = data_torch.float() * self.model_tensors[kn_name]().float()
            else:
                data_torch = data_torch.float()
            name += ".weight"
        elif name.endswith(".attn.v_lambda"):
            name += ".weight"
            data_torch = data_torch.float().reshape(1)
        yield from super().modify_tensors(data_torch, name, bid)

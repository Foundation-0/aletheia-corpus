"""Strict 4 x 48 suite, verbatim from Stage-1B bench_stage1b_e2e.py."""
def prompts(tok):
    return {
        "det_math_quad": tok("Solve step by step: If 3x + 7 = 28, what is the value of x^2 + 2x?\nSolution:", add_special_tokens=True)["input_ids"],
        "det_count": tok("List the integers from 10 to 30 separated by commas:\n10, 11, 12,", add_special_tokens=True)["input_ids"],
        "det_python_fib": tok("Write a simple Python function `def fib(n):` returning the nth Fibonacci number.\n```python\ndef fib(n):\n", add_special_tokens=True)["input_ids"],
        "det_chat_arith": tok(
            tok.apply_chat_template(
                [{"role": "user", "content": "Compute (19 + 13) * 7 step by step and end with ANSWER: 224."}],
                tokenize=False, add_generation_prompt=True, enable_thinking=False,
            ),
            add_special_tokens=False,
        )["input_ids"],
    }

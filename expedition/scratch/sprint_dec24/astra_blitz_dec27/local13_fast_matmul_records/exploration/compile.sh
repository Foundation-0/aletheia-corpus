cat core.inc linear.inc verify.inc > deliverable/engine.cpp
tmp/local/clang_format/data/bin/clang-format -style='{BasedOnStyle: LLVM, ColumnLimit: 96, AllowShortFunctionsOnASingleLine: InlineOnly}' -i deliverable/engine.cpp
g++ -std=c++17 -O3 -march=native -Wall -Wextra -Werror deliverable/engine.cpp -o engine && ./engine factors circuit stages2 <deliverable/reference.txt && cmp stages stages2

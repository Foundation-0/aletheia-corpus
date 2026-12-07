# PR Draft: `HigherOrderCO/HVM2`

**Target:** `https://github.com/HigherOrderCO/HVM2` (`Apache-2.0`, `isPrivate: false`, `isArchived: false`, 0 open PRs)  
**Patch:** `HVM2.patch`

**Title:**
`fix(io): bound FILE_POINTERS/DYLIBS loops, fix io_close use-after-free, and wire DL_CLOSE`

**Body:**

Three defects in `src/run.c` and `src/run.cu` affect runtime memory safety and dynamic-library closing:

1. **8x out-of-bounds indexing and argument checks on `FILE_POINTERS` and `DYLIBS`:**
   `io_open` and `io_dl_open` looped up to `sizeof(FILE_POINTERS)` and `sizeof(DYLIBS)` (`2048` bytes on 64-bit hosts) instead of the 256-element array lengths (`sizeof(arr) / sizeof(arr[0])`). Opening more than 253 files or 256 dylibs walks directly past the end of those arrays, and `readback_file` / `readback_dylib` did not check `idx >= LEN` before indexing. `io_dl_open` also missed a `tup.elem_len != 2` / `NUM` check before reading `tup.elem_buf[1]` (`lazy`) and left `str.buf` unfreed when all dylib slots were full.

2. **`io_close` use-after-free and dangling descriptor state:**
   On a failed `fclose(fp)`, `io_close` called `ferror(fp)` after `fclose(fp)` had already invalidated `fp` (triggering `-Wuse-after-free` during the `src/run.cu` build), skipped clearing `FILE_POINTERS[idx]`, and allowed `CLOSE` on descriptors `0..2` even though `readback_file` continues returning `stdin`/`stdout`/`stderr`. Clearing `FILE_POINTERS[idx]` before `fclose(fp)`, reporting `errno`, and guarding `idx < 3 || idx >= FILE_POINTERS_LEN` removes the use-after-free and keeps `0..2` intact.

3. **`DL_CLOSE` dispatch, `io_dl_call` `NULL` guard, and `symbol.buf` cleanup:**
   `book_init` in both `src/run.c` and `src/run.cu` registered `"DL_CLOSE"` with `io_dl_open` instead of `io_dl_close`, so `DL_CLOSE` attempted to open a dylib rather than closing one. In `src/run.cu`, `io_dl_close` also took an unused `Book* book` parameter incompatible with `FFn.func` (`Port (*)(GNet*, Port)`). In `io_dl_call`, passing `readback_dylib(...) == NULL` into `dlsym(dl, symbol.buf)` previously triggered `RTLD_DEFAULT` global symbol lookup on glibc instead of returning `IOError/Type`, and `symbol.buf` was not freed on error or return paths; both files now reject `dl == NULL` before `dlsym` and free `symbol.buf`. (Both `io_close` and `io_dl_close` clear the slot before closing to prevent double-close UB, and `src/run.c` aligns stderr diagnostics in `readback_file`/`io_dl_close` with `src/run.cu`.)

### Verification

- `cargo build` and `cargo test --lib` pass (`1 passed`); `nvcc` compiles `src/run.cu` and `gcc` compiles `src/run.c` with the `-Wuse-after-free` warning in `io_close` resolved.
- `./target/debug/hvm run-c` passes on all 5 existing IO programs in `tests/programs/io/` (`basic.hvm`, `invalid-name.hvm`, `open1.hvm`, `open2.hvm`, `open3.hvm`) and returns `IOError/Type` cleanly on an out-of-range `DL_CALL` test program.
- A standalone C harness compiled with `gcc -O1 -g -Werror=use-after-free -Werror=array-bounds -fsanitize=address,undefined -fno-sanitize-recover=all` against `src/run.c` verifies `DL_CLOSE` maps to `io_dl_close`, `io_dl_call` rejects OOB/closed handles with `IOError/Type` without calling `dlsym(NULL)`, `io_dl_open` validates its 2-tuple and frees `str.buf`, `io_dl_call` frees `symbol.buf` on error and success paths, `io_close` rejects descriptors `0..2` and `300`, and all 253 user file slots (`3..255`) and 256 dylib slots (`0..255`) open and close without ASan/UBSan/LSan findings.
- Note: GPU runtime execution (`run-cu`) was not run, `tests/programs/io/` `.bend`/`.hvm` snapshots were left unchanged (since `bend` is not invoked to regenerate `.hvm` fixtures), and the baseline integration snapshot test `test_run_programs` (`tests/programs/empty.hvm`) already differs on current Rust because panic headers now include thread IDs (`thread 'main' (<tid>) panicked`).

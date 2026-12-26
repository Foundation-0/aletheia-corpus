// Lean compiler output
// Module: TusiKashiSchurStiefel
// Imports: public import Init public meta import Init public import TusiKashiSchurStiefel.Tusi public import TusiKashiSchurStiefel.Kashi public import TusiKashiSchurStiefel.Schur public import TusiKashiSchurStiefel.Loewner public import TusiKashiSchurStiefel.Gain public import TusiKashiSchurStiefel.Stiefel
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel_Tusi(uint8_t builtin);
lean_object* initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel_Kashi(uint8_t builtin);
lean_object* initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel_Schur(uint8_t builtin);
lean_object* initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel_Loewner(uint8_t builtin);
lean_object* initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel_Gain(uint8_t builtin);
lean_object* initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel_Stiefel(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel_Tusi(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel_Kashi(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel_Schur(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel_Loewner(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel_Gain(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel_Stiefel(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

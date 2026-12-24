// Lean compiler output
// Module: VergeCore
// Imports: public import Init public meta import Init public import VergeCore.SignedArith public import VergeCore.Lakatos public import VergeCore.EFCompression public import VergeCore.ReverseMath public import VergeCore.ZeroDistortion public import VergeCore.MetaSearch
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
lean_object* initialize_VergeCore_VergeCore_SignedArith(uint8_t builtin);
lean_object* initialize_VergeCore_VergeCore_Lakatos(uint8_t builtin);
lean_object* initialize_VergeCore_VergeCore_EFCompression(uint8_t builtin);
lean_object* initialize_VergeCore_VergeCore_ReverseMath(uint8_t builtin);
lean_object* initialize_VergeCore_VergeCore_ZeroDistortion(uint8_t builtin);
lean_object* initialize_VergeCore_VergeCore_MetaSearch(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_VergeCore_VergeCore(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_VergeCore_VergeCore_SignedArith(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_VergeCore_VergeCore_Lakatos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_VergeCore_VergeCore_EFCompression(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_VergeCore_VergeCore_ReverseMath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_VergeCore_VergeCore_ZeroDistortion(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_VergeCore_VergeCore_MetaSearch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

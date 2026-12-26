// Lean compiler output
// Module: SpinorWY
// Imports: public import Init public meta import Init public import SpinorWY.Factor public import SpinorWY.CompactWY public import SpinorWY.Hopf public import SpinorWY.Rotation public import SpinorWY.PolarMap public import SpinorWY.Schemes public import SpinorWY.Flow public import SpinorWY.GeneralField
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
lean_object* initialize_SpinorWY_SpinorWY_Factor(uint8_t builtin);
lean_object* initialize_SpinorWY_SpinorWY_CompactWY(uint8_t builtin);
lean_object* initialize_SpinorWY_SpinorWY_Hopf(uint8_t builtin);
lean_object* initialize_SpinorWY_SpinorWY_Rotation(uint8_t builtin);
lean_object* initialize_SpinorWY_SpinorWY_PolarMap(uint8_t builtin);
lean_object* initialize_SpinorWY_SpinorWY_Schemes(uint8_t builtin);
lean_object* initialize_SpinorWY_SpinorWY_Flow(uint8_t builtin);
lean_object* initialize_SpinorWY_SpinorWY_GeneralField(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_SpinorWY_SpinorWY(uint8_t builtin) {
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
res = initialize_SpinorWY_SpinorWY_Factor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SpinorWY_SpinorWY_CompactWY(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SpinorWY_SpinorWY_Hopf(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SpinorWY_SpinorWY_Rotation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SpinorWY_SpinorWY_PolarMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SpinorWY_SpinorWY_Schemes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SpinorWY_SpinorWY_Flow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SpinorWY_SpinorWY_GeneralField(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

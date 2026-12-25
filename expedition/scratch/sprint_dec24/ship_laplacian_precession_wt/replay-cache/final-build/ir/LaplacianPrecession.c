// Lean compiler output
// Module: LaplacianPrecession
// Imports: public import Init public meta import Init public import LaplacianPrecession.Stencil public import LaplacianPrecession.Symbol public import LaplacianPrecession.Isotropy public import LaplacianPrecession.Dissipation public import LaplacianPrecession.Precession public import LaplacianPrecession.Trajectory public import LaplacianPrecession.Demodulation public import LaplacianPrecession.PrecessionCarrier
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
lean_object* initialize_LaplacianPrecession_LaplacianPrecession_Stencil(uint8_t builtin);
lean_object* initialize_LaplacianPrecession_LaplacianPrecession_Symbol(uint8_t builtin);
lean_object* initialize_LaplacianPrecession_LaplacianPrecession_Isotropy(uint8_t builtin);
lean_object* initialize_LaplacianPrecession_LaplacianPrecession_Dissipation(uint8_t builtin);
lean_object* initialize_LaplacianPrecession_LaplacianPrecession_Precession(uint8_t builtin);
lean_object* initialize_LaplacianPrecession_LaplacianPrecession_Trajectory(uint8_t builtin);
lean_object* initialize_LaplacianPrecession_LaplacianPrecession_Demodulation(uint8_t builtin);
lean_object* initialize_LaplacianPrecession_LaplacianPrecession_PrecessionCarrier(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LaplacianPrecession_LaplacianPrecession(uint8_t builtin) {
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
res = initialize_LaplacianPrecession_LaplacianPrecession_Stencil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LaplacianPrecession_LaplacianPrecession_Symbol(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LaplacianPrecession_LaplacianPrecession_Isotropy(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LaplacianPrecession_LaplacianPrecession_Dissipation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LaplacianPrecession_LaplacianPrecession_Precession(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LaplacianPrecession_LaplacianPrecession_Trajectory(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LaplacianPrecession_LaplacianPrecession_Demodulation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LaplacianPrecession_LaplacianPrecession_PrecessionCarrier(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

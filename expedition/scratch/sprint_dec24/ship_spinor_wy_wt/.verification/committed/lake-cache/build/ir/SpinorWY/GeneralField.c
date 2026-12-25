// Lean compiler output
// Module: SpinorWY.GeneralField
// Imports: public import Init public meta import Init public import SpinorWY.Rotation public import SpinorWY.Flow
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
lean_object* lp_SpinorWY_dotProduct___at___00SpinorWY_chordSq_spec__0(lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0(lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_perp(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_perp(lean_object* v_n_1_, lean_object* v_a_2_, lean_object* v_a_3_){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___f_7_; lean_object* v___f_8_; lean_object* v___f_9_; 
lean_inc(v_n_1_);
lean_inc(v_a_2_);
v___x_4_ = lp_SpinorWY_dotProduct___at___00SpinorWY_chordSq_spec__0(v_a_2_, v_n_1_);
lean_inc(v_a_3_);
v___x_5_ = lean_apply_1(v_a_2_, v_a_3_);
v___x_6_ = lean_apply_1(v_n_1_, v_a_3_);
v___f_7_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_7_, 0, v___x_4_);
lean_closure_set(v___f_7_, 1, v___x_6_);
v___f_8_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_8_, 0, v___f_7_);
v___f_9_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_9_, 0, v___x_5_);
lean_closure_set(v___f_9_, 1, v___f_8_);
return v___f_9_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_SpinorWY_SpinorWY_Rotation(uint8_t builtin);
lean_object* initialize_SpinorWY_SpinorWY_Flow(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_SpinorWY_SpinorWY_GeneralField(uint8_t builtin) {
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
res = initialize_SpinorWY_SpinorWY_Rotation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SpinorWY_SpinorWY_Flow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

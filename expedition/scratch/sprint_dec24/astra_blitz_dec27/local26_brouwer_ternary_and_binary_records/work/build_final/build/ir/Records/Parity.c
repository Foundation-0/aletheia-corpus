// Lean compiler output
// Module: Records.Parity
// Imports: public import Init public meta import Init public import Records.Johnson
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_neg(lean_object*);
static lean_once_cell_t lp_IntegerBounds_Bounds_sign___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_IntegerBounds_Bounds_sign___closed__0;
static lean_once_cell_t lp_IntegerBounds_Bounds_sign___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_IntegerBounds_Bounds_sign___closed__1;
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_sign(lean_object*, lean_object*);
static lean_object* _init_lp_IntegerBounds_Bounds_sign___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lean_unsigned_to_nat(1u);
v___x_2_ = lean_nat_to_int(v___x_1_);
return v___x_2_;
}
}
static lean_object* _init_lp_IntegerBounds_Bounds_sign___closed__1(void){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_3_ = lean_obj_once(&lp_IntegerBounds_Bounds_sign___closed__0, &lp_IntegerBounds_Bounds_sign___closed__0_once, _init_lp_IntegerBounds_Bounds_sign___closed__0);
v___x_4_ = lean_int_neg(v___x_3_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_sign(lean_object* v_c_5_, lean_object* v_i_6_){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; uint8_t v___x_9_; 
v___x_7_ = lean_apply_1(v_c_5_, v_i_6_);
v___x_8_ = lean_unsigned_to_nat(1u);
v___x_9_ = lean_nat_dec_eq(v___x_7_, v___x_8_);
lean_dec(v___x_7_);
if (v___x_9_ == 0)
{
lean_object* v___x_10_; 
v___x_10_ = lean_obj_once(&lp_IntegerBounds_Bounds_sign___closed__0, &lp_IntegerBounds_Bounds_sign___closed__0_once, _init_lp_IntegerBounds_Bounds_sign___closed__0);
return v___x_10_;
}
else
{
lean_object* v___x_11_; 
v___x_11_ = lean_obj_once(&lp_IntegerBounds_Bounds_sign___closed__1, &lp_IntegerBounds_Bounds_sign___closed__1_once, _init_lp_IntegerBounds_Bounds_sign___closed__1);
return v___x_11_;
}
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_IntegerBounds_Records_Johnson(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_IntegerBounds_Records_Parity(uint8_t builtin) {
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
res = initialize_IntegerBounds_Records_Johnson(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

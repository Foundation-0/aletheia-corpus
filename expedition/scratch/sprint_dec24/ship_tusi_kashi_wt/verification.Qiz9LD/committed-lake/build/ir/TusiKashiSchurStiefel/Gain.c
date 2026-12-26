// Lean compiler output
// Module: TusiKashiSchurStiefel.Gain
// Imports: public import Init public meta import Init public import Mathlib.Algebra.Order.Star.Real public import TusiKashiSchurStiefel.Loewner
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
lean_object* lp_mathlib_Field_toDivisionRing___redArg(lean_object*);
lean_object* lp_mathlib_DivisionRing_toDivInvMonoid___redArg(lean_object*);
lean_object* lp_mathlib_CommRing_toCommMonoid___redArg(lean_object*);
lean_object* lp_mathlib_Finset_prod___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Matrix_detRowAlternating___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Equiv_refl___redArg();
lean_object* lp_mathlib_Field_toSemifield___redArg(lean_object*);
lean_object* lp_mathlib_instDistribOfSemiring___redArg(lean_object*);
lean_object* lp_mathlib_Ring_toAddGroupWithOne___redArg(lean_object*);
lean_object* lp_mathlib_Matrix_vecEmpty___boxed(lean_object*, lean_object*);
lean_object* lp_mathlib_Matrix_vecCons___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_corrCov___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_corrCov___redArg___closed__0;
static const lean_closure_object lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_corrCov___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_mathlib_Matrix_vecEmpty___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))} };
static const lean_object* lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_corrCov___redArg___closed__1 = (const lean_object*)&lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_corrCov___redArg___closed__1_value;
LEAN_EXPORT lean_object* lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_corrCov___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_corrCov(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_diagGain___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_diagGain___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_diagGain(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_corrCov___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lp_mathlib_Equiv_refl___redArg();
return v___x_1_;
}
}
LEAN_EXPORT lean_object* lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_corrCov___redArg(lean_object* v_inst_3_, lean_object* v_00_u03c1_4_, lean_object* v_a_5_, lean_object* v_a_6_){
_start:
{
lean_object* v___x_7_; lean_object* v_toCommSemiring_8_; lean_object* v___x_9_; lean_object* v_toAdd_10_; lean_object* v___x_11_; lean_object* v_toRing_12_; lean_object* v___x_13_; lean_object* v_toAddMonoidWithOne_14_; lean_object* v_toOne_15_; lean_object* v___x_16_; lean_object* v_toFun_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_7_ = lp_mathlib_Field_toSemifield___redArg(v_inst_3_);
v_toCommSemiring_8_ = lean_ctor_get(v___x_7_, 0);
lean_inc_ref(v_toCommSemiring_8_);
lean_dec_ref(v___x_7_);
v___x_9_ = lp_mathlib_instDistribOfSemiring___redArg(v_toCommSemiring_8_);
v_toAdd_10_ = lean_ctor_get(v___x_9_, 1);
lean_inc(v_toAdd_10_);
lean_dec_ref(v___x_9_);
v___x_11_ = lp_mathlib_Field_toDivisionRing___redArg(v_inst_3_);
v_toRing_12_ = lean_ctor_get(v___x_11_, 0);
lean_inc_ref(v_toRing_12_);
lean_dec_ref(v___x_11_);
v___x_13_ = lp_mathlib_Ring_toAddGroupWithOne___redArg(v_toRing_12_);
v_toAddMonoidWithOne_14_ = lean_ctor_get(v___x_13_, 1);
lean_inc_ref(v_toAddMonoidWithOne_14_);
lean_dec_ref(v___x_13_);
v_toOne_15_ = lean_ctor_get(v_toAddMonoidWithOne_14_, 2);
lean_inc(v_toOne_15_);
lean_dec_ref(v_toAddMonoidWithOne_14_);
v___x_16_ = lean_obj_once(&lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_corrCov___redArg___closed__0, &lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_corrCov___redArg___closed__0_once, _init_lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_corrCov___redArg___closed__0);
v_toFun_17_ = lean_ctor_get(v___x_16_, 0);
v___x_18_ = lean_unsigned_to_nat(0u);
v___x_19_ = ((lean_object*)(lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_corrCov___redArg___closed__1));
lean_inc_n(v_00_u03c1_4_, 2);
v___x_20_ = lean_alloc_closure((void*)(lp_mathlib_Matrix_vecCons___boxed), 5, 4);
lean_closure_set(v___x_20_, 0, lean_box(0));
lean_closure_set(v___x_20_, 1, v___x_18_);
lean_closure_set(v___x_20_, 2, v_00_u03c1_4_);
lean_closure_set(v___x_20_, 3, v___x_19_);
v___x_21_ = lean_unsigned_to_nat(1u);
v___x_22_ = lean_apply_2(v_toAdd_10_, v_toOne_15_, v_00_u03c1_4_);
lean_inc(v___x_22_);
v___x_23_ = lean_alloc_closure((void*)(lp_mathlib_Matrix_vecCons___boxed), 5, 4);
lean_closure_set(v___x_23_, 0, lean_box(0));
lean_closure_set(v___x_23_, 1, v___x_21_);
lean_closure_set(v___x_23_, 2, v___x_22_);
lean_closure_set(v___x_23_, 3, v___x_20_);
v___x_24_ = lean_alloc_closure((void*)(lp_mathlib_Matrix_vecCons___boxed), 5, 4);
lean_closure_set(v___x_24_, 0, lean_box(0));
lean_closure_set(v___x_24_, 1, v___x_18_);
lean_closure_set(v___x_24_, 2, v___x_22_);
lean_closure_set(v___x_24_, 3, v___x_19_);
v___x_25_ = lean_alloc_closure((void*)(lp_mathlib_Matrix_vecCons___boxed), 5, 4);
lean_closure_set(v___x_25_, 0, lean_box(0));
lean_closure_set(v___x_25_, 1, v___x_21_);
lean_closure_set(v___x_25_, 2, v_00_u03c1_4_);
lean_closure_set(v___x_25_, 3, v___x_24_);
v___x_26_ = lean_alloc_closure((void*)(lp_mathlib_Matrix_vecCons___boxed), 5, 4);
lean_closure_set(v___x_26_, 0, lean_box(0));
lean_closure_set(v___x_26_, 1, v___x_18_);
lean_closure_set(v___x_26_, 2, v___x_25_);
lean_closure_set(v___x_26_, 3, v___x_19_);
v___x_27_ = lean_alloc_closure((void*)(lp_mathlib_Matrix_vecCons___boxed), 5, 4);
lean_closure_set(v___x_27_, 0, lean_box(0));
lean_closure_set(v___x_27_, 1, v___x_21_);
lean_closure_set(v___x_27_, 2, v___x_23_);
lean_closure_set(v___x_27_, 3, v___x_26_);
lean_inc(v_toFun_17_);
v___x_28_ = lean_apply_3(v_toFun_17_, v___x_27_, v_a_5_, v_a_6_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_corrCov(lean_object* v_K_29_, lean_object* v_inst_30_, lean_object* v_00_u03c1_31_, lean_object* v_a_32_, lean_object* v_a_33_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_corrCov___redArg(v_inst_30_, v_00_u03c1_31_, v_a_32_, v_a_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_diagGain___redArg___lam__0(lean_object* v_V_35_, lean_object* v_i_36_){
_start:
{
lean_object* v___x_37_; 
lean_inc(v_i_36_);
v___x_37_ = lean_apply_2(v_V_35_, v_i_36_, v_i_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_diagGain___redArg(lean_object* v_inst_38_, lean_object* v_inst_39_, lean_object* v_inst_40_, lean_object* v_V_41_){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v_toDiv_44_; lean_object* v_toCommRing_45_; lean_object* v___f_46_; lean_object* v___x_47_; lean_object* v___x_48_; lean_object* v___x_98__overap_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
lean_inc_ref(v_inst_40_);
v___x_42_ = lp_mathlib_Field_toDivisionRing___redArg(v_inst_40_);
v___x_43_ = lp_mathlib_DivisionRing_toDivInvMonoid___redArg(v___x_42_);
lean_dec_ref(v___x_42_);
v_toDiv_44_ = lean_ctor_get(v___x_43_, 2);
lean_inc(v_toDiv_44_);
lean_dec_ref(v___x_43_);
v_toCommRing_45_ = lean_ctor_get(v_inst_40_, 0);
lean_inc_ref(v_toCommRing_45_);
lean_dec_ref(v_inst_40_);
lean_inc(v_V_41_);
v___f_46_ = lean_alloc_closure((void*)(lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_diagGain___redArg___lam__0), 2, 1);
lean_closure_set(v___f_46_, 0, v_V_41_);
v___x_47_ = lp_mathlib_CommRing_toCommMonoid___redArg(v_toCommRing_45_);
lean_inc(v_inst_38_);
v___x_48_ = lp_mathlib_Finset_prod___redArg(v___x_47_, v_inst_38_, v___f_46_);
lean_dec_ref(v___x_47_);
v___x_98__overap_49_ = lp_mathlib_Matrix_detRowAlternating___redArg(v_inst_39_, v_inst_38_, v_toCommRing_45_);
v___x_50_ = lean_apply_1(v___x_98__overap_49_, v_V_41_);
v___x_51_ = lean_apply_2(v_toDiv_44_, v___x_48_, v___x_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_diagGain(lean_object* v_n_52_, lean_object* v_K_53_, lean_object* v_inst_54_, lean_object* v_inst_55_, lean_object* v_inst_56_, lean_object* v_V_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = lp_TusiKashiSchurStiefel_TusiKashiSchurStiefel_diagGain___redArg(v_inst_54_, v_inst_55_, v_inst_56_, v_V_57_);
return v___x_58_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Algebra_Order_Star_Real(uint8_t builtin);
lean_object* initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel_Loewner(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel_Gain(uint8_t builtin) {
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
res = initialize_mathlib_Mathlib_Algebra_Order_Star_Real(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_TusiKashiSchurStiefel_TusiKashiSchurStiefel_Loewner(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

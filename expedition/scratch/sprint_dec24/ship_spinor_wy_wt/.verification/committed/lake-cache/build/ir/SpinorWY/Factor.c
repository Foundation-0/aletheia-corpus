// Lean compiler output
// Module: SpinorWY.Factor
// Imports: public import Init public meta import Init public import Mathlib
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
extern lean_object* lp_mathlib_Complex_instAddCommMonoid;
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_one;
lean_object* lp_mathlib_Complex_ofReal(lean_object*);
extern lean_object* lp_mathlib_Complex_instZero;
lean_object* lp_mathlib_Matrix_diagonal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* lp_mathlib_Complex_instMul;
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0(lean_object*, lean_object*);
lean_object* lp_mathlib_Matrix_vecMulVec___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(lean_object*, lean_object*);
lean_object* l_instSMulOfMul___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Complex_mulAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_dotProduct___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_SpinorWY_SpinorWY_rankOne___redArg___lam__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_SpinorWY_SpinorWY_rankOne___redArg___lam__0___closed__0;
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_rankOne___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_rankOne___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_rankOne___redArg___lam__1(lean_object*, lean_object*);
static const lean_closure_object lp_SpinorWY_SpinorWY_rankOne___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_SpinorWY_SpinorWY_rankOne___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_SpinorWY_SpinorWY_rankOne___redArg___closed__0 = (const lean_object*)&lp_SpinorWY_SpinorWY_rankOne___redArg___closed__0_value;
static const lean_closure_object lp_SpinorWY_SpinorWY_rankOne___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_SpinorWY_SpinorWY_rankOne___redArg___closed__1 = (const lean_object*)&lp_SpinorWY_SpinorWY_rankOne___redArg___closed__1_value;
static const lean_closure_object lp_SpinorWY_SpinorWY_rankOne___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instSMulOfMul___redArg___lam__0, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_SpinorWY_SpinorWY_rankOne___redArg___closed__1_value)} };
static const lean_object* lp_SpinorWY_SpinorWY_rankOne___redArg___closed__2 = (const lean_object*)&lp_SpinorWY_SpinorWY_rankOne___redArg___closed__2_value;
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_rankOne___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_rankOne(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_chronProd___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_chronProd___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_chronProd___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_chronProd___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_chronProd___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_chronProd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_chronProd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_stdProd___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_stdProd___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_stdProd___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_stdProd___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_stdProd___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_stdProd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_stdProd___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_lp_SpinorWY_SpinorWY_rankOne___redArg___lam__0___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_one;
v___x_2_ = lp_mathlib_Complex_ofReal(v___x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_rankOne___redArg___lam__0(lean_object* v_x_3_){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = lean_obj_once(&lp_SpinorWY_SpinorWY_rankOne___redArg___lam__0___closed__0, &lp_SpinorWY_SpinorWY_rankOne___redArg___lam__0___closed__0_once, _init_lp_SpinorWY_SpinorWY_rankOne___redArg___lam__0___closed__0);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_rankOne___redArg___lam__0___boxed(lean_object* v_x_5_){
_start:
{
lean_object* v_res_6_; 
v_res_6_ = lp_SpinorWY_SpinorWY_rankOne___redArg___lam__0(v_x_5_);
lean_dec(v_x_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_rankOne___redArg___lam__1(lean_object* v_u_7_, lean_object* v___y_8_){
_start:
{
lean_object* v___x_9_; lean_object* v_re_10_; lean_object* v_im_11_; lean_object* v___x_13_; uint8_t v_isShared_14_; uint8_t v_isSharedCheck_19_; 
v___x_9_ = lean_apply_1(v_u_7_, v___y_8_);
v_re_10_ = lean_ctor_get(v___x_9_, 0);
v_im_11_ = lean_ctor_get(v___x_9_, 1);
v_isSharedCheck_19_ = !lean_is_exclusive(v___x_9_);
if (v_isSharedCheck_19_ == 0)
{
v___x_13_ = v___x_9_;
v_isShared_14_ = v_isSharedCheck_19_;
goto v_resetjp_12_;
}
else
{
lean_inc(v_im_11_);
lean_inc(v_re_10_);
lean_dec(v___x_9_);
v___x_13_ = lean_box(0);
v_isShared_14_ = v_isSharedCheck_19_;
goto v_resetjp_12_;
}
v_resetjp_12_:
{
lean_object* v___f_15_; lean_object* v___x_17_; 
v___f_15_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_15_, 0, v_im_11_);
if (v_isShared_14_ == 0)
{
lean_ctor_set(v___x_13_, 1, v___f_15_);
v___x_17_ = v___x_13_;
goto v_reusejp_16_;
}
else
{
lean_object* v_reuseFailAlloc_18_; 
v_reuseFailAlloc_18_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_18_, 0, v_re_10_);
lean_ctor_set(v_reuseFailAlloc_18_, 1, v___f_15_);
v___x_17_ = v_reuseFailAlloc_18_;
goto v_reusejp_16_;
}
v_reusejp_16_:
{
return v___x_17_;
}
}
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_rankOne___redArg(lean_object* v_inst_24_, lean_object* v_u_25_, lean_object* v_00_u03c4_26_, lean_object* v_a_27_, lean_object* v_a_28_){
_start:
{
lean_object* v_re_29_; lean_object* v_im_30_; lean_object* v___f_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v_re_34_; lean_object* v_im_35_; lean_object* v___f_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___f_39_; lean_object* v___x_40_; lean_object* v_re_41_; lean_object* v_im_42_; lean_object* v___x_44_; uint8_t v_isShared_45_; uint8_t v_isSharedCheck_53_; 
v_re_29_ = lean_ctor_get(v_00_u03c4_26_, 0);
lean_inc(v_re_29_);
v_im_30_ = lean_ctor_get(v_00_u03c4_26_, 1);
lean_inc(v_im_30_);
lean_dec_ref(v_00_u03c4_26_);
v___f_31_ = ((lean_object*)(lp_SpinorWY_SpinorWY_rankOne___redArg___closed__0));
v___x_32_ = lp_mathlib_Complex_instZero;
lean_inc(v_a_28_);
lean_inc(v_a_27_);
v___x_33_ = lp_mathlib_Matrix_diagonal___redArg(v_inst_24_, v___x_32_, v___f_31_, v_a_27_, v_a_28_);
v_re_34_ = lean_ctor_get(v___x_33_, 0);
lean_inc(v_re_34_);
v_im_35_ = lean_ctor_get(v___x_33_, 1);
lean_inc(v_im_35_);
lean_dec(v___x_33_);
lean_inc_ref(v_u_25_);
v___f_36_ = lean_alloc_closure((void*)(lp_SpinorWY_SpinorWY_rankOne___redArg___lam__1), 2, 1);
lean_closure_set(v___f_36_, 0, v_u_25_);
v___x_37_ = lp_mathlib_Complex_instMul;
v___x_38_ = lp_mathlib_Matrix_vecMulVec___redArg(v___x_37_, v_u_25_, v___f_36_, v_a_27_, v_a_28_);
v___f_39_ = ((lean_object*)(lp_SpinorWY_SpinorWY_rankOne___redArg___closed__2));
v___x_40_ = lp_mathlib_Complex_mulAux___redArg(v___f_39_, v_re_29_, v_im_30_, v___x_38_);
v_re_41_ = lean_ctor_get(v___x_40_, 0);
v_im_42_ = lean_ctor_get(v___x_40_, 1);
v_isSharedCheck_53_ = !lean_is_exclusive(v___x_40_);
if (v_isSharedCheck_53_ == 0)
{
v___x_44_ = v___x_40_;
v_isShared_45_ = v_isSharedCheck_53_;
goto v_resetjp_43_;
}
else
{
lean_inc(v_im_42_);
lean_inc(v_re_41_);
lean_dec(v___x_40_);
v___x_44_ = lean_box(0);
v_isShared_45_ = v_isSharedCheck_53_;
goto v_resetjp_43_;
}
v_resetjp_43_:
{
lean_object* v___f_46_; lean_object* v___f_47_; lean_object* v___f_48_; lean_object* v___f_49_; lean_object* v___x_51_; 
v___f_46_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_46_, 0, v_re_41_);
v___f_47_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_47_, 0, v_re_34_);
lean_closure_set(v___f_47_, 1, v___f_46_);
v___f_48_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_48_, 0, v_im_42_);
v___f_49_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_49_, 0, v_im_35_);
lean_closure_set(v___f_49_, 1, v___f_48_);
if (v_isShared_45_ == 0)
{
lean_ctor_set(v___x_44_, 1, v___f_49_);
lean_ctor_set(v___x_44_, 0, v___f_47_);
v___x_51_ = v___x_44_;
goto v_reusejp_50_;
}
else
{
lean_object* v_reuseFailAlloc_52_; 
v_reuseFailAlloc_52_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_52_, 0, v___f_47_);
lean_ctor_set(v_reuseFailAlloc_52_, 1, v___f_49_);
v___x_51_ = v_reuseFailAlloc_52_;
goto v_reusejp_50_;
}
v_reusejp_50_:
{
return v___x_51_;
}
}
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_rankOne(lean_object* v_00_u03b9_54_, lean_object* v_inst_55_, lean_object* v_u_56_, lean_object* v_00_u03c4_57_, lean_object* v_a_58_, lean_object* v_a_59_){
_start:
{
lean_object* v___x_60_; 
v___x_60_ = lp_SpinorWY_SpinorWY_rankOne___redArg(v_inst_55_, v_u_56_, v_00_u03c4_57_, v_a_58_, v_a_59_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_chronProd___redArg___lam__0(lean_object* v_inst_61_, lean_object* v___x_62_, lean_object* v___x_63_, lean_object* v_a_64_, lean_object* v_j_65_){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = lp_SpinorWY_SpinorWY_rankOne___redArg(v_inst_61_, v___x_62_, v___x_63_, v_a_64_, v_j_65_);
return v___x_66_;
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_chronProd___redArg___lam__1___boxed(lean_object* v_inst_67_, lean_object* v_inst_68_, lean_object* v_u_69_, lean_object* v_00_u03c4_70_, lean_object* v_n_71_, lean_object* v_a_72_, lean_object* v_j_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = lp_SpinorWY_SpinorWY_chronProd___redArg___lam__1(v_inst_67_, v_inst_68_, v_u_69_, v_00_u03c4_70_, v_n_71_, v_a_72_, v_j_73_);
lean_dec(v_n_71_);
return v_res_74_;
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_chronProd___redArg(lean_object* v_inst_75_, lean_object* v_inst_76_, lean_object* v_u_77_, lean_object* v_00_u03c4_78_, lean_object* v_x_79_, lean_object* v_a_80_, lean_object* v_a_81_){
_start:
{
lean_object* v___x_82_; lean_object* v_zero_83_; uint8_t v_isZero_84_; 
v___x_82_ = lp_mathlib_Complex_instAddCommMonoid;
v_zero_83_ = lean_unsigned_to_nat(0u);
v_isZero_84_ = lean_nat_dec_eq(v_x_79_, v_zero_83_);
if (v_isZero_84_ == 1)
{
lean_object* v___f_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
lean_dec_ref(v_00_u03c4_78_);
lean_dec_ref(v_u_77_);
lean_dec(v_inst_75_);
v___f_85_ = ((lean_object*)(lp_SpinorWY_SpinorWY_rankOne___redArg___closed__0));
v___x_86_ = lp_mathlib_Complex_instZero;
v___x_87_ = lp_mathlib_Matrix_diagonal___redArg(v_inst_76_, v___x_86_, v___f_85_, v_a_80_, v_a_81_);
return v___x_87_;
}
else
{
lean_object* v___x_88_; lean_object* v_one_89_; lean_object* v_n_90_; lean_object* v___f_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___f_94_; lean_object* v___x_95_; 
v___x_88_ = lp_mathlib_Complex_instMul;
v_one_89_ = lean_unsigned_to_nat(1u);
v_n_90_ = lean_nat_sub(v_x_79_, v_one_89_);
lean_inc_n(v_n_90_, 2);
lean_inc_ref(v_00_u03c4_78_);
lean_inc_ref(v_u_77_);
lean_inc_ref(v_inst_76_);
lean_inc(v_inst_75_);
v___f_91_ = lean_alloc_closure((void*)(lp_SpinorWY_SpinorWY_chronProd___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_91_, 0, v_inst_75_);
lean_closure_set(v___f_91_, 1, v_inst_76_);
lean_closure_set(v___f_91_, 2, v_u_77_);
lean_closure_set(v___f_91_, 3, v_00_u03c4_78_);
lean_closure_set(v___f_91_, 4, v_n_90_);
lean_closure_set(v___f_91_, 5, v_a_81_);
v___x_92_ = lean_apply_1(v_u_77_, v_n_90_);
v___x_93_ = lean_apply_1(v_00_u03c4_78_, v_n_90_);
v___f_94_ = lean_alloc_closure((void*)(lp_SpinorWY_SpinorWY_chronProd___redArg___lam__0), 5, 4);
lean_closure_set(v___f_94_, 0, v_inst_76_);
lean_closure_set(v___f_94_, 1, v___x_92_);
lean_closure_set(v___f_94_, 2, v___x_93_);
lean_closure_set(v___f_94_, 3, v_a_80_);
v___x_95_ = lp_mathlib_dotProduct___redArg(v_inst_75_, v___x_88_, v___x_82_, v___f_94_, v___f_91_);
return v___x_95_;
}
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_chronProd___redArg___lam__1(lean_object* v_inst_96_, lean_object* v_inst_97_, lean_object* v_u_98_, lean_object* v_00_u03c4_99_, lean_object* v_n_100_, lean_object* v_a_101_, lean_object* v_j_102_){
_start:
{
lean_object* v___x_103_; 
v___x_103_ = lp_SpinorWY_SpinorWY_chronProd___redArg(v_inst_96_, v_inst_97_, v_u_98_, v_00_u03c4_99_, v_n_100_, v_j_102_, v_a_101_);
return v___x_103_;
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_chronProd___redArg___boxed(lean_object* v_inst_104_, lean_object* v_inst_105_, lean_object* v_u_106_, lean_object* v_00_u03c4_107_, lean_object* v_x_108_, lean_object* v_a_109_, lean_object* v_a_110_){
_start:
{
lean_object* v_res_111_; 
v_res_111_ = lp_SpinorWY_SpinorWY_chronProd___redArg(v_inst_104_, v_inst_105_, v_u_106_, v_00_u03c4_107_, v_x_108_, v_a_109_, v_a_110_);
lean_dec(v_x_108_);
return v_res_111_;
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_chronProd(lean_object* v_00_u03b9_112_, lean_object* v_inst_113_, lean_object* v_inst_114_, lean_object* v_u_115_, lean_object* v_00_u03c4_116_, lean_object* v_x_117_, lean_object* v_a_118_, lean_object* v_a_119_){
_start:
{
lean_object* v___x_120_; 
v___x_120_ = lp_SpinorWY_SpinorWY_chronProd___redArg(v_inst_113_, v_inst_114_, v_u_115_, v_00_u03c4_116_, v_x_117_, v_a_118_, v_a_119_);
return v___x_120_;
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_chronProd___boxed(lean_object* v_00_u03b9_121_, lean_object* v_inst_122_, lean_object* v_inst_123_, lean_object* v_u_124_, lean_object* v_00_u03c4_125_, lean_object* v_x_126_, lean_object* v_a_127_, lean_object* v_a_128_){
_start:
{
lean_object* v_res_129_; 
v_res_129_ = lp_SpinorWY_SpinorWY_chronProd(v_00_u03b9_121_, v_inst_122_, v_inst_123_, v_u_124_, v_00_u03c4_125_, v_x_126_, v_a_127_, v_a_128_);
lean_dec(v_x_126_);
return v_res_129_;
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_stdProd___redArg___lam__0(lean_object* v_inst_130_, lean_object* v___x_131_, lean_object* v___x_132_, lean_object* v_a_133_, lean_object* v_j_134_){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = lp_SpinorWY_SpinorWY_rankOne___redArg(v_inst_130_, v___x_131_, v___x_132_, v_j_134_, v_a_133_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_stdProd___redArg___lam__1___boxed(lean_object* v_inst_136_, lean_object* v_inst_137_, lean_object* v_u_138_, lean_object* v_00_u03c4_139_, lean_object* v_n_140_, lean_object* v_a_141_, lean_object* v_j_142_){
_start:
{
lean_object* v_res_143_; 
v_res_143_ = lp_SpinorWY_SpinorWY_stdProd___redArg___lam__1(v_inst_136_, v_inst_137_, v_u_138_, v_00_u03c4_139_, v_n_140_, v_a_141_, v_j_142_);
lean_dec(v_n_140_);
return v_res_143_;
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_stdProd___redArg(lean_object* v_inst_144_, lean_object* v_inst_145_, lean_object* v_u_146_, lean_object* v_00_u03c4_147_, lean_object* v_x_148_, lean_object* v_a_149_, lean_object* v_a_150_){
_start:
{
lean_object* v___x_151_; lean_object* v_zero_152_; uint8_t v_isZero_153_; 
v___x_151_ = lp_mathlib_Complex_instAddCommMonoid;
v_zero_152_ = lean_unsigned_to_nat(0u);
v_isZero_153_ = lean_nat_dec_eq(v_x_148_, v_zero_152_);
if (v_isZero_153_ == 1)
{
lean_object* v___f_154_; lean_object* v___x_155_; lean_object* v___x_156_; 
lean_dec_ref(v_00_u03c4_147_);
lean_dec_ref(v_u_146_);
lean_dec(v_inst_144_);
v___f_154_ = ((lean_object*)(lp_SpinorWY_SpinorWY_rankOne___redArg___closed__0));
v___x_155_ = lp_mathlib_Complex_instZero;
v___x_156_ = lp_mathlib_Matrix_diagonal___redArg(v_inst_145_, v___x_155_, v___f_154_, v_a_149_, v_a_150_);
return v___x_156_;
}
else
{
lean_object* v___x_157_; lean_object* v_one_158_; lean_object* v_n_159_; lean_object* v___f_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___f_163_; lean_object* v___x_164_; 
v___x_157_ = lp_mathlib_Complex_instMul;
v_one_158_ = lean_unsigned_to_nat(1u);
v_n_159_ = lean_nat_sub(v_x_148_, v_one_158_);
lean_inc_n(v_n_159_, 2);
lean_inc_ref(v_00_u03c4_147_);
lean_inc_ref(v_u_146_);
lean_inc_ref(v_inst_145_);
lean_inc(v_inst_144_);
v___f_160_ = lean_alloc_closure((void*)(lp_SpinorWY_SpinorWY_stdProd___redArg___lam__1___boxed), 7, 6);
lean_closure_set(v___f_160_, 0, v_inst_144_);
lean_closure_set(v___f_160_, 1, v_inst_145_);
lean_closure_set(v___f_160_, 2, v_u_146_);
lean_closure_set(v___f_160_, 3, v_00_u03c4_147_);
lean_closure_set(v___f_160_, 4, v_n_159_);
lean_closure_set(v___f_160_, 5, v_a_149_);
v___x_161_ = lean_apply_1(v_u_146_, v_n_159_);
v___x_162_ = lean_apply_1(v_00_u03c4_147_, v_n_159_);
v___f_163_ = lean_alloc_closure((void*)(lp_SpinorWY_SpinorWY_stdProd___redArg___lam__0), 5, 4);
lean_closure_set(v___f_163_, 0, v_inst_145_);
lean_closure_set(v___f_163_, 1, v___x_161_);
lean_closure_set(v___f_163_, 2, v___x_162_);
lean_closure_set(v___f_163_, 3, v_a_150_);
v___x_164_ = lp_mathlib_dotProduct___redArg(v_inst_144_, v___x_157_, v___x_151_, v___f_160_, v___f_163_);
return v___x_164_;
}
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_stdProd___redArg___lam__1(lean_object* v_inst_165_, lean_object* v_inst_166_, lean_object* v_u_167_, lean_object* v_00_u03c4_168_, lean_object* v_n_169_, lean_object* v_a_170_, lean_object* v_j_171_){
_start:
{
lean_object* v___x_172_; 
v___x_172_ = lp_SpinorWY_SpinorWY_stdProd___redArg(v_inst_165_, v_inst_166_, v_u_167_, v_00_u03c4_168_, v_n_169_, v_a_170_, v_j_171_);
return v___x_172_;
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_stdProd___redArg___boxed(lean_object* v_inst_173_, lean_object* v_inst_174_, lean_object* v_u_175_, lean_object* v_00_u03c4_176_, lean_object* v_x_177_, lean_object* v_a_178_, lean_object* v_a_179_){
_start:
{
lean_object* v_res_180_; 
v_res_180_ = lp_SpinorWY_SpinorWY_stdProd___redArg(v_inst_173_, v_inst_174_, v_u_175_, v_00_u03c4_176_, v_x_177_, v_a_178_, v_a_179_);
lean_dec(v_x_177_);
return v_res_180_;
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_stdProd(lean_object* v_00_u03b9_181_, lean_object* v_inst_182_, lean_object* v_inst_183_, lean_object* v_u_184_, lean_object* v_00_u03c4_185_, lean_object* v_x_186_, lean_object* v_a_187_, lean_object* v_a_188_){
_start:
{
lean_object* v___x_189_; 
v___x_189_ = lp_SpinorWY_SpinorWY_stdProd___redArg(v_inst_182_, v_inst_183_, v_u_184_, v_00_u03c4_185_, v_x_186_, v_a_187_, v_a_188_);
return v___x_189_;
}
}
LEAN_EXPORT lean_object* lp_SpinorWY_SpinorWY_stdProd___boxed(lean_object* v_00_u03b9_190_, lean_object* v_inst_191_, lean_object* v_inst_192_, lean_object* v_u_193_, lean_object* v_00_u03c4_194_, lean_object* v_x_195_, lean_object* v_a_196_, lean_object* v_a_197_){
_start:
{
lean_object* v_res_198_; 
v_res_198_ = lp_SpinorWY_SpinorWY_stdProd(v_00_u03b9_190_, v_inst_191_, v_inst_192_, v_u_193_, v_00_u03c4_194_, v_x_195_, v_a_196_, v_a_197_);
lean_dec(v_x_195_);
return v_res_198_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_SpinorWY_SpinorWY_Factor(uint8_t builtin) {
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
res = initialize_mathlib_Mathlib(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

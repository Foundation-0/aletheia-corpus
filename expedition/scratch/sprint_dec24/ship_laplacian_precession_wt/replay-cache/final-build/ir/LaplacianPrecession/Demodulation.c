// Lean compiler output
// Module: LaplacianPrecession.Demodulation
// Imports: public import Init public meta import Init public import Mathlib.Analysis.Complex.Trigonometric public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic public import Mathlib.Algebra.Module.Pi public import Mathlib.Tactic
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
lean_object* lp_mathlib_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00NNReal_instSemiring_spec__2_spec__3_spec__4_spec__5(lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lp_mathlib_Complex_ofReal(lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0(lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession_delta___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession_delta___closed__0;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_delta(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Complex_mulAux___at___00LaplacianPrecession_delta2_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3(lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2(lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00LaplacianPrecession_delta2_spec__0(lean_object*);
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession_delta2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession_delta2___closed__0;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_delta2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3_spec__5___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession_delta___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lean_unsigned_to_nat(1u);
v___x_2_ = lean_nat_to_int(v___x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_delta(lean_object* v_00_u03c8_3_, lean_object* v_t_4_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v_re_8_; lean_object* v_im_9_; lean_object* v___x_10_; lean_object* v_re_11_; lean_object* v_im_12_; lean_object* v___x_14_; uint8_t v_isShared_15_; uint8_t v_isSharedCheck_23_; 
v___x_5_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession_delta___closed__0, &lp_LaplacianPrecession_LaplacianPrecession_delta___closed__0_once, _init_lp_LaplacianPrecession_LaplacianPrecession_delta___closed__0);
v___x_6_ = lean_int_add(v_t_4_, v___x_5_);
lean_inc_ref(v_00_u03c8_3_);
v___x_7_ = lean_apply_1(v_00_u03c8_3_, v___x_6_);
v_re_8_ = lean_ctor_get(v___x_7_, 0);
lean_inc(v_re_8_);
v_im_9_ = lean_ctor_get(v___x_7_, 1);
lean_inc(v_im_9_);
lean_dec_ref(v___x_7_);
v___x_10_ = lean_apply_1(v_00_u03c8_3_, v_t_4_);
v_re_11_ = lean_ctor_get(v___x_10_, 0);
v_im_12_ = lean_ctor_get(v___x_10_, 1);
v_isSharedCheck_23_ = !lean_is_exclusive(v___x_10_);
if (v_isSharedCheck_23_ == 0)
{
v___x_14_ = v___x_10_;
v_isShared_15_ = v_isSharedCheck_23_;
goto v_resetjp_13_;
}
else
{
lean_inc(v_im_12_);
lean_inc(v_re_11_);
lean_dec(v___x_10_);
v___x_14_ = lean_box(0);
v_isShared_15_ = v_isSharedCheck_23_;
goto v_resetjp_13_;
}
v_resetjp_13_:
{
lean_object* v___f_16_; lean_object* v___f_17_; lean_object* v___f_18_; lean_object* v___f_19_; lean_object* v___x_21_; 
v___f_16_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_16_, 0, v_re_11_);
v___f_17_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_17_, 0, v_re_8_);
lean_closure_set(v___f_17_, 1, v___f_16_);
v___f_18_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_18_, 0, v_im_12_);
v___f_19_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_19_, 0, v_im_9_);
lean_closure_set(v___f_19_, 1, v___f_18_);
if (v_isShared_15_ == 0)
{
lean_ctor_set(v___x_14_, 1, v___f_19_);
lean_ctor_set(v___x_14_, 0, v___f_17_);
v___x_21_ = v___x_14_;
goto v_reusejp_20_;
}
else
{
lean_object* v_reuseFailAlloc_22_; 
v_reuseFailAlloc_22_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_22_, 0, v___f_17_);
lean_ctor_set(v_reuseFailAlloc_22_, 1, v___f_19_);
v___x_21_ = v_reuseFailAlloc_22_;
goto v_reusejp_20_;
}
v_reusejp_20_:
{
return v___x_21_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Complex_mulAux___at___00LaplacianPrecession_delta2_spec__1(lean_object* v_re_24_, lean_object* v_im_25_, lean_object* v_z_26_){
_start:
{
lean_object* v_re_27_; lean_object* v_im_28_; lean_object* v___x_30_; uint8_t v_isShared_31_; uint8_t v_isSharedCheck_42_; 
v_re_27_ = lean_ctor_get(v_z_26_, 0);
v_im_28_ = lean_ctor_get(v_z_26_, 1);
v_isSharedCheck_42_ = !lean_is_exclusive(v_z_26_);
if (v_isSharedCheck_42_ == 0)
{
v___x_30_ = v_z_26_;
v_isShared_31_ = v_isSharedCheck_42_;
goto v_resetjp_29_;
}
else
{
lean_inc(v_im_28_);
lean_inc(v_re_27_);
lean_dec(v_z_26_);
v___x_30_ = lean_box(0);
v_isShared_31_ = v_isSharedCheck_42_;
goto v_resetjp_29_;
}
v_resetjp_29_:
{
lean_object* v___f_32_; lean_object* v___f_33_; lean_object* v___f_34_; lean_object* v___f_35_; lean_object* v___f_36_; lean_object* v___f_37_; lean_object* v___f_38_; lean_object* v___x_40_; 
lean_inc(v_re_27_);
lean_inc(v_re_24_);
v___f_32_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_32_, 0, v_re_24_);
lean_closure_set(v___f_32_, 1, v_re_27_);
lean_inc(v_im_28_);
lean_inc(v_im_25_);
v___f_33_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_33_, 0, v_im_25_);
lean_closure_set(v___f_33_, 1, v_im_28_);
v___f_34_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_34_, 0, v___f_33_);
v___f_35_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_35_, 0, v___f_32_);
lean_closure_set(v___f_35_, 1, v___f_34_);
v___f_36_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_36_, 0, v_re_24_);
lean_closure_set(v___f_36_, 1, v_im_28_);
v___f_37_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_37_, 0, v_im_25_);
lean_closure_set(v___f_37_, 1, v_re_27_);
v___f_38_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_38_, 0, v___f_36_);
lean_closure_set(v___f_38_, 1, v___f_37_);
if (v_isShared_31_ == 0)
{
lean_ctor_set(v___x_30_, 1, v___f_38_);
lean_ctor_set(v___x_30_, 0, v___f_35_);
v___x_40_ = v___x_30_;
goto v_reusejp_39_;
}
else
{
lean_object* v_reuseFailAlloc_41_; 
v_reuseFailAlloc_41_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_41_, 0, v___f_35_);
lean_ctor_set(v_reuseFailAlloc_41_, 1, v___f_38_);
v___x_40_ = v_reuseFailAlloc_41_;
goto v_reusejp_39_;
}
v_reusejp_39_:
{
return v___x_40_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3___lam__0(lean_object* v___x_43_, lean_object* v_x_44_){
_start:
{
lean_inc_ref(v___x_43_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3___lam__0___boxed(lean_object* v___x_45_, lean_object* v_x_46_){
_start:
{
lean_object* v_res_47_; 
v_res_47_ = lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3___lam__0(v___x_45_, v_x_46_);
lean_dec(v_x_46_);
lean_dec_ref(v___x_45_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3(lean_object* v_a_48_){
_start:
{
lean_object* v___x_49_; lean_object* v___f_50_; 
v___x_49_ = lp_mathlib_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00NNReal_instSemiring_spec__2_spec__3_spec__4_spec__5(v_a_48_);
v___f_50_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_50_, 0, v___x_49_);
return v___f_50_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2(lean_object* v_a_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3(v_a_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0(lean_object* v_a_53_){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3(v_a_53_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00LaplacianPrecession_delta2_spec__0(lean_object* v_a_55_){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_56_ = lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3(v_a_55_);
v___x_57_ = lp_mathlib_Complex_ofReal(v___x_56_);
return v___x_57_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession_delta2___closed__0(void){
_start:
{
lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_58_ = lean_unsigned_to_nat(2u);
v___x_59_ = lp_LaplacianPrecession_Nat_cast___at___00LaplacianPrecession_delta2_spec__0(v___x_58_);
return v___x_59_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_delta2(lean_object* v_00_u03c8_60_, lean_object* v_t_61_){
_start:
{
lean_object* v___x_62_; lean_object* v_re_63_; lean_object* v_im_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v_re_68_; lean_object* v_im_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v_re_72_; lean_object* v_im_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v_re_76_; lean_object* v_im_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_90_; 
v___x_62_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession_delta2___closed__0, &lp_LaplacianPrecession_LaplacianPrecession_delta2___closed__0_once, _init_lp_LaplacianPrecession_LaplacianPrecession_delta2___closed__0);
v_re_63_ = lean_ctor_get(v___x_62_, 0);
v_im_64_ = lean_ctor_get(v___x_62_, 1);
v___x_65_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession_delta___closed__0, &lp_LaplacianPrecession_LaplacianPrecession_delta___closed__0_once, _init_lp_LaplacianPrecession_LaplacianPrecession_delta___closed__0);
v___x_66_ = lean_int_add(v_t_61_, v___x_65_);
lean_inc_ref_n(v_00_u03c8_60_, 2);
v___x_67_ = lean_apply_1(v_00_u03c8_60_, v___x_66_);
v_re_68_ = lean_ctor_get(v___x_67_, 0);
lean_inc(v_re_68_);
v_im_69_ = lean_ctor_get(v___x_67_, 1);
lean_inc(v_im_69_);
lean_dec_ref(v___x_67_);
lean_inc(v_t_61_);
v___x_70_ = lean_apply_1(v_00_u03c8_60_, v_t_61_);
lean_inc(v_im_64_);
lean_inc(v_re_63_);
v___x_71_ = lp_LaplacianPrecession_Complex_mulAux___at___00LaplacianPrecession_delta2_spec__1(v_re_63_, v_im_64_, v___x_70_);
v_re_72_ = lean_ctor_get(v___x_71_, 0);
lean_inc(v_re_72_);
v_im_73_ = lean_ctor_get(v___x_71_, 1);
lean_inc(v_im_73_);
lean_dec_ref(v___x_71_);
v___x_74_ = lean_int_sub(v_t_61_, v___x_65_);
lean_dec(v_t_61_);
v___x_75_ = lean_apply_1(v_00_u03c8_60_, v___x_74_);
v_re_76_ = lean_ctor_get(v___x_75_, 0);
v_im_77_ = lean_ctor_get(v___x_75_, 1);
v_isSharedCheck_90_ = !lean_is_exclusive(v___x_75_);
if (v_isSharedCheck_90_ == 0)
{
v___x_79_ = v___x_75_;
v_isShared_80_ = v_isSharedCheck_90_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_im_77_);
lean_inc(v_re_76_);
lean_dec(v___x_75_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_90_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
lean_object* v___f_81_; lean_object* v___f_82_; lean_object* v___f_83_; lean_object* v___f_84_; lean_object* v___f_85_; lean_object* v___f_86_; lean_object* v___x_88_; 
v___f_81_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_81_, 0, v_re_72_);
v___f_82_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_82_, 0, v_re_68_);
lean_closure_set(v___f_82_, 1, v___f_81_);
v___f_83_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_83_, 0, v_im_73_);
v___f_84_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_84_, 0, v_im_69_);
lean_closure_set(v___f_84_, 1, v___f_83_);
v___f_85_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_85_, 0, v___f_82_);
lean_closure_set(v___f_85_, 1, v_re_76_);
v___f_86_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_86_, 0, v___f_84_);
lean_closure_set(v___f_86_, 1, v_im_77_);
if (v_isShared_80_ == 0)
{
lean_ctor_set(v___x_79_, 1, v___f_86_);
lean_ctor_set(v___x_79_, 0, v___f_85_);
v___x_88_ = v___x_79_;
goto v_reusejp_87_;
}
else
{
lean_object* v_reuseFailAlloc_89_; 
v_reuseFailAlloc_89_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_89_, 0, v___f_85_);
lean_ctor_set(v_reuseFailAlloc_89_, 1, v___f_86_);
v___x_88_ = v_reuseFailAlloc_89_;
goto v_reusejp_87_;
}
v_reusejp_87_:
{
return v___x_88_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3_spec__5___redArg___lam__0(lean_object* v_x_91_, lean_object* v_x_92_){
_start:
{
lean_inc_ref(v_x_91_);
return v_x_91_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3_spec__5___redArg___lam__0___boxed(lean_object* v_x_93_, lean_object* v_x_94_){
_start:
{
lean_object* v_res_95_; 
v_res_95_ = lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3_spec__5___redArg___lam__0(v_x_93_, v_x_94_);
lean_dec(v_x_94_);
lean_dec_ref(v_x_93_);
return v_res_95_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3_spec__5___redArg(lean_object* v_x_96_){
_start:
{
lean_object* v___f_97_; 
v___f_97_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3_spec__5___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_97_, 0, v_x_96_);
return v___f_97_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3_spec__5(lean_object* v_inst_98_, lean_object* v_inst_99_, lean_object* v_x_100_){
_start:
{
lean_object* v___f_101_; 
v___f_101_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_delta2_spec__0_spec__0_spec__2_spec__3_spec__5___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_101_, 0, v_x_100_);
return v___f_101_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Analysis_Complex_Trigonometric(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Analysis_SpecialFunctions_Trigonometric_Basic(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Algebra_Module_Pi(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Tactic(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LaplacianPrecession_LaplacianPrecession_Demodulation(uint8_t builtin) {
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
res = initialize_mathlib_Mathlib_Analysis_Complex_Trigonometric(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Analysis_SpecialFunctions_Trigonometric_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Algebra_Module_Pi(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

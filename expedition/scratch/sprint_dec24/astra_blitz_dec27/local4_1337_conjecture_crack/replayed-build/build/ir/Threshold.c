// Lean compiler output
// Module: Threshold
// Imports: public import Init public meta import Init public import Init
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
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_List_lengthTR___redArg(lean_object*);
static const lean_ctor_object lp_threshold_Threshold_seed___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_threshold_Threshold_seed___closed__0 = (const lean_object*)&lp_threshold_Threshold_seed___closed__0_value;
static const lean_ctor_object lp_threshold_Threshold_seed___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(2) << 1) | 1)),((lean_object*)&lp_threshold_Threshold_seed___closed__0_value)}};
static const lean_object* lp_threshold_Threshold_seed___closed__1 = (const lean_object*)&lp_threshold_Threshold_seed___closed__1_value;
static const lean_ctor_object lp_threshold_Threshold_seed___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1)),((lean_object*)&lp_threshold_Threshold_seed___closed__1_value)}};
static const lean_object* lp_threshold_Threshold_seed___closed__2 = (const lean_object*)&lp_threshold_Threshold_seed___closed__2_value;
static const lean_ctor_object lp_threshold_Threshold_seed___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&lp_threshold_Threshold_seed___closed__2_value)}};
static const lean_object* lp_threshold_Threshold_seed___closed__3 = (const lean_object*)&lp_threshold_Threshold_seed___closed__3_value;
static const lean_ctor_object lp_threshold_Threshold_seed___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1)),((lean_object*)&lp_threshold_Threshold_seed___closed__3_value)}};
static const lean_object* lp_threshold_Threshold_seed___closed__4 = (const lean_object*)&lp_threshold_Threshold_seed___closed__4_value;
static const lean_ctor_object lp_threshold_Threshold_seed___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(7) << 1) | 1)),((lean_object*)&lp_threshold_Threshold_seed___closed__4_value)}};
static const lean_object* lp_threshold_Threshold_seed___closed__5 = (const lean_object*)&lp_threshold_Threshold_seed___closed__5_value;
static const lean_ctor_object lp_threshold_Threshold_seed___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(14) << 1) | 1)),((lean_object*)&lp_threshold_Threshold_seed___closed__5_value)}};
static const lean_object* lp_threshold_Threshold_seed___closed__6 = (const lean_object*)&lp_threshold_Threshold_seed___closed__6_value;
static const lean_ctor_object lp_threshold_Threshold_seed___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(38) << 1) | 1)),((lean_object*)&lp_threshold_Threshold_seed___closed__6_value)}};
static const lean_object* lp_threshold_Threshold_seed___closed__7 = (const lean_object*)&lp_threshold_Threshold_seed___closed__7_value;
static const lean_ctor_object lp_threshold_Threshold_seed___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(46) << 1) | 1)),((lean_object*)&lp_threshold_Threshold_seed___closed__7_value)}};
static const lean_object* lp_threshold_Threshold_seed___closed__8 = (const lean_object*)&lp_threshold_Threshold_seed___closed__8_value;
LEAN_EXPORT const lean_object* lp_threshold_Threshold_seed = (const lean_object*)&lp_threshold_Threshold_seed___closed__8_value;
LEAN_EXPORT lean_object* lp_threshold___private_Threshold_0__Threshold_Complete_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold___private_Threshold_0__Threshold_Complete_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_digits(lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_digits___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_threshold___private_Threshold_0__Threshold_digits_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold___private_Threshold_0__Threshold_digits_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold___private_Threshold_0__Threshold_digits_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold___private_Threshold_0__Threshold_digits_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_tri(lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_tri___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_threshold_List_mapTR_loop___at___00Threshold_stretch_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold_List_mapTR_loop___at___00Threshold_stretch_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_stretch(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_stretch___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_start(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_start___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_width(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_width___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Threshold_scale_spec__0_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* lp_threshold___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Threshold_scale_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold_List_foldrTR___at___00List_sumTR___at___00Threshold_scale_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold_List_sumTR___at___00Threshold_scale_spec__0(lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_scale(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_scale___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_surplus(lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_surplus___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_threshold(lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_threshold___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_coins(lean_object*);
LEAN_EXPORT lean_object* lp_threshold_Threshold_coins___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_threshold___private_Threshold_0__Threshold_Complete_match__1_splitter___redArg(lean_object* v_x_29_, lean_object* v_h__1_30_, lean_object* v_h__2_31_){
_start:
{
if (lean_obj_tag(v_x_29_) == 0)
{
lean_object* v___x_32_; lean_object* v___x_33_; 
lean_dec(v_h__2_31_);
v___x_32_ = lean_box(0);
v___x_33_ = lean_apply_1(v_h__1_30_, v___x_32_);
return v___x_33_;
}
else
{
lean_object* v_head_34_; lean_object* v_tail_35_; lean_object* v___x_36_; 
lean_dec(v_h__1_30_);
v_head_34_ = lean_ctor_get(v_x_29_, 0);
lean_inc(v_head_34_);
v_tail_35_ = lean_ctor_get(v_x_29_, 1);
lean_inc(v_tail_35_);
lean_dec_ref_known(v_x_29_, 2);
v___x_36_ = lean_apply_2(v_h__2_31_, v_head_34_, v_tail_35_);
return v___x_36_;
}
}
}
LEAN_EXPORT lean_object* lp_threshold___private_Threshold_0__Threshold_Complete_match__1_splitter(lean_object* v_motive_37_, lean_object* v_x_38_, lean_object* v_h__1_39_, lean_object* v_h__2_40_){
_start:
{
if (lean_obj_tag(v_x_38_) == 0)
{
lean_object* v___x_41_; lean_object* v___x_42_; 
lean_dec(v_h__2_40_);
v___x_41_ = lean_box(0);
v___x_42_ = lean_apply_1(v_h__1_39_, v___x_41_);
return v___x_42_;
}
else
{
lean_object* v_head_43_; lean_object* v_tail_44_; lean_object* v___x_45_; 
lean_dec(v_h__1_39_);
v_head_43_ = lean_ctor_get(v_x_38_, 0);
lean_inc(v_head_43_);
v_tail_44_ = lean_ctor_get(v_x_38_, 1);
lean_inc(v_tail_44_);
lean_dec_ref_known(v_x_38_, 2);
v___x_45_ = lean_apply_2(v_h__2_40_, v_head_43_, v_tail_44_);
return v___x_45_;
}
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_digits(lean_object* v_x_46_){
_start:
{
lean_object* v_zero_47_; uint8_t v_isZero_48_; 
v_zero_47_ = lean_unsigned_to_nat(0u);
v_isZero_48_ = lean_nat_dec_eq(v_x_46_, v_zero_47_);
if (v_isZero_48_ == 1)
{
lean_object* v___x_49_; 
v___x_49_ = lean_box(0);
return v___x_49_;
}
else
{
lean_object* v_one_50_; lean_object* v_n_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; 
v_one_50_ = lean_unsigned_to_nat(1u);
v_n_51_ = lean_nat_sub(v_x_46_, v_one_50_);
v___x_52_ = lean_nat_add(v_n_51_, v_one_50_);
v___x_53_ = lp_threshold_Threshold_digits(v_n_51_);
lean_dec(v_n_51_);
v___x_54_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_54_, 0, v___x_52_);
lean_ctor_set(v___x_54_, 1, v___x_53_);
return v___x_54_;
}
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_digits___boxed(lean_object* v_x_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = lp_threshold_Threshold_digits(v_x_55_);
lean_dec(v_x_55_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* lp_threshold___private_Threshold_0__Threshold_digits_match__1_splitter___redArg(lean_object* v_x_57_, lean_object* v_h__1_58_, lean_object* v_h__2_59_){
_start:
{
lean_object* v_zero_60_; uint8_t v_isZero_61_; 
v_zero_60_ = lean_unsigned_to_nat(0u);
v_isZero_61_ = lean_nat_dec_eq(v_x_57_, v_zero_60_);
if (v_isZero_61_ == 1)
{
lean_object* v___x_62_; lean_object* v___x_63_; 
lean_dec(v_h__2_59_);
v___x_62_ = lean_box(0);
v___x_63_ = lean_apply_1(v_h__1_58_, v___x_62_);
return v___x_63_;
}
else
{
lean_object* v_one_64_; lean_object* v_n_65_; lean_object* v___x_66_; 
lean_dec(v_h__1_58_);
v_one_64_ = lean_unsigned_to_nat(1u);
v_n_65_ = lean_nat_sub(v_x_57_, v_one_64_);
v___x_66_ = lean_apply_1(v_h__2_59_, v_n_65_);
return v___x_66_;
}
}
}
LEAN_EXPORT lean_object* lp_threshold___private_Threshold_0__Threshold_digits_match__1_splitter___redArg___boxed(lean_object* v_x_67_, lean_object* v_h__1_68_, lean_object* v_h__2_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = lp_threshold___private_Threshold_0__Threshold_digits_match__1_splitter___redArg(v_x_67_, v_h__1_68_, v_h__2_69_);
lean_dec(v_x_67_);
return v_res_70_;
}
}
LEAN_EXPORT lean_object* lp_threshold___private_Threshold_0__Threshold_digits_match__1_splitter(lean_object* v_motive_71_, lean_object* v_x_72_, lean_object* v_h__1_73_, lean_object* v_h__2_74_){
_start:
{
lean_object* v_zero_75_; uint8_t v_isZero_76_; 
v_zero_75_ = lean_unsigned_to_nat(0u);
v_isZero_76_ = lean_nat_dec_eq(v_x_72_, v_zero_75_);
if (v_isZero_76_ == 1)
{
lean_object* v___x_77_; lean_object* v___x_78_; 
lean_dec(v_h__2_74_);
v___x_77_ = lean_box(0);
v___x_78_ = lean_apply_1(v_h__1_73_, v___x_77_);
return v___x_78_;
}
else
{
lean_object* v_one_79_; lean_object* v_n_80_; lean_object* v___x_81_; 
lean_dec(v_h__1_73_);
v_one_79_ = lean_unsigned_to_nat(1u);
v_n_80_ = lean_nat_sub(v_x_72_, v_one_79_);
v___x_81_ = lean_apply_1(v_h__2_74_, v_n_80_);
return v___x_81_;
}
}
}
LEAN_EXPORT lean_object* lp_threshold___private_Threshold_0__Threshold_digits_match__1_splitter___boxed(lean_object* v_motive_82_, lean_object* v_x_83_, lean_object* v_h__1_84_, lean_object* v_h__2_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = lp_threshold___private_Threshold_0__Threshold_digits_match__1_splitter(v_motive_82_, v_x_83_, v_h__1_84_, v_h__2_85_);
lean_dec(v_x_83_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_tri(lean_object* v_n_87_){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_88_ = lean_unsigned_to_nat(1u);
v___x_89_ = lean_nat_add(v_n_87_, v___x_88_);
v___x_90_ = lean_nat_mul(v_n_87_, v___x_89_);
lean_dec(v___x_89_);
v___x_91_ = lean_nat_shiftr(v___x_90_, v___x_88_);
lean_dec(v___x_90_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_tri___boxed(lean_object* v_n_92_){
_start:
{
lean_object* v_res_93_; 
v_res_93_ = lp_threshold_Threshold_tri(v_n_92_);
lean_dec(v_n_92_);
return v_res_93_;
}
}
LEAN_EXPORT lean_object* lp_threshold_List_mapTR_loop___at___00Threshold_stretch_spec__0(lean_object* v_r_94_, lean_object* v_a_95_, lean_object* v_a_96_){
_start:
{
if (lean_obj_tag(v_a_95_) == 0)
{
lean_object* v___x_97_; 
v___x_97_ = l_List_reverse___redArg(v_a_96_);
return v___x_97_;
}
else
{
lean_object* v_head_98_; lean_object* v_tail_99_; lean_object* v___x_101_; uint8_t v_isShared_102_; uint8_t v_isSharedCheck_108_; 
v_head_98_ = lean_ctor_get(v_a_95_, 0);
v_tail_99_ = lean_ctor_get(v_a_95_, 1);
v_isSharedCheck_108_ = !lean_is_exclusive(v_a_95_);
if (v_isSharedCheck_108_ == 0)
{
v___x_101_ = v_a_95_;
v_isShared_102_ = v_isSharedCheck_108_;
goto v_resetjp_100_;
}
else
{
lean_inc(v_tail_99_);
lean_inc(v_head_98_);
lean_dec(v_a_95_);
v___x_101_ = lean_box(0);
v_isShared_102_ = v_isSharedCheck_108_;
goto v_resetjp_100_;
}
v_resetjp_100_:
{
lean_object* v___x_103_; lean_object* v___x_105_; 
v___x_103_ = lean_nat_mul(v_head_98_, v_r_94_);
lean_dec(v_head_98_);
if (v_isShared_102_ == 0)
{
lean_ctor_set(v___x_101_, 1, v_a_96_);
lean_ctor_set(v___x_101_, 0, v___x_103_);
v___x_105_ = v___x_101_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_107_; 
v_reuseFailAlloc_107_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_107_, 0, v___x_103_);
lean_ctor_set(v_reuseFailAlloc_107_, 1, v_a_96_);
v___x_105_ = v_reuseFailAlloc_107_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
v_a_95_ = v_tail_99_;
v_a_96_ = v___x_105_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_threshold_List_mapTR_loop___at___00Threshold_stretch_spec__0___boxed(lean_object* v_r_109_, lean_object* v_a_110_, lean_object* v_a_111_){
_start:
{
lean_object* v_res_112_; 
v_res_112_ = lp_threshold_List_mapTR_loop___at___00Threshold_stretch_spec__0(v_r_109_, v_a_110_, v_a_111_);
lean_dec(v_r_109_);
return v_res_112_;
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_stretch(lean_object* v_r_113_, lean_object* v_D_114_){
_start:
{
lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; 
v___x_115_ = lean_box(0);
v___x_116_ = lp_threshold_List_mapTR_loop___at___00Threshold_stretch_spec__0(v_r_113_, v_D_114_, v___x_115_);
v___x_117_ = lean_unsigned_to_nat(1u);
v___x_118_ = lean_nat_sub(v_r_113_, v___x_117_);
v___x_119_ = lp_threshold_Threshold_digits(v___x_118_);
lean_dec(v___x_118_);
v___x_120_ = l_List_appendTR___redArg(v___x_116_, v___x_119_);
return v___x_120_;
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_stretch___boxed(lean_object* v_r_121_, lean_object* v_D_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = lp_threshold_Threshold_stretch(v_r_121_, v_D_122_);
lean_dec(v_r_121_);
return v_res_123_;
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_start(lean_object* v_b_124_, lean_object* v_n_125_, lean_object* v_t_126_){
_start:
{
lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; 
v___x_127_ = lean_unsigned_to_nat(2u);
v___x_128_ = lean_nat_add(v___x_127_, v_b_124_);
v___x_129_ = lean_nat_add(v___x_128_, v_n_125_);
lean_dec(v___x_128_);
v___x_130_ = lean_nat_add(v___x_129_, v_t_126_);
lean_dec(v___x_129_);
v___x_131_ = lean_nat_mul(v_b_124_, v_n_125_);
v___x_132_ = lean_nat_add(v___x_130_, v___x_131_);
lean_dec(v___x_131_);
lean_dec(v___x_130_);
v___x_133_ = lean_nat_mul(v_b_124_, v_b_124_);
v___x_134_ = lean_nat_add(v___x_132_, v___x_133_);
lean_dec(v___x_132_);
v___x_135_ = lean_nat_mul(v_n_125_, v_n_125_);
v___x_136_ = lean_nat_add(v___x_134_, v___x_135_);
lean_dec(v___x_135_);
lean_dec(v___x_134_);
v___x_137_ = lean_nat_add(v___x_136_, v___x_133_);
lean_dec(v___x_133_);
lean_dec(v___x_136_);
v___x_138_ = lean_nat_add(v_b_124_, v_n_125_);
v___x_139_ = lean_unsigned_to_nat(1u);
v___x_140_ = lean_nat_sub(v___x_138_, v___x_139_);
lean_dec(v___x_138_);
v___x_141_ = lp_threshold_Threshold_tri(v___x_140_);
lean_dec(v___x_140_);
v___x_142_ = lean_nat_add(v___x_137_, v___x_141_);
lean_dec(v___x_141_);
lean_dec(v___x_137_);
return v___x_142_;
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_start___boxed(lean_object* v_b_143_, lean_object* v_n_144_, lean_object* v_t_145_){
_start:
{
lean_object* v_res_146_; 
v_res_146_ = lp_threshold_Threshold_start(v_b_143_, v_n_144_, v_t_145_);
lean_dec(v_t_145_);
lean_dec(v_n_144_);
lean_dec(v_b_143_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_width(lean_object* v_b_147_, lean_object* v_n_148_, lean_object* v_t_149_, lean_object* v_x_150_){
_start:
{
lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_151_ = lean_nat_add(v_b_147_, v_n_148_);
v___x_152_ = lean_nat_add(v___x_151_, v_t_149_);
lean_dec(v___x_151_);
v___x_153_ = lean_unsigned_to_nat(2u);
v___x_154_ = lean_nat_add(v___x_152_, v___x_153_);
lean_dec(v___x_152_);
v___x_155_ = lean_nat_mul(v___x_154_, v_x_150_);
lean_dec(v___x_154_);
return v___x_155_;
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_width___boxed(lean_object* v_b_156_, lean_object* v_n_157_, lean_object* v_t_158_, lean_object* v_x_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = lp_threshold_Threshold_width(v_b_156_, v_n_157_, v_t_158_, v_x_159_);
lean_dec(v_x_159_);
lean_dec(v_t_158_);
lean_dec(v_n_157_);
lean_dec(v_b_156_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* lp_threshold___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Threshold_scale_spec__0_spec__0_spec__1(lean_object* v_as_161_, size_t v_i_162_, size_t v_stop_163_, lean_object* v_b_164_){
_start:
{
uint8_t v___x_165_; 
v___x_165_ = lean_usize_dec_eq(v_i_162_, v_stop_163_);
if (v___x_165_ == 0)
{
size_t v___x_166_; size_t v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; 
v___x_166_ = ((size_t)1ULL);
v___x_167_ = lean_usize_sub(v_i_162_, v___x_166_);
v___x_168_ = lean_array_uget_borrowed(v_as_161_, v___x_167_);
v___x_169_ = lean_nat_add(v___x_168_, v_b_164_);
lean_dec(v_b_164_);
v_i_162_ = v___x_167_;
v_b_164_ = v___x_169_;
goto _start;
}
else
{
return v_b_164_;
}
}
}
LEAN_EXPORT lean_object* lp_threshold___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Threshold_scale_spec__0_spec__0_spec__1___boxed(lean_object* v_as_171_, lean_object* v_i_172_, lean_object* v_stop_173_, lean_object* v_b_174_){
_start:
{
size_t v_i_boxed_175_; size_t v_stop_boxed_176_; lean_object* v_res_177_; 
v_i_boxed_175_ = lean_unbox_usize(v_i_172_);
lean_dec(v_i_172_);
v_stop_boxed_176_ = lean_unbox_usize(v_stop_173_);
lean_dec(v_stop_173_);
v_res_177_ = lp_threshold___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Threshold_scale_spec__0_spec__0_spec__1(v_as_171_, v_i_boxed_175_, v_stop_boxed_176_, v_b_174_);
lean_dec_ref(v_as_171_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* lp_threshold_List_foldrTR___at___00List_sumTR___at___00Threshold_scale_spec__0_spec__0(lean_object* v_init_178_, lean_object* v_l_179_){
_start:
{
lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; uint8_t v___x_183_; 
v___x_180_ = lean_array_mk(v_l_179_);
v___x_181_ = lean_array_get_size(v___x_180_);
v___x_182_ = lean_unsigned_to_nat(0u);
v___x_183_ = lean_nat_dec_lt(v___x_182_, v___x_181_);
if (v___x_183_ == 0)
{
lean_dec_ref(v___x_180_);
return v_init_178_;
}
else
{
size_t v___x_184_; size_t v___x_185_; lean_object* v___x_186_; 
v___x_184_ = lean_usize_of_nat(v___x_181_);
v___x_185_ = ((size_t)0ULL);
v___x_186_ = lp_threshold___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Threshold_scale_spec__0_spec__0_spec__1(v___x_180_, v___x_184_, v___x_185_, v_init_178_);
lean_dec_ref(v___x_180_);
return v___x_186_;
}
}
}
LEAN_EXPORT lean_object* lp_threshold_List_sumTR___at___00Threshold_scale_spec__0(lean_object* v_l_187_){
_start:
{
lean_object* v___x_188_; lean_object* v___x_189_; 
v___x_188_ = lean_unsigned_to_nat(0u);
v___x_189_ = lp_threshold_List_foldrTR___at___00List_sumTR___at___00Threshold_scale_spec__0_spec__0(v___x_188_, v_l_187_);
return v___x_189_;
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_scale(lean_object* v_D_190_, lean_object* v_t_191_, lean_object* v_b_192_, lean_object* v_x_193_){
_start:
{
lean_object* v_zero_194_; uint8_t v_isZero_195_; 
v_zero_194_ = lean_unsigned_to_nat(0u);
v_isZero_195_ = lean_nat_dec_eq(v_x_193_, v_zero_194_);
if (v_isZero_195_ == 1)
{
lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_196_ = l_List_lengthTR___redArg(v_D_190_);
lean_dec(v_D_190_);
v___x_197_ = lp_threshold_Threshold_start(v_b_192_, v___x_196_, v_t_191_);
lean_dec(v___x_196_);
return v___x_197_;
}
else
{
lean_object* v_one_198_; lean_object* v_n_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; 
v_one_198_ = lean_unsigned_to_nat(1u);
v_n_199_ = lean_nat_sub(v_x_193_, v_one_198_);
lean_inc(v_D_190_);
v___x_200_ = lp_threshold_List_sumTR___at___00Threshold_scale_spec__0(v_D_190_);
v___x_201_ = lean_nat_add(v_b_192_, v___x_200_);
lean_dec(v___x_200_);
v___x_202_ = l_List_lengthTR___redArg(v_D_190_);
v___x_203_ = lp_threshold_Threshold_scale(v_D_190_, v_t_191_, v_b_192_, v_n_199_);
lean_dec(v_n_199_);
v___x_204_ = lp_threshold_Threshold_width(v_b_192_, v___x_202_, v_t_191_, v___x_203_);
lean_dec(v___x_203_);
lean_dec(v___x_202_);
v___x_205_ = lean_nat_mul(v___x_201_, v___x_204_);
lean_dec(v___x_204_);
lean_dec(v___x_201_);
return v___x_205_;
}
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_scale___boxed(lean_object* v_D_206_, lean_object* v_t_207_, lean_object* v_b_208_, lean_object* v_x_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = lp_threshold_Threshold_scale(v_D_206_, v_t_207_, v_b_208_, v_x_209_);
lean_dec(v_x_209_);
lean_dec(v_b_208_);
lean_dec(v_t_207_);
return v_res_210_;
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_surplus(lean_object* v_x_211_){
_start:
{
lean_object* v_zero_212_; uint8_t v_isZero_213_; 
v_zero_212_ = lean_unsigned_to_nat(0u);
v_isZero_213_ = lean_nat_dec_eq(v_x_211_, v_zero_212_);
if (v_isZero_213_ == 1)
{
lean_object* v___x_214_; 
v___x_214_ = lean_unsigned_to_nat(26u);
return v___x_214_;
}
else
{
lean_object* v_one_215_; lean_object* v_n_216_; lean_object* v___x_217_; lean_object* v___x_218_; 
v_one_215_ = lean_unsigned_to_nat(1u);
v_n_216_ = lean_nat_sub(v_x_211_, v_one_215_);
v___x_217_ = lp_threshold_Threshold_surplus(v_n_216_);
lean_dec(v_n_216_);
v___x_218_ = lp_threshold_Threshold_tri(v___x_217_);
lean_dec(v___x_217_);
return v___x_218_;
}
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_surplus___boxed(lean_object* v_x_219_){
_start:
{
lean_object* v_res_220_; 
v_res_220_ = lp_threshold_Threshold_surplus(v_x_219_);
lean_dec(v_x_219_);
return v_res_220_;
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_threshold(lean_object* v_x_221_){
_start:
{
lean_object* v_zero_222_; uint8_t v_isZero_223_; 
v_zero_222_ = lean_unsigned_to_nat(0u);
v_isZero_223_ = lean_nat_dec_eq(v_x_221_, v_zero_222_);
if (v_isZero_223_ == 1)
{
lean_object* v___x_224_; 
v___x_224_ = lean_unsigned_to_nat(35u);
return v___x_224_;
}
else
{
lean_object* v_one_225_; lean_object* v_n_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; 
v_one_225_ = lean_unsigned_to_nat(1u);
v_n_226_ = lean_nat_sub(v_x_221_, v_one_225_);
v___x_227_ = lp_threshold_Threshold_threshold(v_n_226_);
v___x_228_ = lean_nat_add(v_n_226_, v_one_225_);
lean_dec(v_n_226_);
v___x_229_ = lp_threshold_Threshold_surplus(v___x_228_);
lean_dec(v___x_228_);
v___x_230_ = lean_nat_add(v___x_227_, v___x_229_);
lean_dec(v___x_229_);
lean_dec(v___x_227_);
return v___x_230_;
}
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_threshold___boxed(lean_object* v_x_231_){
_start:
{
lean_object* v_res_232_; 
v_res_232_ = lp_threshold_Threshold_threshold(v_x_231_);
lean_dec(v_x_231_);
return v_res_232_;
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_coins(lean_object* v_x_233_){
_start:
{
lean_object* v_zero_234_; uint8_t v_isZero_235_; 
v_zero_234_ = lean_unsigned_to_nat(0u);
v_isZero_235_ = lean_nat_dec_eq(v_x_233_, v_zero_234_);
if (v_isZero_235_ == 1)
{
lean_object* v___x_236_; 
v___x_236_ = ((lean_object*)(lp_threshold_Threshold_seed));
return v___x_236_;
}
else
{
lean_object* v_one_237_; lean_object* v_n_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; 
v_one_237_ = lean_unsigned_to_nat(1u);
v_n_238_ = lean_nat_sub(v_x_233_, v_one_237_);
v___x_239_ = lp_threshold_Threshold_surplus(v_n_238_);
v___x_240_ = lean_nat_add(v___x_239_, v_one_237_);
lean_dec(v___x_239_);
v___x_241_ = lp_threshold_Threshold_coins(v_n_238_);
lean_dec(v_n_238_);
v___x_242_ = lp_threshold_Threshold_stretch(v___x_240_, v___x_241_);
lean_dec(v___x_240_);
return v___x_242_;
}
}
}
LEAN_EXPORT lean_object* lp_threshold_Threshold_coins___boxed(lean_object* v_x_243_){
_start:
{
lean_object* v_res_244_; 
v_res_244_ = lp_threshold_Threshold_coins(v_x_243_);
lean_dec(v_x_243_);
return v_res_244_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_threshold_Threshold(uint8_t builtin) {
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
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

// Lean compiler output
// Module: Records.Hamming
// Imports: public import Init public meta import Init public import Records.Base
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
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lp_IntegerBounds_Bounds_agree(lean_object*, lean_object*, lean_object*);
lean_object* lp_IntegerBounds_Bounds_dist(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lp_IntegerBounds_Bounds_ind(uint8_t);
lean_object* lp_IntegerBounds_Bounds_fall(lean_object*, lean_object*);
static lean_once_cell_t lp_IntegerBounds_Bounds_K___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_IntegerBounds_Bounds_K___closed__0;
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_K(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_K___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_H(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_H___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_hit(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_hit___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_contrast(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_feature(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_feature___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_K_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_K_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_K_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_K_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_fall_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_fall_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_fall_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_fall_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_proj(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_proj___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_lp_IntegerBounds_Bounds_K___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lean_unsigned_to_nat(1u);
v___x_2_ = lean_nat_to_int(v___x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_K(lean_object* v_q_3_, lean_object* v_x_4_, lean_object* v_x_5_, lean_object* v_x_6_){
_start:
{
lean_object* v_zero_7_; uint8_t v_isZero_8_; 
v_zero_7_ = lean_unsigned_to_nat(0u);
v_isZero_8_ = lean_nat_dec_eq(v_x_4_, v_zero_7_);
if (v_isZero_8_ == 1)
{
lean_object* v___x_9_; 
lean_dec(v_x_6_);
lean_dec(v_x_5_);
lean_dec(v_q_3_);
v___x_9_ = lean_obj_once(&lp_IntegerBounds_Bounds_K___closed__0, &lp_IntegerBounds_Bounds_K___closed__0_once, _init_lp_IntegerBounds_Bounds_K___closed__0);
return v___x_9_;
}
else
{
lean_object* v_one_10_; lean_object* v_n_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; 
v_one_10_ = lean_unsigned_to_nat(1u);
v_n_11_ = lean_nat_sub(v_x_4_, v_one_10_);
lean_inc(v_x_5_);
v___x_12_ = lean_nat_to_int(v_x_5_);
lean_inc_n(v_q_3_, 2);
v___x_13_ = lean_nat_to_int(v_q_3_);
v___x_14_ = lean_obj_once(&lp_IntegerBounds_Bounds_K___closed__0, &lp_IntegerBounds_Bounds_K___closed__0_once, _init_lp_IntegerBounds_Bounds_K___closed__0);
v___x_15_ = lean_int_sub(v___x_13_, v___x_14_);
lean_dec(v___x_13_);
v___x_16_ = lean_int_mul(v___x_12_, v___x_15_);
lean_dec(v___x_15_);
lean_dec(v___x_12_);
v___x_17_ = lean_nat_sub(v_x_5_, v_one_10_);
lean_inc_n(v_x_6_, 2);
v___x_18_ = lp_IntegerBounds_Bounds_K(v_q_3_, v_n_11_, v___x_17_, v_x_6_);
v___x_19_ = lean_int_mul(v___x_16_, v___x_18_);
lean_dec(v___x_18_);
lean_dec(v___x_16_);
v___x_20_ = lean_nat_to_int(v_x_6_);
v___x_21_ = lean_nat_sub(v_x_6_, v_one_10_);
lean_dec(v_x_6_);
v___x_22_ = lp_IntegerBounds_Bounds_K(v_q_3_, v_n_11_, v_x_5_, v___x_21_);
lean_dec(v_n_11_);
v___x_23_ = lean_int_mul(v___x_20_, v___x_22_);
lean_dec(v___x_22_);
lean_dec(v___x_20_);
v___x_24_ = lean_int_sub(v___x_19_, v___x_23_);
lean_dec(v___x_23_);
lean_dec(v___x_19_);
return v___x_24_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_K___boxed(lean_object* v_q_25_, lean_object* v_x_26_, lean_object* v_x_27_, lean_object* v_x_28_){
_start:
{
lean_object* v_res_29_; 
v_res_29_ = lp_IntegerBounds_Bounds_K(v_q_25_, v_x_26_, v_x_27_, v_x_28_);
lean_dec(v_x_26_);
return v_res_29_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_H(lean_object* v_q_30_, lean_object* v_k_31_, lean_object* v_cs_32_, lean_object* v_i_33_, lean_object* v_j_34_){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; 
lean_inc(v_j_34_);
lean_inc(v_i_33_);
lean_inc(v_cs_32_);
v___x_35_ = lp_IntegerBounds_Bounds_agree(v_cs_32_, v_i_33_, v_j_34_);
v___x_36_ = lp_IntegerBounds_Bounds_dist(v_cs_32_, v_i_33_, v_j_34_);
v___x_37_ = lp_IntegerBounds_Bounds_K(v_q_30_, v_k_31_, v___x_35_, v___x_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_H___boxed(lean_object* v_q_38_, lean_object* v_k_39_, lean_object* v_cs_40_, lean_object* v_i_41_, lean_object* v_j_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = lp_IntegerBounds_Bounds_H(v_q_38_, v_k_39_, v_cs_40_, v_i_41_, v_j_42_);
lean_dec(v_k_39_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_hit(lean_object* v_c_44_, lean_object* v_s_45_, lean_object* v_i_46_){
_start:
{
lean_object* v___x_47_; uint8_t v___x_48_; lean_object* v___x_49_; 
v___x_47_ = lean_apply_1(v_c_44_, v_i_46_);
v___x_48_ = lean_nat_dec_eq(v___x_47_, v_s_45_);
lean_dec(v___x_47_);
v___x_49_ = lp_IntegerBounds_Bounds_ind(v___x_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_hit___boxed(lean_object* v_c_50_, lean_object* v_s_51_, lean_object* v_i_52_){
_start:
{
lean_object* v_res_53_; 
v_res_53_ = lp_IntegerBounds_Bounds_hit(v_c_50_, v_s_51_, v_i_52_);
lean_dec(v_s_51_);
return v_res_53_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_contrast(lean_object* v_q_54_, lean_object* v_c_55_, lean_object* v_i_56_, lean_object* v_j_57_){
_start:
{
lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; uint8_t v___x_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_58_ = lean_nat_to_int(v_q_54_);
lean_inc_ref(v_c_55_);
v___x_59_ = lean_apply_1(v_c_55_, v_i_56_);
v___x_60_ = lean_apply_1(v_c_55_, v_j_57_);
v___x_61_ = lean_nat_dec_eq(v___x_59_, v___x_60_);
lean_dec(v___x_60_);
lean_dec(v___x_59_);
v___x_62_ = lp_IntegerBounds_Bounds_ind(v___x_61_);
v___x_63_ = lean_int_mul(v___x_58_, v___x_62_);
lean_dec(v___x_62_);
lean_dec(v___x_58_);
v___x_64_ = lean_obj_once(&lp_IntegerBounds_Bounds_K___closed__0, &lp_IntegerBounds_Bounds_K___closed__0_once, _init_lp_IntegerBounds_Bounds_K___closed__0);
v___x_65_ = lean_int_sub(v___x_63_, v___x_64_);
lean_dec(v___x_63_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_feature(lean_object* v_q_66_, lean_object* v_c_67_, lean_object* v_s_68_, lean_object* v_i_69_){
_start:
{
lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; 
v___x_70_ = lean_nat_to_int(v_q_66_);
v___x_71_ = lp_IntegerBounds_Bounds_hit(v_c_67_, v_s_68_, v_i_69_);
v___x_72_ = lean_int_mul(v___x_70_, v___x_71_);
lean_dec(v___x_71_);
lean_dec(v___x_70_);
v___x_73_ = lean_obj_once(&lp_IntegerBounds_Bounds_K___closed__0, &lp_IntegerBounds_Bounds_K___closed__0_once, _init_lp_IntegerBounds_Bounds_K___closed__0);
v___x_74_ = lean_int_sub(v___x_72_, v___x_73_);
lean_dec(v___x_72_);
return v___x_74_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_feature___boxed(lean_object* v_q_75_, lean_object* v_c_76_, lean_object* v_s_77_, lean_object* v_i_78_){
_start:
{
lean_object* v_res_79_; 
v_res_79_ = lp_IntegerBounds_Bounds_feature(v_q_75_, v_c_76_, v_s_77_, v_i_78_);
lean_dec(v_s_77_);
return v_res_79_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_K_match__1_splitter___redArg(lean_object* v_x_80_, lean_object* v_x_81_, lean_object* v_x_82_, lean_object* v_h__1_83_, lean_object* v_h__2_84_){
_start:
{
lean_object* v_zero_85_; uint8_t v_isZero_86_; 
v_zero_85_ = lean_unsigned_to_nat(0u);
v_isZero_86_ = lean_nat_dec_eq(v_x_80_, v_zero_85_);
if (v_isZero_86_ == 1)
{
lean_object* v___x_87_; 
lean_dec(v_h__2_84_);
v___x_87_ = lean_apply_2(v_h__1_83_, v_x_81_, v_x_82_);
return v___x_87_;
}
else
{
lean_object* v_one_88_; lean_object* v_n_89_; lean_object* v___x_90_; 
lean_dec(v_h__1_83_);
v_one_88_ = lean_unsigned_to_nat(1u);
v_n_89_ = lean_nat_sub(v_x_80_, v_one_88_);
v___x_90_ = lean_apply_3(v_h__2_84_, v_n_89_, v_x_81_, v_x_82_);
return v___x_90_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_K_match__1_splitter___redArg___boxed(lean_object* v_x_91_, lean_object* v_x_92_, lean_object* v_x_93_, lean_object* v_h__1_94_, lean_object* v_h__2_95_){
_start:
{
lean_object* v_res_96_; 
v_res_96_ = lp_IntegerBounds___private_Records_Hamming_0__Bounds_K_match__1_splitter___redArg(v_x_91_, v_x_92_, v_x_93_, v_h__1_94_, v_h__2_95_);
lean_dec(v_x_91_);
return v_res_96_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_K_match__1_splitter(lean_object* v_motive_97_, lean_object* v_x_98_, lean_object* v_x_99_, lean_object* v_x_100_, lean_object* v_h__1_101_, lean_object* v_h__2_102_){
_start:
{
lean_object* v_zero_103_; uint8_t v_isZero_104_; 
v_zero_103_ = lean_unsigned_to_nat(0u);
v_isZero_104_ = lean_nat_dec_eq(v_x_98_, v_zero_103_);
if (v_isZero_104_ == 1)
{
lean_object* v___x_105_; 
lean_dec(v_h__2_102_);
v___x_105_ = lean_apply_2(v_h__1_101_, v_x_99_, v_x_100_);
return v___x_105_;
}
else
{
lean_object* v_one_106_; lean_object* v_n_107_; lean_object* v___x_108_; 
lean_dec(v_h__1_101_);
v_one_106_ = lean_unsigned_to_nat(1u);
v_n_107_ = lean_nat_sub(v_x_98_, v_one_106_);
v___x_108_ = lean_apply_3(v_h__2_102_, v_n_107_, v_x_99_, v_x_100_);
return v___x_108_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_K_match__1_splitter___boxed(lean_object* v_motive_109_, lean_object* v_x_110_, lean_object* v_x_111_, lean_object* v_x_112_, lean_object* v_h__1_113_, lean_object* v_h__2_114_){
_start:
{
lean_object* v_res_115_; 
v_res_115_ = lp_IntegerBounds___private_Records_Hamming_0__Bounds_K_match__1_splitter(v_motive_109_, v_x_110_, v_x_111_, v_x_112_, v_h__1_113_, v_h__2_114_);
lean_dec(v_x_110_);
return v_res_115_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_fall_match__1_splitter___redArg(lean_object* v_x_116_, lean_object* v_h__1_117_, lean_object* v_h__2_118_){
_start:
{
lean_object* v_zero_119_; uint8_t v_isZero_120_; 
v_zero_119_ = lean_unsigned_to_nat(0u);
v_isZero_120_ = lean_nat_dec_eq(v_x_116_, v_zero_119_);
if (v_isZero_120_ == 1)
{
lean_object* v___x_121_; lean_object* v___x_122_; 
lean_dec(v_h__2_118_);
v___x_121_ = lean_box(0);
v___x_122_ = lean_apply_1(v_h__1_117_, v___x_121_);
return v___x_122_;
}
else
{
lean_object* v_one_123_; lean_object* v_n_124_; lean_object* v___x_125_; 
lean_dec(v_h__1_117_);
v_one_123_ = lean_unsigned_to_nat(1u);
v_n_124_ = lean_nat_sub(v_x_116_, v_one_123_);
v___x_125_ = lean_apply_1(v_h__2_118_, v_n_124_);
return v___x_125_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_fall_match__1_splitter___redArg___boxed(lean_object* v_x_126_, lean_object* v_h__1_127_, lean_object* v_h__2_128_){
_start:
{
lean_object* v_res_129_; 
v_res_129_ = lp_IntegerBounds___private_Records_Hamming_0__Bounds_fall_match__1_splitter___redArg(v_x_126_, v_h__1_127_, v_h__2_128_);
lean_dec(v_x_126_);
return v_res_129_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_fall_match__1_splitter(lean_object* v_motive_130_, lean_object* v_x_131_, lean_object* v_h__1_132_, lean_object* v_h__2_133_){
_start:
{
lean_object* v_zero_134_; uint8_t v_isZero_135_; 
v_zero_134_ = lean_unsigned_to_nat(0u);
v_isZero_135_ = lean_nat_dec_eq(v_x_131_, v_zero_134_);
if (v_isZero_135_ == 1)
{
lean_object* v___x_136_; lean_object* v___x_137_; 
lean_dec(v_h__2_133_);
v___x_136_ = lean_box(0);
v___x_137_ = lean_apply_1(v_h__1_132_, v___x_136_);
return v___x_137_;
}
else
{
lean_object* v_one_138_; lean_object* v_n_139_; lean_object* v___x_140_; 
lean_dec(v_h__1_132_);
v_one_138_ = lean_unsigned_to_nat(1u);
v_n_139_ = lean_nat_sub(v_x_131_, v_one_138_);
v___x_140_ = lean_apply_1(v_h__2_133_, v_n_139_);
return v___x_140_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Hamming_0__Bounds_fall_match__1_splitter___boxed(lean_object* v_motive_141_, lean_object* v_x_142_, lean_object* v_h__1_143_, lean_object* v_h__2_144_){
_start:
{
lean_object* v_res_145_; 
v_res_145_ = lp_IntegerBounds___private_Records_Hamming_0__Bounds_fall_match__1_splitter(v_motive_141_, v_x_142_, v_h__1_143_, v_h__2_144_);
lean_dec(v_x_142_);
return v_res_145_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_proj(lean_object* v_k_146_, lean_object* v_cs_147_, lean_object* v_i_148_, lean_object* v_j_149_){
_start:
{
lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_150_ = lp_IntegerBounds_Bounds_agree(v_cs_147_, v_i_148_, v_j_149_);
v___x_151_ = lp_IntegerBounds_Bounds_fall(v___x_150_, v_k_146_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_proj___boxed(lean_object* v_k_152_, lean_object* v_cs_153_, lean_object* v_i_154_, lean_object* v_j_155_){
_start:
{
lean_object* v_res_156_; 
v_res_156_ = lp_IntegerBounds_Bounds_proj(v_k_152_, v_cs_153_, v_i_154_, v_j_155_);
lean_dec(v_k_152_);
return v_res_156_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_IntegerBounds_Records_Base(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_IntegerBounds_Records_Hamming(uint8_t builtin) {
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
res = initialize_IntegerBounds_Records_Base(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

// Lean compiler output
// Module: VergeCore.Lakatos
// Imports: public import Init public meta import Init public import VergeCore.SignedArith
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
lean_object* lp_VergeCore_VergeCore_Z_ofNat(lean_object*);
lean_object* lp_VergeCore_VergeCore_Z_negOfNat(lean_object*);
lean_object* lp_VergeCore_VergeCore_Z_mul(lean_object*, lean_object*);
lean_object* lp_VergeCore_VergeCore_Z_sub(lean_object*, lean_object*);
lean_object* lp_VergeCore_VergeCore_Z_add(lean_object*, lean_object*);
extern lean_object* lp_VergeCore_VergeCore_Z_zero;
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_qForm3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_qForm3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_VergeCore_VergeCore_qSchurScaled___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_qSchurScaled___closed__0;
static lean_once_cell_t lp_VergeCore_VergeCore_qSchurScaled___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_qSchurScaled___closed__1;
static lean_once_cell_t lp_VergeCore_VergeCore_qSchurScaled___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_qSchurScaled___closed__2;
static lean_once_cell_t lp_VergeCore_VergeCore_qSchurScaled___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_qSchurScaled___closed__3;
static lean_once_cell_t lp_VergeCore_VergeCore_qSchurScaled___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_qSchurScaled___closed__4;
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_qSchurScaled(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_VergeCore_VergeCore_qSchurSOS___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_qSchurSOS___closed__0;
static lean_once_cell_t lp_VergeCore_VergeCore_qSchurSOS___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_qSchurSOS___closed__1;
static lean_once_cell_t lp_VergeCore_VergeCore_qSchurSOS___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_qSchurSOS___closed__2;
static lean_once_cell_t lp_VergeCore_VergeCore_qSchurSOS___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_qSchurSOS___closed__3;
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_qSchurSOS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_qForm3(lean_object* v_cxx_1_, lean_object* v_cyy_2_, lean_object* v_czz_3_, lean_object* v_cxy_4_, lean_object* v_cyz_5_, lean_object* v_cxz_6_, lean_object* v_x_7_, lean_object* v_y_8_, lean_object* v_z_9_){
_start:
{
lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; 
lean_inc_ref(v_x_7_);
v___x_10_ = lp_VergeCore_VergeCore_Z_mul(v_x_7_, v_x_7_);
v___x_11_ = lp_VergeCore_VergeCore_Z_mul(v_cxx_1_, v___x_10_);
lean_inc_ref_n(v_y_8_, 2);
v___x_12_ = lp_VergeCore_VergeCore_Z_mul(v_y_8_, v_y_8_);
v___x_13_ = lp_VergeCore_VergeCore_Z_mul(v_cyy_2_, v___x_12_);
v___x_14_ = lp_VergeCore_VergeCore_Z_add(v___x_11_, v___x_13_);
lean_dec_ref(v___x_11_);
lean_inc_ref_n(v_z_9_, 2);
v___x_15_ = lp_VergeCore_VergeCore_Z_mul(v_z_9_, v_z_9_);
v___x_16_ = lp_VergeCore_VergeCore_Z_mul(v_czz_3_, v___x_15_);
v___x_17_ = lp_VergeCore_VergeCore_Z_mul(v_x_7_, v_y_8_);
v___x_18_ = lp_VergeCore_VergeCore_Z_mul(v_cxy_4_, v___x_17_);
v___x_19_ = lp_VergeCore_VergeCore_Z_add(v___x_16_, v___x_18_);
lean_dec_ref(v___x_16_);
v___x_20_ = lp_VergeCore_VergeCore_Z_add(v___x_14_, v___x_19_);
lean_dec_ref(v___x_14_);
v___x_21_ = lp_VergeCore_VergeCore_Z_mul(v_y_8_, v_z_9_);
lean_dec_ref(v_y_8_);
v___x_22_ = lp_VergeCore_VergeCore_Z_mul(v_cyz_5_, v___x_21_);
v___x_23_ = lp_VergeCore_VergeCore_Z_mul(v_x_7_, v_z_9_);
lean_dec_ref(v_x_7_);
v___x_24_ = lp_VergeCore_VergeCore_Z_mul(v_cxz_6_, v___x_23_);
v___x_25_ = lp_VergeCore_VergeCore_Z_add(v___x_22_, v___x_24_);
lean_dec_ref(v___x_22_);
v___x_26_ = lp_VergeCore_VergeCore_Z_add(v___x_20_, v___x_25_);
lean_dec_ref(v___x_20_);
return v___x_26_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_qForm3___boxed(lean_object* v_cxx_27_, lean_object* v_cyy_28_, lean_object* v_czz_29_, lean_object* v_cxy_30_, lean_object* v_cyz_31_, lean_object* v_cxz_32_, lean_object* v_x_33_, lean_object* v_y_34_, lean_object* v_z_35_){
_start:
{
lean_object* v_res_36_; 
v_res_36_ = lp_VergeCore_VergeCore_qForm3(v_cxx_27_, v_cyy_28_, v_czz_29_, v_cxy_30_, v_cyz_31_, v_cxz_32_, v_x_33_, v_y_34_, v_z_35_);
lean_dec_ref(v_cxz_32_);
lean_dec_ref(v_cyz_31_);
lean_dec_ref(v_cxy_30_);
lean_dec_ref(v_czz_29_);
lean_dec_ref(v_cyy_28_);
lean_dec_ref(v_cxx_27_);
return v_res_36_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_qSchurScaled___closed__0(void){
_start:
{
lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_37_ = lean_unsigned_to_nat(2u);
v___x_38_ = lp_VergeCore_VergeCore_Z_ofNat(v___x_37_);
return v___x_38_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_qSchurScaled___closed__1(void){
_start:
{
lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_39_ = lean_unsigned_to_nat(4u);
v___x_40_ = lp_VergeCore_VergeCore_Z_ofNat(v___x_39_);
return v___x_40_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_qSchurScaled___closed__2(void){
_start:
{
lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_41_ = lean_unsigned_to_nat(6u);
v___x_42_ = lp_VergeCore_VergeCore_Z_ofNat(v___x_41_);
return v___x_42_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_qSchurScaled___closed__3(void){
_start:
{
lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_43_ = lean_unsigned_to_nat(4u);
v___x_44_ = lp_VergeCore_VergeCore_Z_negOfNat(v___x_43_);
return v___x_44_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_qSchurScaled___closed__4(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_45_ = lean_unsigned_to_nat(8u);
v___x_46_ = lp_VergeCore_VergeCore_Z_negOfNat(v___x_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_qSchurScaled(lean_object* v_p_47_, lean_object* v_q_48_, lean_object* v_x_49_, lean_object* v_y_50_, lean_object* v_z_51_){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_52_ = lean_obj_once(&lp_VergeCore_VergeCore_qSchurScaled___closed__0, &lp_VergeCore_VergeCore_qSchurScaled___closed__0_once, _init_lp_VergeCore_VergeCore_qSchurScaled___closed__0);
v___x_53_ = lp_VergeCore_VergeCore_Z_mul(v___x_52_, v_p_47_);
v___x_54_ = lean_obj_once(&lp_VergeCore_VergeCore_qSchurScaled___closed__1, &lp_VergeCore_VergeCore_qSchurScaled___closed__1_once, _init_lp_VergeCore_VergeCore_qSchurScaled___closed__1);
lean_inc_ref_n(v_q_48_, 3);
v___x_55_ = lp_VergeCore_VergeCore_Z_mul(v___x_54_, v_q_48_);
v___x_56_ = lean_obj_once(&lp_VergeCore_VergeCore_qSchurScaled___closed__2, &lp_VergeCore_VergeCore_qSchurScaled___closed__2_once, _init_lp_VergeCore_VergeCore_qSchurScaled___closed__2);
v___x_57_ = lp_VergeCore_VergeCore_Z_mul(v___x_56_, v_q_48_);
v___x_58_ = lean_obj_once(&lp_VergeCore_VergeCore_qSchurScaled___closed__3, &lp_VergeCore_VergeCore_qSchurScaled___closed__3_once, _init_lp_VergeCore_VergeCore_qSchurScaled___closed__3);
v___x_59_ = lp_VergeCore_VergeCore_Z_mul(v___x_58_, v_q_48_);
v___x_60_ = lean_obj_once(&lp_VergeCore_VergeCore_qSchurScaled___closed__4, &lp_VergeCore_VergeCore_qSchurScaled___closed__4_once, _init_lp_VergeCore_VergeCore_qSchurScaled___closed__4);
v___x_61_ = lp_VergeCore_VergeCore_Z_mul(v___x_60_, v_q_48_);
v___x_62_ = lp_VergeCore_VergeCore_qForm3(v___x_53_, v___x_55_, v___x_57_, v___x_59_, v___x_61_, v___x_59_, v_x_49_, v_y_50_, v_z_51_);
lean_dec_ref(v___x_61_);
lean_dec_ref(v___x_59_);
lean_dec_ref(v___x_57_);
lean_dec_ref(v___x_55_);
lean_dec_ref(v___x_53_);
return v___x_62_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_qSchurSOS___closed__0(void){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_63_ = lean_unsigned_to_nat(9u);
v___x_64_ = lp_VergeCore_VergeCore_Z_ofNat(v___x_63_);
return v___x_64_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_qSchurSOS___closed__1(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; 
v___x_65_ = lean_unsigned_to_nat(1u);
v___x_66_ = lp_VergeCore_VergeCore_Z_negOfNat(v___x_65_);
return v___x_66_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_qSchurSOS___closed__2(void){
_start:
{
lean_object* v___x_67_; lean_object* v___x_68_; 
v___x_67_ = lean_unsigned_to_nat(2u);
v___x_68_ = lp_VergeCore_VergeCore_Z_negOfNat(v___x_67_);
return v___x_68_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_qSchurSOS___closed__3(void){
_start:
{
lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_69_ = lean_unsigned_to_nat(1u);
v___x_70_ = lp_VergeCore_VergeCore_Z_ofNat(v___x_69_);
return v___x_70_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_qSchurSOS(lean_object* v_p_71_, lean_object* v_q_72_, lean_object* v_x_73_, lean_object* v_y_74_, lean_object* v_z_75_){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v_c0_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v_s1_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v_s2_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_76_ = lean_obj_once(&lp_VergeCore_VergeCore_qSchurScaled___closed__0, &lp_VergeCore_VergeCore_qSchurScaled___closed__0_once, _init_lp_VergeCore_VergeCore_qSchurScaled___closed__0);
v___x_77_ = lp_VergeCore_VergeCore_Z_mul(v___x_76_, v_p_71_);
v___x_78_ = lean_obj_once(&lp_VergeCore_VergeCore_qSchurSOS___closed__0, &lp_VergeCore_VergeCore_qSchurSOS___closed__0_once, _init_lp_VergeCore_VergeCore_qSchurSOS___closed__0);
lean_inc_ref(v_q_72_);
v___x_79_ = lp_VergeCore_VergeCore_Z_mul(v___x_78_, v_q_72_);
v_c0_80_ = lp_VergeCore_VergeCore_Z_sub(v___x_77_, v___x_79_);
lean_dec_ref(v___x_77_);
v___x_81_ = lean_obj_once(&lp_VergeCore_VergeCore_qSchurSOS___closed__1, &lp_VergeCore_VergeCore_qSchurSOS___closed__1_once, _init_lp_VergeCore_VergeCore_qSchurSOS___closed__1);
lean_inc_ref_n(v_x_73_, 3);
v___x_82_ = lp_VergeCore_VergeCore_Z_mul(v___x_81_, v_x_73_);
lean_inc_ref(v_y_74_);
v___x_83_ = lp_VergeCore_VergeCore_Z_mul(v___x_76_, v_y_74_);
v___x_84_ = lp_VergeCore_VergeCore_Z_add(v___x_82_, v___x_83_);
lean_dec_ref(v___x_82_);
v___x_85_ = lean_obj_once(&lp_VergeCore_VergeCore_qSchurSOS___closed__2, &lp_VergeCore_VergeCore_qSchurSOS___closed__2_once, _init_lp_VergeCore_VergeCore_qSchurSOS___closed__2);
lean_inc_ref(v_z_75_);
v___x_86_ = lp_VergeCore_VergeCore_Z_mul(v___x_85_, v_z_75_);
v_s1_87_ = lp_VergeCore_VergeCore_Z_add(v___x_84_, v___x_86_);
lean_dec_ref(v___x_84_);
v___x_88_ = lp_VergeCore_VergeCore_Z_mul(v___x_85_, v_x_73_);
v___x_89_ = lp_VergeCore_VergeCore_Z_zero;
v___x_90_ = lp_VergeCore_VergeCore_Z_mul(v___x_89_, v_y_74_);
v___x_91_ = lp_VergeCore_VergeCore_Z_add(v___x_88_, v___x_90_);
lean_dec_ref(v___x_88_);
v___x_92_ = lean_obj_once(&lp_VergeCore_VergeCore_qSchurSOS___closed__3, &lp_VergeCore_VergeCore_qSchurSOS___closed__3_once, _init_lp_VergeCore_VergeCore_qSchurSOS___closed__3);
v___x_93_ = lp_VergeCore_VergeCore_Z_mul(v___x_92_, v_z_75_);
v_s2_94_ = lp_VergeCore_VergeCore_Z_add(v___x_91_, v___x_93_);
lean_dec_ref(v___x_91_);
v___x_95_ = lp_VergeCore_VergeCore_Z_mul(v_x_73_, v_x_73_);
lean_dec_ref(v_x_73_);
v___x_96_ = lp_VergeCore_VergeCore_Z_mul(v_c0_80_, v___x_95_);
lean_dec_ref(v_c0_80_);
lean_inc_ref(v_s1_87_);
v___x_97_ = lp_VergeCore_VergeCore_Z_mul(v_s1_87_, v_s1_87_);
lean_dec_ref(v_s1_87_);
v___x_98_ = lp_VergeCore_VergeCore_Z_mul(v_q_72_, v___x_97_);
v___x_99_ = lp_VergeCore_VergeCore_Z_add(v___x_96_, v___x_98_);
lean_dec_ref(v___x_96_);
v___x_100_ = lp_VergeCore_VergeCore_Z_mul(v___x_76_, v_q_72_);
lean_inc_ref(v_s2_94_);
v___x_101_ = lp_VergeCore_VergeCore_Z_mul(v_s2_94_, v_s2_94_);
lean_dec_ref(v_s2_94_);
v___x_102_ = lp_VergeCore_VergeCore_Z_mul(v___x_100_, v___x_101_);
lean_dec_ref(v___x_100_);
v___x_103_ = lp_VergeCore_VergeCore_Z_add(v___x_99_, v___x_102_);
lean_dec_ref(v___x_99_);
return v___x_103_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_VergeCore_VergeCore_SignedArith(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_VergeCore_VergeCore_Lakatos(uint8_t builtin) {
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
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

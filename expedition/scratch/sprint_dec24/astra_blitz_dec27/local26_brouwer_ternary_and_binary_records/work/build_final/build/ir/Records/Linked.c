// Lean compiler output
// Module: Records.Linked
// Imports: public import Init public meta import Init public import Records.Dual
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
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lp_IntegerBounds_Bounds_contain(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_IntegerBounds_Bounds_basis(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_IntegerBounds_Bounds_fall(lean_object*, lean_object*);
lean_object* lp_IntegerBounds_Bounds_S___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_List_range(lean_object*);
lean_object* lp_IntegerBounds_Bounds_cut(lean_object*, lean_object*, lean_object*);
lean_object* lp_IntegerBounds_Bounds_top(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
static lean_once_cell_t lp_IntegerBounds_Bounds_tangentVal___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_IntegerBounds_Bounds_tangentVal___closed__0;
static lean_once_cell_t lp_IntegerBounds_Bounds_tangentVal___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_IntegerBounds_Bounds_tangentVal___closed__1;
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_tangentVal(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_tangentVal___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_IntegerBounds_List_all___at___00List_all___at___00Bounds_lawful_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_List_all___at___00List_all___at___00Bounds_lawful_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_IntegerBounds_List_all___at___00Bounds_lawful_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_List_all___at___00Bounds_lawful_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_IntegerBounds_Bounds_lawful___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_IntegerBounds_Bounds_lawful___closed__0;
LEAN_EXPORT uint8_t lp_IntegerBounds_Bounds_lawful(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_lawful___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_pairKernel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_pairKernel___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_linkedVal___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_linkedVal___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_linkedVal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_linkedFloor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_linkedFloor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_IntegerBounds_List_all___at___00Bounds_linkedValid_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_List_all___at___00Bounds_linkedValid_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_IntegerBounds_Bounds_linkedValid(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_linkedValid___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_lp_IntegerBounds_Bounds_tangentVal___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lean_unsigned_to_nat(2u);
v___x_2_ = lean_nat_to_int(v___x_1_);
return v___x_2_;
}
}
static lean_object* _init_lp_IntegerBounds_Bounds_tangentVal___closed__1(void){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_3_ = lean_unsigned_to_nat(1u);
v___x_4_ = lean_nat_to_int(v___x_3_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_tangentVal(lean_object* v_p_5_, lean_object* v_y_6_, lean_object* v_e_7_, lean_object* v_t_8_){
_start:
{
lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; 
v___x_9_ = lean_obj_once(&lp_IntegerBounds_Bounds_tangentVal___closed__0, &lp_IntegerBounds_Bounds_tangentVal___closed__0_once, _init_lp_IntegerBounds_Bounds_tangentVal___closed__0);
v___x_10_ = lean_int_mul(v___x_9_, v_t_8_);
v___x_11_ = lean_obj_once(&lp_IntegerBounds_Bounds_tangentVal___closed__1, &lp_IntegerBounds_Bounds_tangentVal___closed__1_once, _init_lp_IntegerBounds_Bounds_tangentVal___closed__1);
v___x_12_ = lean_int_add(v___x_10_, v___x_11_);
lean_dec(v___x_10_);
v___x_13_ = lean_nat_to_int(v_y_6_);
v___x_14_ = lean_int_mul(v___x_12_, v___x_13_);
lean_dec(v___x_13_);
lean_dec(v___x_12_);
v___x_15_ = lean_int_mul(v___x_14_, v_e_7_);
lean_dec(v___x_14_);
v___x_16_ = lean_nat_to_int(v_p_5_);
v___x_17_ = lean_int_mul(v___x_16_, v_t_8_);
lean_dec(v___x_16_);
v___x_18_ = lean_int_add(v_t_8_, v___x_11_);
v___x_19_ = lean_int_mul(v___x_17_, v___x_18_);
lean_dec(v___x_18_);
lean_dec(v___x_17_);
v___x_20_ = lean_int_sub(v___x_15_, v___x_19_);
lean_dec(v___x_19_);
lean_dec(v___x_15_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_tangentVal___boxed(lean_object* v_p_21_, lean_object* v_y_22_, lean_object* v_e_23_, lean_object* v_t_24_){
_start:
{
lean_object* v_res_25_; 
v_res_25_ = lp_IntegerBounds_Bounds_tangentVal(v_p_21_, v_y_22_, v_e_23_, v_t_24_);
lean_dec(v_t_24_);
lean_dec(v_e_23_);
return v_res_25_;
}
}
LEAN_EXPORT uint8_t lp_IntegerBounds_List_all___at___00List_all___at___00Bounds_lawful_spec__0_spec__0(lean_object* v___x_26_, lean_object* v_R_27_, lean_object* v_y_28_, lean_object* v_p_29_, lean_object* v___x_30_, lean_object* v_x_31_){
_start:
{
if (lean_obj_tag(v_x_31_) == 0)
{
uint8_t v___x_32_; 
lean_dec(v_p_29_);
lean_dec(v_y_28_);
v___x_32_ = 1;
return v___x_32_;
}
else
{
lean_object* v_head_33_; lean_object* v_tail_34_; lean_object* v_u_35_; lean_object* v_v_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; uint8_t v___x_48_; 
v_head_33_ = lean_ctor_get(v_x_31_, 0);
lean_inc_n(v_head_33_, 2);
v_tail_34_ = lean_ctor_get(v_x_31_, 1);
lean_inc(v_tail_34_);
lean_dec_ref_known(v_x_31_, 2);
v_u_35_ = lean_ctor_get(v_R_27_, 2);
v_v_36_ = lean_ctor_get(v_R_27_, 3);
v___x_37_ = lean_nat_to_int(v_head_33_);
v___x_38_ = lean_int_mul(v___x_26_, v___x_37_);
v___x_39_ = lean_int_mul(v___x_38_, v___x_37_);
lean_dec(v___x_38_);
v___x_40_ = lean_int_mul(v_u_35_, v___x_37_);
v___x_41_ = lean_int_add(v___x_39_, v___x_40_);
lean_dec(v___x_40_);
lean_dec(v___x_39_);
v___x_42_ = lean_int_add(v___x_41_, v_v_36_);
lean_dec(v___x_41_);
v___x_43_ = lean_nat_mul(v_head_33_, v_y_28_);
lean_dec(v_head_33_);
v___x_44_ = lean_nat_div(v___x_43_, v_p_29_);
lean_dec(v___x_43_);
v___x_45_ = lean_nat_to_int(v___x_44_);
lean_inc(v_y_28_);
lean_inc(v_p_29_);
v___x_46_ = lp_IntegerBounds_Bounds_tangentVal(v_p_29_, v_y_28_, v___x_37_, v___x_45_);
lean_dec(v___x_45_);
lean_dec(v___x_37_);
v___x_47_ = lean_int_mul(v___x_30_, v___x_46_);
lean_dec(v___x_46_);
v___x_48_ = lean_int_dec_le(v___x_42_, v___x_47_);
lean_dec(v___x_47_);
lean_dec(v___x_42_);
if (v___x_48_ == 0)
{
lean_dec(v_tail_34_);
lean_dec(v_p_29_);
lean_dec(v_y_28_);
return v___x_48_;
}
else
{
v_x_31_ = v_tail_34_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_List_all___at___00List_all___at___00Bounds_lawful_spec__0_spec__0___boxed(lean_object* v___x_50_, lean_object* v_R_51_, lean_object* v_y_52_, lean_object* v_p_53_, lean_object* v___x_54_, lean_object* v_x_55_){
_start:
{
uint8_t v_res_56_; lean_object* v_r_57_; 
v_res_56_ = lp_IntegerBounds_List_all___at___00List_all___at___00Bounds_lawful_spec__0_spec__0(v___x_50_, v_R_51_, v_y_52_, v_p_53_, v___x_54_, v_x_55_);
lean_dec(v___x_54_);
lean_dec_ref(v_R_51_);
lean_dec(v___x_50_);
v_r_57_ = lean_box(v_res_56_);
return v_r_57_;
}
}
LEAN_EXPORT uint8_t lp_IntegerBounds_List_all___at___00Bounds_lawful_spec__0(lean_object* v___x_58_, lean_object* v_R_59_, lean_object* v_y_60_, lean_object* v_p_61_, lean_object* v___x_62_, lean_object* v_x_63_){
_start:
{
if (lean_obj_tag(v_x_63_) == 0)
{
uint8_t v___x_64_; 
lean_dec(v_p_61_);
lean_dec(v_y_60_);
v___x_64_ = 1;
return v___x_64_;
}
else
{
lean_object* v_head_65_; lean_object* v_tail_66_; lean_object* v_u_67_; lean_object* v_v_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; uint8_t v___x_80_; 
v_head_65_ = lean_ctor_get(v_x_63_, 0);
lean_inc_n(v_head_65_, 2);
v_tail_66_ = lean_ctor_get(v_x_63_, 1);
lean_inc(v_tail_66_);
lean_dec_ref_known(v_x_63_, 2);
v_u_67_ = lean_ctor_get(v_R_59_, 2);
v_v_68_ = lean_ctor_get(v_R_59_, 3);
v___x_69_ = lean_nat_to_int(v_head_65_);
v___x_70_ = lean_int_mul(v___x_58_, v___x_69_);
v___x_71_ = lean_int_mul(v___x_70_, v___x_69_);
lean_dec(v___x_70_);
v___x_72_ = lean_int_mul(v_u_67_, v___x_69_);
v___x_73_ = lean_int_add(v___x_71_, v___x_72_);
lean_dec(v___x_72_);
lean_dec(v___x_71_);
v___x_74_ = lean_int_add(v___x_73_, v_v_68_);
lean_dec(v___x_73_);
v___x_75_ = lean_nat_mul(v_head_65_, v_y_60_);
lean_dec(v_head_65_);
v___x_76_ = lean_nat_div(v___x_75_, v_p_61_);
lean_dec(v___x_75_);
v___x_77_ = lean_nat_to_int(v___x_76_);
lean_inc(v_y_60_);
lean_inc(v_p_61_);
v___x_78_ = lp_IntegerBounds_Bounds_tangentVal(v_p_61_, v_y_60_, v___x_69_, v___x_77_);
lean_dec(v___x_77_);
lean_dec(v___x_69_);
v___x_79_ = lean_int_mul(v___x_62_, v___x_78_);
lean_dec(v___x_78_);
v___x_80_ = lean_int_dec_le(v___x_74_, v___x_79_);
lean_dec(v___x_79_);
lean_dec(v___x_74_);
if (v___x_80_ == 0)
{
lean_dec(v_tail_66_);
lean_dec(v_p_61_);
lean_dec(v_y_60_);
return v___x_80_;
}
else
{
uint8_t v___x_81_; 
v___x_81_ = lp_IntegerBounds_List_all___at___00List_all___at___00Bounds_lawful_spec__0_spec__0(v___x_58_, v_R_59_, v_y_60_, v_p_61_, v___x_62_, v_tail_66_);
return v___x_81_;
}
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_List_all___at___00Bounds_lawful_spec__0___boxed(lean_object* v___x_82_, lean_object* v_R_83_, lean_object* v_y_84_, lean_object* v_p_85_, lean_object* v___x_86_, lean_object* v_x_87_){
_start:
{
uint8_t v_res_88_; lean_object* v_r_89_; 
v_res_88_ = lp_IntegerBounds_List_all___at___00Bounds_lawful_spec__0(v___x_82_, v_R_83_, v_y_84_, v_p_85_, v___x_86_, v_x_87_);
lean_dec(v___x_86_);
lean_dec_ref(v_R_83_);
lean_dec(v___x_82_);
v_r_89_ = lean_box(v_res_88_);
return v_r_89_;
}
}
static lean_object* _init_lp_IntegerBounds_Bounds_lawful___closed__0(void){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; 
v___x_90_ = lean_unsigned_to_nat(0u);
v___x_91_ = lean_nat_to_int(v___x_90_);
return v___x_91_;
}
}
LEAN_EXPORT uint8_t lp_IntegerBounds_Bounds_lawful(lean_object* v_R_92_, lean_object* v_p_93_, lean_object* v_y_94_){
_start:
{
lean_object* v_a_95_; lean_object* v_b_96_; lean_object* v_u_97_; lean_object* v_z_98_; lean_object* v___x_99_; uint8_t v___x_100_; 
v_a_95_ = lean_ctor_get(v_R_92_, 0);
v_b_96_ = lean_ctor_get(v_R_92_, 1);
v_u_97_ = lean_ctor_get(v_R_92_, 2);
v_z_98_ = lean_ctor_get(v_R_92_, 4);
v___x_99_ = lean_unsigned_to_nat(0u);
v___x_100_ = lean_nat_dec_lt(v___x_99_, v_p_93_);
if (v___x_100_ == 0)
{
lean_dec(v_y_94_);
lean_dec(v_p_93_);
lean_dec_ref(v_R_92_);
return v___x_100_;
}
else
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v_g_108_; lean_object* v___x_109_; uint8_t v___x_110_; 
lean_inc(v_a_95_);
v___x_101_ = lean_nat_to_int(v_a_95_);
lean_inc(v_y_94_);
v___x_102_ = lean_nat_to_int(v_y_94_);
lean_inc(v_b_96_);
v___x_103_ = lean_nat_to_int(v_b_96_);
v___x_104_ = lean_int_mul(v___x_101_, v___x_102_);
v___x_105_ = lean_int_mul(v___x_104_, v___x_102_);
lean_dec(v___x_102_);
lean_dec(v___x_104_);
lean_inc(v_p_93_);
v___x_106_ = lean_nat_to_int(v_p_93_);
v___x_107_ = lean_int_mul(v___x_103_, v___x_106_);
v_g_108_ = lean_int_sub(v___x_105_, v___x_107_);
lean_dec(v___x_107_);
lean_dec(v___x_105_);
v___x_109_ = lean_obj_once(&lp_IntegerBounds_Bounds_lawful___closed__0, &lp_IntegerBounds_Bounds_lawful___closed__0_once, _init_lp_IntegerBounds_Bounds_lawful___closed__0);
v___x_110_ = lean_int_dec_le(v___x_109_, v_g_108_);
if (v___x_110_ == 0)
{
lean_dec(v_g_108_);
lean_dec(v___x_106_);
lean_dec(v___x_103_);
lean_dec(v___x_101_);
lean_dec(v_y_94_);
lean_dec(v_p_93_);
lean_dec_ref(v_R_92_);
return v___x_110_;
}
else
{
lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; uint8_t v___x_117_; 
v___x_111_ = lean_int_mul(v_u_97_, v___x_106_);
v___x_112_ = lean_obj_once(&lp_IntegerBounds_Bounds_tangentVal___closed__0, &lp_IntegerBounds_Bounds_tangentVal___closed__0_once, _init_lp_IntegerBounds_Bounds_tangentVal___closed__0);
lean_inc(v_z_98_);
v___x_113_ = lean_nat_to_int(v_z_98_);
v___x_114_ = lean_int_mul(v___x_112_, v___x_113_);
lean_dec(v___x_113_);
v___x_115_ = lean_int_add(v___x_114_, v___x_106_);
lean_dec(v___x_106_);
lean_dec(v___x_114_);
v___x_116_ = lean_int_mul(v_g_108_, v___x_115_);
lean_dec(v___x_115_);
lean_dec(v_g_108_);
v___x_117_ = lean_int_dec_le(v___x_111_, v___x_116_);
lean_dec(v___x_116_);
lean_dec(v___x_111_);
if (v___x_117_ == 0)
{
lean_dec(v___x_103_);
lean_dec(v___x_101_);
lean_dec(v_y_94_);
lean_dec(v_p_93_);
lean_dec_ref(v_R_92_);
return v___x_117_;
}
else
{
lean_object* v___x_118_; lean_object* v___x_119_; uint8_t v___x_120_; 
v___x_118_ = lean_nat_add(v_z_98_, v_p_93_);
v___x_119_ = l_List_range(v___x_118_);
v___x_120_ = lp_IntegerBounds_List_all___at___00Bounds_lawful_spec__0(v___x_103_, v_R_92_, v_y_94_, v_p_93_, v___x_101_, v___x_119_);
lean_dec(v___x_101_);
lean_dec_ref(v_R_92_);
lean_dec(v___x_103_);
return v___x_120_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_lawful___boxed(lean_object* v_R_121_, lean_object* v_p_122_, lean_object* v_y_123_){
_start:
{
uint8_t v_res_124_; lean_object* v_r_125_; 
v_res_124_ = lp_IntegerBounds_Bounds_lawful(v_R_121_, v_p_122_, v_y_123_);
v_r_125_ = lean_box(v_res_124_);
return v_r_125_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_pairKernel(lean_object* v_R_126_, lean_object* v_k_127_, lean_object* v_cs_128_, lean_object* v_i_129_, lean_object* v_j_130_){
_start:
{
lean_object* v_a_131_; lean_object* v_b_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; 
v_a_131_ = lean_ctor_get(v_R_126_, 0);
lean_inc(v_a_131_);
v_b_132_ = lean_ctor_get(v_R_126_, 1);
lean_inc(v_b_132_);
lean_dec_ref(v_R_126_);
v___x_133_ = lean_nat_to_int(v_a_131_);
v___x_134_ = lean_unsigned_to_nat(1u);
v___x_135_ = lean_nat_add(v_k_127_, v___x_134_);
lean_inc(v_j_130_);
lean_inc(v_i_129_);
lean_inc(v_cs_128_);
v___x_136_ = lp_IntegerBounds_Bounds_contain(v___x_135_, v_cs_128_, v_i_129_, v_j_130_);
lean_dec(v___x_135_);
v___x_137_ = lean_int_mul(v___x_133_, v___x_136_);
lean_dec(v___x_136_);
lean_dec(v___x_133_);
v___x_138_ = lean_nat_to_int(v_b_132_);
v___x_139_ = lp_IntegerBounds_Bounds_contain(v_k_127_, v_cs_128_, v_i_129_, v_j_130_);
v___x_140_ = lean_int_mul(v___x_138_, v___x_139_);
lean_dec(v___x_139_);
lean_dec(v___x_138_);
v___x_141_ = lean_int_sub(v___x_137_, v___x_140_);
lean_dec(v___x_140_);
lean_dec(v___x_137_);
return v___x_141_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_pairKernel___boxed(lean_object* v_R_142_, lean_object* v_k_143_, lean_object* v_cs_144_, lean_object* v_i_145_, lean_object* v_j_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = lp_IntegerBounds_Bounds_pairKernel(v_R_142_, v_k_143_, v_cs_144_, v_i_145_, v_j_146_);
lean_dec(v_k_143_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_linkedVal___lam__0(lean_object* v_n_148_, lean_object* v_w_149_, lean_object* v_x_150_, lean_object* v_p_151_){
_start:
{
lean_object* v_fst_152_; lean_object* v_snd_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; 
v_fst_152_ = lean_ctor_get(v_p_151_, 0);
lean_inc(v_fst_152_);
v_snd_153_ = lean_ctor_get(v_p_151_, 1);
lean_inc(v_snd_153_);
lean_dec_ref(v_p_151_);
v___x_154_ = lean_nat_to_int(v_snd_153_);
v___x_155_ = lean_unsigned_to_nat(2u);
v___x_156_ = lp_IntegerBounds_Bounds_basis(v___x_155_, v_n_148_, v_w_149_, v_fst_152_, v_x_150_);
lean_dec(v_fst_152_);
v___x_157_ = lean_int_mul(v___x_154_, v___x_156_);
lean_dec(v___x_156_);
lean_dec(v___x_154_);
return v___x_157_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_linkedVal___lam__0___boxed(lean_object* v_n_158_, lean_object* v_w_159_, lean_object* v_x_160_, lean_object* v_p_161_){
_start:
{
lean_object* v_res_162_; 
v_res_162_ = lp_IntegerBounds_Bounds_linkedVal___lam__0(v_n_158_, v_w_159_, v_x_160_, v_p_161_);
lean_dec(v_w_159_);
lean_dec(v_n_158_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_linkedVal(lean_object* v_n_163_, lean_object* v_w_164_, lean_object* v_R_165_, lean_object* v_D_166_, lean_object* v_x_167_){
_start:
{
lean_object* v_r_168_; lean_object* v_c_169_; lean_object* v_terms_170_; lean_object* v_a_171_; lean_object* v_b_172_; lean_object* v___f_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v_r_168_ = lean_ctor_get(v_D_166_, 0);
lean_inc(v_r_168_);
v_c_169_ = lean_ctor_get(v_D_166_, 2);
lean_inc(v_c_169_);
v_terms_170_ = lean_ctor_get(v_D_166_, 3);
lean_inc(v_terms_170_);
lean_dec_ref(v_D_166_);
v_a_171_ = lean_ctor_get(v_R_165_, 0);
lean_inc(v_a_171_);
v_b_172_ = lean_ctor_get(v_R_165_, 1);
lean_inc(v_b_172_);
lean_dec_ref(v_R_165_);
lean_inc_n(v_x_167_, 2);
v___f_173_ = lean_alloc_closure((void*)(lp_IntegerBounds_Bounds_linkedVal___lam__0___boxed), 4, 3);
lean_closure_set(v___f_173_, 0, v_n_163_);
lean_closure_set(v___f_173_, 1, v_w_164_);
lean_closure_set(v___f_173_, 2, v_x_167_);
v___x_174_ = lean_nat_to_int(v_c_169_);
v___x_175_ = lean_nat_to_int(v_a_171_);
v___x_176_ = lean_unsigned_to_nat(1u);
v___x_177_ = lean_nat_add(v_r_168_, v___x_176_);
v___x_178_ = lp_IntegerBounds_Bounds_fall(v_x_167_, v___x_177_);
lean_dec(v___x_177_);
v___x_179_ = lean_int_mul(v___x_175_, v___x_178_);
lean_dec(v___x_178_);
lean_dec(v___x_175_);
v___x_180_ = lean_nat_to_int(v_b_172_);
v___x_181_ = lp_IntegerBounds_Bounds_fall(v_x_167_, v_r_168_);
lean_dec(v_r_168_);
v___x_182_ = lean_int_mul(v___x_180_, v___x_181_);
lean_dec(v___x_181_);
lean_dec(v___x_180_);
v___x_183_ = lean_int_sub(v___x_179_, v___x_182_);
lean_dec(v___x_182_);
lean_dec(v___x_179_);
v___x_184_ = lean_int_mul(v___x_174_, v___x_183_);
lean_dec(v___x_183_);
lean_dec(v___x_174_);
v___x_185_ = lp_IntegerBounds_Bounds_S___redArg(v_terms_170_, v___f_173_);
v___x_186_ = lean_int_add(v___x_184_, v___x_185_);
lean_dec(v___x_185_);
lean_dec(v___x_184_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_linkedFloor(lean_object* v_n_187_, lean_object* v_w_188_, lean_object* v_m_189_, lean_object* v_R_190_, lean_object* v_D_191_){
_start:
{
lean_object* v_r_192_; lean_object* v_c_193_; lean_object* v_u_194_; lean_object* v_v_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; 
v_r_192_ = lean_ctor_get(v_D_191_, 0);
lean_inc(v_r_192_);
v_c_193_ = lean_ctor_get(v_D_191_, 2);
lean_inc(v_c_193_);
lean_dec_ref(v_D_191_);
v_u_194_ = lean_ctor_get(v_R_190_, 2);
v_v_195_ = lean_ctor_get(v_R_190_, 3);
v___x_196_ = lean_nat_to_int(v_c_193_);
v___x_197_ = lp_IntegerBounds_Bounds_fall(v_w_188_, v_r_192_);
v___x_198_ = lean_nat_to_int(v_m_189_);
v___x_199_ = lean_int_mul(v___x_197_, v___x_198_);
lean_dec(v___x_198_);
lean_dec(v___x_197_);
v___x_200_ = lean_int_mul(v_u_194_, v___x_199_);
lean_dec(v___x_199_);
v___x_201_ = lp_IntegerBounds_Bounds_fall(v_n_187_, v_r_192_);
lean_dec(v_r_192_);
v___x_202_ = lean_int_mul(v_v_195_, v___x_201_);
lean_dec(v___x_201_);
v___x_203_ = lean_int_add(v___x_200_, v___x_202_);
lean_dec(v___x_202_);
lean_dec(v___x_200_);
v___x_204_ = lean_int_mul(v___x_196_, v___x_203_);
lean_dec(v___x_203_);
lean_dec(v___x_196_);
return v___x_204_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_linkedFloor___boxed(lean_object* v_n_205_, lean_object* v_w_206_, lean_object* v_m_207_, lean_object* v_R_208_, lean_object* v_D_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = lp_IntegerBounds_Bounds_linkedFloor(v_n_205_, v_w_206_, v_m_207_, v_R_208_, v_D_209_);
lean_dec_ref(v_R_208_);
return v_res_210_;
}
}
LEAN_EXPORT uint8_t lp_IntegerBounds_List_all___at___00Bounds_linkedValid_spec__0(lean_object* v_n_211_, lean_object* v_w_212_, lean_object* v_R_213_, lean_object* v_D_214_, lean_object* v_x_215_){
_start:
{
if (lean_obj_tag(v_x_215_) == 0)
{
uint8_t v___x_216_; 
lean_dec_ref(v_D_214_);
lean_dec_ref(v_R_213_);
lean_dec(v_w_212_);
lean_dec(v_n_211_);
v___x_216_ = 1;
return v___x_216_;
}
else
{
lean_object* v_head_217_; lean_object* v_tail_218_; lean_object* v_limit_219_; lean_object* v___x_220_; uint8_t v___x_221_; 
v_head_217_ = lean_ctor_get(v_x_215_, 0);
lean_inc(v_head_217_);
v_tail_218_ = lean_ctor_get(v_x_215_, 1);
lean_inc(v_tail_218_);
lean_dec_ref_known(v_x_215_, 2);
v_limit_219_ = lean_ctor_get(v_D_214_, 4);
lean_inc_ref(v_D_214_);
lean_inc_ref(v_R_213_);
lean_inc(v_w_212_);
lean_inc(v_n_211_);
v___x_220_ = lp_IntegerBounds_Bounds_linkedVal(v_n_211_, v_w_212_, v_R_213_, v_D_214_, v_head_217_);
v___x_221_ = lean_int_dec_le(v___x_220_, v_limit_219_);
lean_dec(v___x_220_);
if (v___x_221_ == 0)
{
lean_dec(v_tail_218_);
lean_dec_ref(v_D_214_);
lean_dec_ref(v_R_213_);
lean_dec(v_w_212_);
lean_dec(v_n_211_);
return v___x_221_;
}
else
{
v_x_215_ = v_tail_218_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_List_all___at___00Bounds_linkedValid_spec__0___boxed(lean_object* v_n_223_, lean_object* v_w_224_, lean_object* v_R_225_, lean_object* v_D_226_, lean_object* v_x_227_){
_start:
{
uint8_t v_res_228_; lean_object* v_r_229_; 
v_res_228_ = lp_IntegerBounds_List_all___at___00Bounds_linkedValid_spec__0(v_n_223_, v_w_224_, v_R_225_, v_D_226_, v_x_227_);
v_r_229_ = lean_box(v_res_228_);
return v_r_229_;
}
}
LEAN_EXPORT uint8_t lp_IntegerBounds_Bounds_linkedValid(lean_object* v_n_230_, lean_object* v_d_231_, lean_object* v_w_232_, lean_object* v_b_233_, lean_object* v_R_234_, lean_object* v_D_235_){
_start:
{
lean_object* v_r_236_; lean_object* v_limit_237_; uint8_t v___x_238_; 
v_r_236_ = lean_ctor_get(v_D_235_, 0);
v_limit_237_ = lean_ctor_get(v_D_235_, 4);
v___x_238_ = lean_nat_dec_lt(v_r_236_, v_w_232_);
if (v___x_238_ == 0)
{
lean_dec_ref(v_D_235_);
lean_dec_ref(v_R_234_);
lean_dec(v_b_233_);
lean_dec(v_w_232_);
lean_dec(v_n_230_);
return v___x_238_;
}
else
{
lean_object* v___x_239_; lean_object* v___x_240_; uint8_t v___x_241_; 
v___x_239_ = lean_nat_sub(v_n_230_, v_r_236_);
v___x_240_ = lean_nat_sub(v_w_232_, v_r_236_);
lean_inc_ref(v_R_234_);
v___x_241_ = lp_IntegerBounds_Bounds_lawful(v_R_234_, v___x_239_, v___x_240_);
if (v___x_241_ == 0)
{
lean_dec_ref(v_D_235_);
lean_dec_ref(v_R_234_);
lean_dec(v_b_233_);
lean_dec(v_w_232_);
lean_dec(v_n_230_);
return v___x_241_;
}
else
{
lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; uint8_t v___x_246_; 
v___x_242_ = lp_IntegerBounds_Bounds_cut(v_n_230_, v_d_231_, v_w_232_);
v___x_243_ = lean_unsigned_to_nat(1u);
v___x_244_ = lean_nat_add(v___x_242_, v___x_243_);
lean_dec(v___x_242_);
v___x_245_ = l_List_range(v___x_244_);
lean_inc_ref(v_D_235_);
lean_inc_ref(v_R_234_);
lean_inc(v_w_232_);
lean_inc(v_n_230_);
v___x_246_ = lp_IntegerBounds_List_all___at___00Bounds_linkedValid_spec__0(v_n_230_, v_w_232_, v_R_234_, v_D_235_, v___x_245_);
if (v___x_246_ == 0)
{
lean_dec_ref(v_D_235_);
lean_dec_ref(v_R_234_);
lean_dec(v_b_233_);
lean_dec(v_w_232_);
lean_dec(v_n_230_);
return v___x_246_;
}
else
{
lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; uint8_t v___x_257_; 
lean_inc(v_b_233_);
v___x_247_ = lean_nat_to_int(v_b_233_);
v___x_248_ = lean_obj_once(&lp_IntegerBounds_Bounds_tangentVal___closed__1, &lp_IntegerBounds_Bounds_tangentVal___closed__1_once, _init_lp_IntegerBounds_Bounds_tangentVal___closed__1);
v___x_249_ = lean_int_add(v___x_247_, v___x_248_);
v___x_250_ = lp_IntegerBounds_Bounds_top(v_n_230_, v_w_232_);
lean_inc_ref(v_D_235_);
lean_inc_ref(v_R_234_);
lean_inc(v_w_232_);
lean_inc(v_n_230_);
v___x_251_ = lp_IntegerBounds_Bounds_linkedVal(v_n_230_, v_w_232_, v_R_234_, v_D_235_, v___x_250_);
v___x_252_ = lean_int_mul(v___x_247_, v_limit_237_);
lean_dec(v___x_247_);
v___x_253_ = lean_int_add(v___x_251_, v___x_252_);
lean_dec(v___x_252_);
lean_dec(v___x_251_);
v___x_254_ = lean_int_mul(v___x_249_, v___x_253_);
lean_dec(v___x_253_);
lean_dec(v___x_249_);
v___x_255_ = lean_nat_add(v_b_233_, v___x_243_);
lean_dec(v_b_233_);
v___x_256_ = lp_IntegerBounds_Bounds_linkedFloor(v_n_230_, v_w_232_, v___x_255_, v_R_234_, v_D_235_);
lean_dec_ref(v_R_234_);
v___x_257_ = lean_int_dec_lt(v___x_254_, v___x_256_);
lean_dec(v___x_256_);
lean_dec(v___x_254_);
return v___x_257_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_linkedValid___boxed(lean_object* v_n_258_, lean_object* v_d_259_, lean_object* v_w_260_, lean_object* v_b_261_, lean_object* v_R_262_, lean_object* v_D_263_){
_start:
{
uint8_t v_res_264_; lean_object* v_r_265_; 
v_res_264_ = lp_IntegerBounds_Bounds_linkedValid(v_n_258_, v_d_259_, v_w_260_, v_b_261_, v_R_262_, v_D_263_);
lean_dec(v_d_259_);
v_r_265_ = lean_box(v_res_264_);
return v_r_265_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_IntegerBounds_Records_Dual(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_IntegerBounds_Records_Linked(uint8_t builtin) {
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
res = initialize_IntegerBounds_Records_Dual(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

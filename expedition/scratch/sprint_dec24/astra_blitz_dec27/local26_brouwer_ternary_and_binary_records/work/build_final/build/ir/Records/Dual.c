// Lean compiler output
// Module: Records.Dual
// Imports: public import Init public meta import Init public import Records.Parity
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
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lp_IntegerBounds_Bounds_fall(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* l_Int_pow(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_List_range(lean_object*);
lean_object* lp_IntegerBounds_Bounds_J(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_IntegerBounds_Bounds_K(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_IntegerBounds_Bounds_S___redArg(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lp_IntegerBounds_Bounds_num(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_IntegerBounds_Bounds_agree(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object lp_IntegerBounds_Bounds_idx___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_IntegerBounds_Bounds_idx___closed__0 = (const lean_object*)&lp_IntegerBounds_Bounds_idx___closed__0_value;
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_idx(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_idx___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_top(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_top___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_cut(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_cut___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_basis(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_basis___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_IntegerBounds_Bounds_bonus___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_IntegerBounds_Bounds_bonus___closed__0;
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_bonus(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_bonus___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_IntegerBounds_Bounds_floorVal___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_IntegerBounds_Bounds_floorVal___closed__0;
static lean_once_cell_t lp_IntegerBounds_Bounds_floorVal___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_IntegerBounds_Bounds_floorVal___closed__1;
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_floorVal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_floorVal___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_value___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_value___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_value(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_lower___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_lower___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_lower(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_IntegerBounds_List_all___at___00Bounds_valid_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_List_all___at___00Bounds_valid_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_IntegerBounds_Bounds_valid(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_valid___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_rep(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_rep___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_idx(lean_object* v_w_5_, lean_object* v_cs_6_, lean_object* v_i_7_, lean_object* v_j_8_){
_start:
{
lean_object* v___x_9_; uint8_t v___x_10_; 
v___x_9_ = lean_unsigned_to_nat(0u);
v___x_10_ = lean_nat_dec_eq(v_w_5_, v___x_9_);
if (v___x_10_ == 0)
{
lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_11_ = ((lean_object*)(lp_IntegerBounds_Bounds_idx___closed__0));
v___x_12_ = lp_IntegerBounds_Bounds_num(v_cs_6_, v_i_7_, v_j_8_, v___x_11_);
return v___x_12_;
}
else
{
lean_object* v___x_13_; 
v___x_13_ = lp_IntegerBounds_Bounds_agree(v_cs_6_, v_i_7_, v_j_8_);
return v___x_13_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_idx___boxed(lean_object* v_w_14_, lean_object* v_cs_15_, lean_object* v_i_16_, lean_object* v_j_17_){
_start:
{
lean_object* v_res_18_; 
v_res_18_ = lp_IntegerBounds_Bounds_idx(v_w_14_, v_cs_15_, v_i_16_, v_j_17_);
lean_dec(v_w_14_);
return v_res_18_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_top(lean_object* v_n_19_, lean_object* v_w_20_){
_start:
{
lean_object* v___x_21_; uint8_t v___x_22_; 
v___x_21_ = lean_unsigned_to_nat(0u);
v___x_22_ = lean_nat_dec_eq(v_w_20_, v___x_21_);
if (v___x_22_ == 0)
{
lean_inc(v_w_20_);
return v_w_20_;
}
else
{
lean_inc(v_n_19_);
return v_n_19_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_top___boxed(lean_object* v_n_23_, lean_object* v_w_24_){
_start:
{
lean_object* v_res_25_; 
v_res_25_ = lp_IntegerBounds_Bounds_top(v_n_23_, v_w_24_);
lean_dec(v_w_24_);
lean_dec(v_n_23_);
return v_res_25_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_cut(lean_object* v_n_26_, lean_object* v_d_27_, lean_object* v_w_28_){
_start:
{
lean_object* v___x_29_; uint8_t v___x_30_; 
v___x_29_ = lean_unsigned_to_nat(0u);
v___x_30_ = lean_nat_dec_eq(v_w_28_, v___x_29_);
if (v___x_30_ == 0)
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; 
v___x_31_ = lean_unsigned_to_nat(2u);
v___x_32_ = lean_nat_mul(v___x_31_, v_w_28_);
v___x_33_ = lean_nat_sub(v___x_32_, v_d_27_);
lean_dec(v___x_32_);
v___x_34_ = lean_unsigned_to_nat(1u);
v___x_35_ = lean_nat_shiftr(v___x_33_, v___x_34_);
lean_dec(v___x_33_);
return v___x_35_;
}
else
{
lean_object* v___x_36_; 
v___x_36_ = lean_nat_sub(v_n_26_, v_d_27_);
return v___x_36_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_cut___boxed(lean_object* v_n_37_, lean_object* v_d_38_, lean_object* v_w_39_){
_start:
{
lean_object* v_res_40_; 
v_res_40_ = lp_IntegerBounds_Bounds_cut(v_n_37_, v_d_38_, v_w_39_);
lean_dec(v_w_39_);
lean_dec(v_d_38_);
lean_dec(v_n_37_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_basis(lean_object* v_q_41_, lean_object* v_n_42_, lean_object* v_w_43_, lean_object* v_k_44_, lean_object* v_x_45_){
_start:
{
lean_object* v___x_46_; uint8_t v___x_47_; 
v___x_46_ = lean_unsigned_to_nat(0u);
v___x_47_ = lean_nat_dec_eq(v_w_43_, v___x_46_);
if (v___x_47_ == 0)
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
lean_dec(v_q_41_);
v___x_48_ = lean_nat_add(v_n_42_, v_x_45_);
v___x_49_ = lean_unsigned_to_nat(2u);
v___x_50_ = lean_nat_mul(v___x_49_, v_w_43_);
v___x_51_ = lean_nat_sub(v___x_48_, v___x_50_);
lean_dec(v___x_50_);
lean_dec(v___x_48_);
v___x_52_ = lean_nat_sub(v_w_43_, v_x_45_);
lean_inc(v___x_52_);
v___x_53_ = lp_IntegerBounds_Bounds_J(v_k_44_, v_x_45_, v___x_51_, v___x_52_, v___x_52_);
return v___x_53_;
}
else
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = lean_nat_sub(v_n_42_, v_x_45_);
v___x_55_ = lp_IntegerBounds_Bounds_K(v_q_41_, v_k_44_, v_x_45_, v___x_54_);
return v___x_55_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_basis___boxed(lean_object* v_q_56_, lean_object* v_n_57_, lean_object* v_w_58_, lean_object* v_k_59_, lean_object* v_x_60_){
_start:
{
lean_object* v_res_61_; 
v_res_61_ = lp_IntegerBounds_Bounds_basis(v_q_56_, v_n_57_, v_w_58_, v_k_59_, v_x_60_);
lean_dec(v_k_59_);
lean_dec(v_w_58_);
lean_dec(v_n_57_);
return v_res_61_;
}
}
static lean_object* _init_lp_IntegerBounds_Bounds_bonus___closed__0(void){
_start:
{
lean_object* v___x_62_; lean_object* v___x_63_; 
v___x_62_ = lean_unsigned_to_nat(0u);
v___x_63_ = lean_nat_to_int(v___x_62_);
return v___x_63_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_bonus(lean_object* v_q_64_, lean_object* v_n_65_, lean_object* v_w_66_, lean_object* v_m_67_, lean_object* v_k_68_){
_start:
{
lean_object* v___x_71_; uint8_t v___x_72_; 
v___x_71_ = lean_unsigned_to_nat(2u);
v___x_72_ = lean_nat_dec_eq(v_q_64_, v___x_71_);
if (v___x_72_ == 0)
{
lean_dec(v_n_65_);
goto v___jp_69_;
}
else
{
lean_object* v___x_73_; uint8_t v___x_74_; 
v___x_73_ = lean_unsigned_to_nat(0u);
v___x_74_ = lean_nat_dec_eq(v_w_66_, v___x_73_);
if (v___x_74_ == 0)
{
lean_dec(v_n_65_);
goto v___jp_69_;
}
else
{
lean_object* v___x_75_; lean_object* v___x_76_; uint8_t v___x_77_; 
v___x_75_ = lean_nat_mod(v_m_67_, v___x_71_);
v___x_76_ = lean_unsigned_to_nat(1u);
v___x_77_ = lean_nat_dec_eq(v___x_75_, v___x_76_);
lean_dec(v___x_75_);
if (v___x_77_ == 0)
{
lean_dec(v_n_65_);
goto v___jp_69_;
}
else
{
lean_object* v___x_78_; 
v___x_78_ = lp_IntegerBounds_Bounds_fall(v_n_65_, v_k_68_);
return v___x_78_;
}
}
}
v___jp_69_:
{
lean_object* v___x_70_; 
v___x_70_ = lean_obj_once(&lp_IntegerBounds_Bounds_bonus___closed__0, &lp_IntegerBounds_Bounds_bonus___closed__0_once, _init_lp_IntegerBounds_Bounds_bonus___closed__0);
return v___x_70_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_bonus___boxed(lean_object* v_q_79_, lean_object* v_n_80_, lean_object* v_w_81_, lean_object* v_m_82_, lean_object* v_k_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = lp_IntegerBounds_Bounds_bonus(v_q_79_, v_n_80_, v_w_81_, v_m_82_, v_k_83_);
lean_dec(v_k_83_);
lean_dec(v_m_82_);
lean_dec(v_w_81_);
lean_dec(v_q_79_);
return v_res_84_;
}
}
static lean_object* _init_lp_IntegerBounds_Bounds_floorVal___closed__0(void){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; 
v___x_85_ = lean_unsigned_to_nat(2u);
v___x_86_ = lean_nat_to_int(v___x_85_);
return v___x_86_;
}
}
static lean_object* _init_lp_IntegerBounds_Bounds_floorVal___closed__1(void){
_start:
{
lean_object* v___x_87_; lean_object* v___x_88_; 
v___x_87_ = lean_unsigned_to_nat(1u);
v___x_88_ = lean_nat_to_int(v___x_87_);
return v___x_88_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_floorVal(lean_object* v_q_89_, lean_object* v_n_90_, lean_object* v_w_91_, lean_object* v_m_92_, lean_object* v_r_93_, lean_object* v_t_94_){
_start:
{
lean_object* v___x_95_; uint8_t v___x_96_; 
v___x_95_ = lean_unsigned_to_nat(0u);
v___x_96_ = lean_nat_dec_eq(v_w_91_, v___x_95_);
if (v___x_96_ == 0)
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; 
lean_dec(v_q_89_);
v___x_97_ = lean_obj_once(&lp_IntegerBounds_Bounds_floorVal___closed__0, &lp_IntegerBounds_Bounds_floorVal___closed__0_once, _init_lp_IntegerBounds_Bounds_floorVal___closed__0);
v___x_98_ = lean_int_mul(v___x_97_, v_t_94_);
v___x_99_ = lean_obj_once(&lp_IntegerBounds_Bounds_floorVal___closed__1, &lp_IntegerBounds_Bounds_floorVal___closed__1_once, _init_lp_IntegerBounds_Bounds_floorVal___closed__1);
v___x_100_ = lean_int_add(v___x_98_, v___x_99_);
lean_dec(v___x_98_);
v___x_101_ = lean_nat_to_int(v_m_92_);
v___x_102_ = lp_IntegerBounds_Bounds_fall(v_w_91_, v_r_93_);
v___x_103_ = lean_int_mul(v___x_101_, v___x_102_);
lean_dec(v___x_102_);
lean_dec(v___x_101_);
v___x_104_ = lean_int_mul(v___x_100_, v___x_103_);
lean_dec(v___x_103_);
lean_dec(v___x_100_);
v___x_105_ = lp_IntegerBounds_Bounds_fall(v_n_90_, v_r_93_);
v___x_106_ = lean_int_mul(v___x_105_, v_t_94_);
lean_dec(v___x_105_);
v___x_107_ = lean_int_add(v_t_94_, v___x_99_);
v___x_108_ = lean_int_mul(v___x_106_, v___x_107_);
lean_dec(v___x_107_);
lean_dec(v___x_106_);
v___x_109_ = lean_int_sub(v___x_104_, v___x_108_);
lean_dec(v___x_108_);
lean_dec(v___x_104_);
return v___x_109_;
}
else
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
lean_dec(v_w_91_);
v___x_110_ = lp_IntegerBounds_Bounds_fall(v_n_90_, v_r_93_);
v___x_111_ = lean_obj_once(&lp_IntegerBounds_Bounds_floorVal___closed__0, &lp_IntegerBounds_Bounds_floorVal___closed__0_once, _init_lp_IntegerBounds_Bounds_floorVal___closed__0);
v___x_112_ = lean_int_mul(v___x_111_, v_t_94_);
v___x_113_ = lean_obj_once(&lp_IntegerBounds_Bounds_floorVal___closed__1, &lp_IntegerBounds_Bounds_floorVal___closed__1_once, _init_lp_IntegerBounds_Bounds_floorVal___closed__1);
v___x_114_ = lean_int_add(v___x_112_, v___x_113_);
lean_dec(v___x_112_);
v___x_115_ = lean_nat_to_int(v_m_92_);
v___x_116_ = lean_int_mul(v___x_114_, v___x_115_);
lean_dec(v___x_115_);
lean_dec(v___x_114_);
v___x_117_ = lean_nat_to_int(v_q_89_);
v___x_118_ = l_Int_pow(v___x_117_, v_r_93_);
lean_dec(v___x_117_);
v___x_119_ = lean_int_mul(v___x_118_, v_t_94_);
lean_dec(v___x_118_);
v___x_120_ = lean_int_add(v_t_94_, v___x_113_);
v___x_121_ = lean_int_mul(v___x_119_, v___x_120_);
lean_dec(v___x_120_);
lean_dec(v___x_119_);
v___x_122_ = lean_int_sub(v___x_116_, v___x_121_);
lean_dec(v___x_121_);
lean_dec(v___x_116_);
v___x_123_ = lean_int_mul(v___x_110_, v___x_122_);
lean_dec(v___x_122_);
lean_dec(v___x_110_);
return v___x_123_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_floorVal___boxed(lean_object* v_q_124_, lean_object* v_n_125_, lean_object* v_w_126_, lean_object* v_m_127_, lean_object* v_r_128_, lean_object* v_t_129_){
_start:
{
lean_object* v_res_130_; 
v_res_130_ = lp_IntegerBounds_Bounds_floorVal(v_q_124_, v_n_125_, v_w_126_, v_m_127_, v_r_128_, v_t_129_);
lean_dec(v_t_129_);
lean_dec(v_r_128_);
return v_res_130_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_value___lam__0(lean_object* v_q_131_, lean_object* v_n_132_, lean_object* v_w_133_, lean_object* v_x_134_, lean_object* v_p_135_){
_start:
{
lean_object* v_fst_136_; lean_object* v_snd_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; 
v_fst_136_ = lean_ctor_get(v_p_135_, 0);
lean_inc(v_fst_136_);
v_snd_137_ = lean_ctor_get(v_p_135_, 1);
lean_inc(v_snd_137_);
lean_dec_ref(v_p_135_);
v___x_138_ = lean_nat_to_int(v_snd_137_);
v___x_139_ = lp_IntegerBounds_Bounds_basis(v_q_131_, v_n_132_, v_w_133_, v_fst_136_, v_x_134_);
lean_dec(v_fst_136_);
v___x_140_ = lean_int_mul(v___x_138_, v___x_139_);
lean_dec(v___x_139_);
lean_dec(v___x_138_);
return v___x_140_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_value___lam__0___boxed(lean_object* v_q_141_, lean_object* v_n_142_, lean_object* v_w_143_, lean_object* v_x_144_, lean_object* v_p_145_){
_start:
{
lean_object* v_res_146_; 
v_res_146_ = lp_IntegerBounds_Bounds_value___lam__0(v_q_141_, v_n_142_, v_w_143_, v_x_144_, v_p_145_);
lean_dec(v_w_143_);
lean_dec(v_n_142_);
return v_res_146_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_value(lean_object* v_q_147_, lean_object* v_n_148_, lean_object* v_w_149_, lean_object* v_D_150_, lean_object* v_x_151_){
_start:
{
lean_object* v_r_152_; lean_object* v_c_153_; lean_object* v_terms_154_; lean_object* v___f_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; 
v_r_152_ = lean_ctor_get(v_D_150_, 0);
lean_inc(v_r_152_);
v_c_153_ = lean_ctor_get(v_D_150_, 2);
lean_inc(v_c_153_);
v_terms_154_ = lean_ctor_get(v_D_150_, 3);
lean_inc(v_terms_154_);
lean_dec_ref(v_D_150_);
lean_inc(v_x_151_);
v___f_155_ = lean_alloc_closure((void*)(lp_IntegerBounds_Bounds_value___lam__0___boxed), 5, 4);
lean_closure_set(v___f_155_, 0, v_q_147_);
lean_closure_set(v___f_155_, 1, v_n_148_);
lean_closure_set(v___f_155_, 2, v_w_149_);
lean_closure_set(v___f_155_, 3, v_x_151_);
v___x_156_ = lean_nat_to_int(v_c_153_);
v___x_157_ = lp_IntegerBounds_Bounds_fall(v_x_151_, v_r_152_);
lean_dec(v_r_152_);
v___x_158_ = lean_int_mul(v___x_156_, v___x_157_);
lean_dec(v___x_157_);
lean_dec(v___x_156_);
v___x_159_ = lp_IntegerBounds_Bounds_S___redArg(v_terms_154_, v___f_155_);
v___x_160_ = lean_int_add(v___x_158_, v___x_159_);
lean_dec(v___x_159_);
lean_dec(v___x_158_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_lower___lam__0(lean_object* v_q_161_, lean_object* v_n_162_, lean_object* v_w_163_, lean_object* v_m_164_, lean_object* v_p_165_){
_start:
{
lean_object* v_fst_166_; lean_object* v_snd_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; 
v_fst_166_ = lean_ctor_get(v_p_165_, 0);
lean_inc(v_fst_166_);
v_snd_167_ = lean_ctor_get(v_p_165_, 1);
lean_inc(v_snd_167_);
lean_dec_ref(v_p_165_);
v___x_168_ = lean_nat_to_int(v_snd_167_);
v___x_169_ = lp_IntegerBounds_Bounds_bonus(v_q_161_, v_n_162_, v_w_163_, v_m_164_, v_fst_166_);
lean_dec(v_fst_166_);
v___x_170_ = lean_int_mul(v___x_168_, v___x_169_);
lean_dec(v___x_169_);
lean_dec(v___x_168_);
return v___x_170_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_lower___lam__0___boxed(lean_object* v_q_171_, lean_object* v_n_172_, lean_object* v_w_173_, lean_object* v_m_174_, lean_object* v_p_175_){
_start:
{
lean_object* v_res_176_; 
v_res_176_ = lp_IntegerBounds_Bounds_lower___lam__0(v_q_171_, v_n_172_, v_w_173_, v_m_174_, v_p_175_);
lean_dec(v_m_174_);
lean_dec(v_w_173_);
lean_dec(v_q_171_);
return v_res_176_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_lower(lean_object* v_q_177_, lean_object* v_n_178_, lean_object* v_w_179_, lean_object* v_m_180_, lean_object* v_D_181_){
_start:
{
lean_object* v_r_182_; lean_object* v_t_183_; lean_object* v_c_184_; lean_object* v_terms_185_; lean_object* v___f_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; 
v_r_182_ = lean_ctor_get(v_D_181_, 0);
lean_inc(v_r_182_);
v_t_183_ = lean_ctor_get(v_D_181_, 1);
lean_inc(v_t_183_);
v_c_184_ = lean_ctor_get(v_D_181_, 2);
lean_inc(v_c_184_);
v_terms_185_ = lean_ctor_get(v_D_181_, 3);
lean_inc(v_terms_185_);
lean_dec_ref(v_D_181_);
lean_inc(v_m_180_);
lean_inc(v_w_179_);
lean_inc(v_n_178_);
lean_inc(v_q_177_);
v___f_186_ = lean_alloc_closure((void*)(lp_IntegerBounds_Bounds_lower___lam__0___boxed), 5, 4);
lean_closure_set(v___f_186_, 0, v_q_177_);
lean_closure_set(v___f_186_, 1, v_n_178_);
lean_closure_set(v___f_186_, 2, v_w_179_);
lean_closure_set(v___f_186_, 3, v_m_180_);
v___x_187_ = lean_nat_to_int(v_c_184_);
v___x_188_ = lean_nat_to_int(v_t_183_);
v___x_189_ = lp_IntegerBounds_Bounds_floorVal(v_q_177_, v_n_178_, v_w_179_, v_m_180_, v_r_182_, v___x_188_);
lean_dec(v___x_188_);
lean_dec(v_r_182_);
v___x_190_ = lean_int_mul(v___x_187_, v___x_189_);
lean_dec(v___x_189_);
lean_dec(v___x_187_);
v___x_191_ = lp_IntegerBounds_Bounds_S___redArg(v_terms_185_, v___f_186_);
v___x_192_ = lean_int_add(v___x_190_, v___x_191_);
lean_dec(v___x_191_);
lean_dec(v___x_190_);
return v___x_192_;
}
}
LEAN_EXPORT uint8_t lp_IntegerBounds_List_all___at___00Bounds_valid_spec__0(lean_object* v_q_193_, lean_object* v_n_194_, lean_object* v_w_195_, lean_object* v_D_196_, lean_object* v_x_197_){
_start:
{
if (lean_obj_tag(v_x_197_) == 0)
{
uint8_t v___x_198_; 
lean_dec_ref(v_D_196_);
lean_dec(v_w_195_);
lean_dec(v_n_194_);
lean_dec(v_q_193_);
v___x_198_ = 1;
return v___x_198_;
}
else
{
lean_object* v_head_199_; lean_object* v_tail_200_; lean_object* v_limit_201_; lean_object* v___x_202_; uint8_t v___x_203_; 
v_head_199_ = lean_ctor_get(v_x_197_, 0);
lean_inc(v_head_199_);
v_tail_200_ = lean_ctor_get(v_x_197_, 1);
lean_inc(v_tail_200_);
lean_dec_ref_known(v_x_197_, 2);
v_limit_201_ = lean_ctor_get(v_D_196_, 4);
lean_inc_ref(v_D_196_);
lean_inc(v_w_195_);
lean_inc(v_n_194_);
lean_inc(v_q_193_);
v___x_202_ = lp_IntegerBounds_Bounds_value(v_q_193_, v_n_194_, v_w_195_, v_D_196_, v_head_199_);
v___x_203_ = lean_int_dec_le(v___x_202_, v_limit_201_);
lean_dec(v___x_202_);
if (v___x_203_ == 0)
{
lean_dec(v_tail_200_);
lean_dec_ref(v_D_196_);
lean_dec(v_w_195_);
lean_dec(v_n_194_);
lean_dec(v_q_193_);
return v___x_203_;
}
else
{
v_x_197_ = v_tail_200_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_List_all___at___00Bounds_valid_spec__0___boxed(lean_object* v_q_205_, lean_object* v_n_206_, lean_object* v_w_207_, lean_object* v_D_208_, lean_object* v_x_209_){
_start:
{
uint8_t v_res_210_; lean_object* v_r_211_; 
v_res_210_ = lp_IntegerBounds_List_all___at___00Bounds_valid_spec__0(v_q_205_, v_n_206_, v_w_207_, v_D_208_, v_x_209_);
v_r_211_ = lean_box(v_res_210_);
return v_r_211_;
}
}
LEAN_EXPORT uint8_t lp_IntegerBounds_Bounds_valid(lean_object* v_q_212_, lean_object* v_n_213_, lean_object* v_d_214_, lean_object* v_w_215_, lean_object* v_b_216_, lean_object* v_D_217_){
_start:
{
lean_object* v___x_236_; uint8_t v___x_237_; 
v___x_236_ = lean_unsigned_to_nat(0u);
v___x_237_ = lean_nat_dec_lt(v___x_236_, v_q_212_);
if (v___x_237_ == 0)
{
lean_dec_ref(v_D_217_);
lean_dec(v_b_216_);
lean_dec(v_w_215_);
lean_dec(v_n_213_);
lean_dec(v_q_212_);
return v___x_237_;
}
else
{
uint8_t v___x_238_; 
v___x_238_ = lean_nat_dec_eq(v_w_215_, v___x_236_);
if (v___x_238_ == 0)
{
lean_object* v___x_239_; uint8_t v___x_240_; 
v___x_239_ = lean_unsigned_to_nat(2u);
v___x_240_ = lean_nat_dec_eq(v_q_212_, v___x_239_);
if (v___x_240_ == 0)
{
lean_dec_ref(v_D_217_);
lean_dec(v_b_216_);
lean_dec(v_w_215_);
lean_dec(v_n_213_);
lean_dec(v_q_212_);
return v___x_240_;
}
else
{
goto v___jp_218_;
}
}
else
{
goto v___jp_218_;
}
}
v___jp_218_:
{
lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; uint8_t v___x_223_; 
v___x_219_ = lp_IntegerBounds_Bounds_cut(v_n_213_, v_d_214_, v_w_215_);
v___x_220_ = lean_unsigned_to_nat(1u);
v___x_221_ = lean_nat_add(v___x_219_, v___x_220_);
lean_dec(v___x_219_);
v___x_222_ = l_List_range(v___x_221_);
lean_inc_ref(v_D_217_);
lean_inc(v_w_215_);
lean_inc(v_n_213_);
lean_inc(v_q_212_);
v___x_223_ = lp_IntegerBounds_List_all___at___00Bounds_valid_spec__0(v_q_212_, v_n_213_, v_w_215_, v_D_217_, v___x_222_);
if (v___x_223_ == 0)
{
lean_dec_ref(v_D_217_);
lean_dec(v_b_216_);
lean_dec(v_w_215_);
lean_dec(v_n_213_);
lean_dec(v_q_212_);
return v___x_223_;
}
else
{
lean_object* v_limit_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; uint8_t v___x_235_; 
v_limit_224_ = lean_ctor_get(v_D_217_, 4);
v___x_225_ = lp_IntegerBounds_Bounds_top(v_n_213_, v_w_215_);
lean_inc(v_b_216_);
v___x_226_ = lean_nat_to_int(v_b_216_);
v___x_227_ = lean_obj_once(&lp_IntegerBounds_Bounds_floorVal___closed__1, &lp_IntegerBounds_Bounds_floorVal___closed__1_once, _init_lp_IntegerBounds_Bounds_floorVal___closed__1);
v___x_228_ = lean_int_add(v___x_226_, v___x_227_);
lean_inc_ref(v_D_217_);
lean_inc(v_w_215_);
lean_inc(v_n_213_);
lean_inc(v_q_212_);
v___x_229_ = lp_IntegerBounds_Bounds_value(v_q_212_, v_n_213_, v_w_215_, v_D_217_, v___x_225_);
v___x_230_ = lean_int_mul(v___x_226_, v_limit_224_);
lean_dec(v___x_226_);
v___x_231_ = lean_int_add(v___x_229_, v___x_230_);
lean_dec(v___x_230_);
lean_dec(v___x_229_);
v___x_232_ = lean_int_mul(v___x_228_, v___x_231_);
lean_dec(v___x_231_);
lean_dec(v___x_228_);
v___x_233_ = lean_nat_add(v_b_216_, v___x_220_);
lean_dec(v_b_216_);
v___x_234_ = lp_IntegerBounds_Bounds_lower(v_q_212_, v_n_213_, v_w_215_, v___x_233_, v_D_217_);
v___x_235_ = lean_int_dec_lt(v___x_232_, v___x_234_);
lean_dec(v___x_234_);
lean_dec(v___x_232_);
return v___x_235_;
}
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_valid___boxed(lean_object* v_q_241_, lean_object* v_n_242_, lean_object* v_d_243_, lean_object* v_w_244_, lean_object* v_b_245_, lean_object* v_D_246_){
_start:
{
uint8_t v_res_247_; lean_object* v_r_248_; 
v_res_247_ = lp_IntegerBounds_Bounds_valid(v_q_241_, v_n_242_, v_d_243_, v_w_244_, v_b_245_, v_D_246_);
lean_dec(v_d_243_);
v_r_248_ = lean_box(v_res_247_);
return v_r_248_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_rep(lean_object* v_n_249_, lean_object* v_w_250_, lean_object* v_s_251_){
_start:
{
lean_object* v___x_252_; uint8_t v___x_253_; 
v___x_252_ = lean_unsigned_to_nat(1u);
v___x_253_ = lean_nat_dec_eq(v_s_251_, v___x_252_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; 
v___x_254_ = lean_nat_sub(v_n_249_, v_w_250_);
return v___x_254_;
}
else
{
lean_inc(v_w_250_);
return v_w_250_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_rep___boxed(lean_object* v_n_255_, lean_object* v_w_256_, lean_object* v_s_257_){
_start:
{
lean_object* v_res_258_; 
v_res_258_ = lp_IntegerBounds_Bounds_rep(v_n_255_, v_w_256_, v_s_257_);
lean_dec(v_s_257_);
lean_dec(v_w_256_);
lean_dec(v_n_255_);
return v_res_258_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_IntegerBounds_Records_Parity(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_IntegerBounds_Records_Dual(uint8_t builtin) {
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
res = initialize_IntegerBounds_Records_Parity(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

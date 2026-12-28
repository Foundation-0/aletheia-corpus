// Lean compiler output
// Module: Three
// Imports: public import Init public meta import Init public import K9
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
uint8_t lp_ramsey_Check_adj(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_ramsey_Check_vertices(lean_object*);
uint8_t lp_ramsey_Check_all(lean_object*, lean_object*);
lean_object* lp_ramsey_Check_keep(lean_object*, lean_object*);
uint8_t lp_ramsey_Check_short(lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Three_one(uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* lp_ramsey_Three_one___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Three_partition___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Three_partition___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Three_partition___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Three_partition___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Three_partition(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Three_partition___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Three_tiny(lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Three_tiny___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Three_pairTest___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Three_pairTest___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Three_pairTest___lam__1(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Three_pairTest___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Three_pairTest(lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* lp_ramsey_Three_pairTest___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Three_tripRow___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Three_tripRow___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Three_tripRow___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Three_tripRow___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Three_tripRow(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Three_tripRow___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Three_one(uint8_t v_x_1_, uint8_t v_y_2_, uint8_t v_z_3_){
_start:
{
if (v_x_1_ == 0)
{
goto v___jp_6_;
}
else
{
if (v_y_2_ == 0)
{
if (v_z_3_ == 0)
{
return v_x_1_;
}
else
{
goto v___jp_6_;
}
}
else
{
goto v___jp_6_;
}
}
v___jp_4_:
{
if (v_x_1_ == 0)
{
if (v_y_2_ == 0)
{
return v_z_3_;
}
else
{
return v_x_1_;
}
}
else
{
uint8_t v___x_5_; 
v___x_5_ = 0;
return v___x_5_;
}
}
v___jp_6_:
{
if (v_x_1_ == 0)
{
if (v_y_2_ == 0)
{
goto v___jp_4_;
}
else
{
if (v_z_3_ == 0)
{
return v_y_2_;
}
else
{
goto v___jp_4_;
}
}
}
else
{
goto v___jp_4_;
}
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Three_one___boxed(lean_object* v_x_7_, lean_object* v_y_8_, lean_object* v_z_9_){
_start:
{
uint8_t v_x_boxed_10_; uint8_t v_y_boxed_11_; uint8_t v_z_boxed_12_; uint8_t v_res_13_; lean_object* v_r_14_; 
v_x_boxed_10_ = lean_unbox(v_x_7_);
v_y_boxed_11_ = lean_unbox(v_y_8_);
v_z_boxed_12_ = lean_unbox(v_z_9_);
v_res_13_ = lp_ramsey_Three_one(v_x_boxed_10_, v_y_boxed_11_, v_z_boxed_12_);
v_r_14_ = lean_box(v_res_13_);
return v_r_14_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Three_partition___lam__0(lean_object* v_i_15_, lean_object* v_n_16_, lean_object* v_r_17_, lean_object* v_s_18_, lean_object* v_t_19_, lean_object* v_j_20_){
_start:
{
uint8_t v___x_21_; 
v___x_21_ = lean_nat_dec_eq(v_i_15_, v_j_20_);
if (v___x_21_ == 0)
{
uint8_t v___x_22_; uint8_t v___x_23_; uint8_t v___x_24_; uint8_t v___x_25_; 
v___x_22_ = lp_ramsey_Check_adj(v_n_16_, v_r_17_, v_i_15_, v_j_20_);
v___x_23_ = lp_ramsey_Check_adj(v_n_16_, v_s_18_, v_i_15_, v_j_20_);
v___x_24_ = lp_ramsey_Check_adj(v_n_16_, v_t_19_, v_i_15_, v_j_20_);
v___x_25_ = lp_ramsey_Three_one(v___x_22_, v___x_23_, v___x_24_);
return v___x_25_;
}
else
{
return v___x_21_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Three_partition___lam__0___boxed(lean_object* v_i_26_, lean_object* v_n_27_, lean_object* v_r_28_, lean_object* v_s_29_, lean_object* v_t_30_, lean_object* v_j_31_){
_start:
{
uint8_t v_res_32_; lean_object* v_r_33_; 
v_res_32_ = lp_ramsey_Three_partition___lam__0(v_i_26_, v_n_27_, v_r_28_, v_s_29_, v_t_30_, v_j_31_);
lean_dec(v_j_31_);
lean_dec(v_t_30_);
lean_dec(v_s_29_);
lean_dec(v_r_28_);
lean_dec(v_n_27_);
lean_dec(v_i_26_);
v_r_33_ = lean_box(v_res_32_);
return v_r_33_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Three_partition___lam__1(lean_object* v_n_34_, lean_object* v_r_35_, lean_object* v_s_36_, lean_object* v_t_37_, lean_object* v_i_38_){
_start:
{
lean_object* v___f_39_; lean_object* v___x_40_; uint8_t v___x_41_; 
lean_inc(v_n_34_);
v___f_39_ = lean_alloc_closure((void*)(lp_ramsey_Three_partition___lam__0___boxed), 6, 5);
lean_closure_set(v___f_39_, 0, v_i_38_);
lean_closure_set(v___f_39_, 1, v_n_34_);
lean_closure_set(v___f_39_, 2, v_r_35_);
lean_closure_set(v___f_39_, 3, v_s_36_);
lean_closure_set(v___f_39_, 4, v_t_37_);
v___x_40_ = lp_ramsey_Check_vertices(v_n_34_);
lean_dec(v_n_34_);
v___x_41_ = lp_ramsey_Check_all(v___f_39_, v___x_40_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_Three_partition___lam__1___boxed(lean_object* v_n_42_, lean_object* v_r_43_, lean_object* v_s_44_, lean_object* v_t_45_, lean_object* v_i_46_){
_start:
{
uint8_t v_res_47_; lean_object* v_r_48_; 
v_res_47_ = lp_ramsey_Three_partition___lam__1(v_n_42_, v_r_43_, v_s_44_, v_t_45_, v_i_46_);
v_r_48_ = lean_box(v_res_47_);
return v_r_48_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Three_partition(lean_object* v_n_49_, lean_object* v_r_50_, lean_object* v_s_51_, lean_object* v_t_52_){
_start:
{
lean_object* v___f_53_; lean_object* v___x_54_; uint8_t v___x_55_; 
lean_inc(v_n_49_);
v___f_53_ = lean_alloc_closure((void*)(lp_ramsey_Three_partition___lam__1___boxed), 5, 4);
lean_closure_set(v___f_53_, 0, v_n_49_);
lean_closure_set(v___f_53_, 1, v_r_50_);
lean_closure_set(v___f_53_, 2, v_s_51_);
lean_closure_set(v___f_53_, 3, v_t_52_);
v___x_54_ = lp_ramsey_Check_vertices(v_n_49_);
lean_dec(v_n_49_);
v___x_55_ = lp_ramsey_Check_all(v___f_53_, v___x_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_Three_partition___boxed(lean_object* v_n_56_, lean_object* v_r_57_, lean_object* v_s_58_, lean_object* v_t_59_){
_start:
{
uint8_t v_res_60_; lean_object* v_r_61_; 
v_res_60_ = lp_ramsey_Three_partition(v_n_56_, v_r_57_, v_s_58_, v_t_59_);
v_r_61_ = lean_box(v_res_60_);
return v_r_61_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Three_tiny(lean_object* v_x_62_){
_start:
{
if (lean_obj_tag(v_x_62_) == 0)
{
uint8_t v___x_63_; 
v___x_63_ = 1;
return v___x_63_;
}
else
{
lean_object* v_tail_64_; uint8_t v___x_65_; 
v_tail_64_ = lean_ctor_get(v_x_62_, 1);
v___x_65_ = lp_ramsey_Check_short(v_tail_64_);
return v___x_65_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Three_tiny___boxed(lean_object* v_x_66_){
_start:
{
uint8_t v_res_67_; lean_object* v_r_68_; 
v_res_67_ = lp_ramsey_Three_tiny(v_x_66_);
lean_dec(v_x_66_);
v_r_68_ = lean_box(v_res_67_);
return v_r_68_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Three_pairTest___lam__0(lean_object* v_i_69_, lean_object* v_g_70_, lean_object* v_n_71_, uint8_t v_twoTips_72_, lean_object* v_j_73_){
_start:
{
uint8_t v___x_74_; 
v___x_74_ = lean_nat_dec_eq(v_i_69_, v_j_73_);
if (v___x_74_ == 0)
{
lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; 
lean_inc_ref(v_g_70_);
v___x_75_ = lean_apply_1(v_g_70_, v_j_73_);
v___x_76_ = lean_apply_1(v_g_70_, v_i_69_);
v___x_77_ = lp_ramsey_Check_vertices(v_n_71_);
v___x_78_ = lp_ramsey_Check_keep(v___x_76_, v___x_77_);
v___x_79_ = lp_ramsey_Check_keep(v___x_75_, v___x_78_);
if (v_twoTips_72_ == 0)
{
uint8_t v___x_80_; 
v___x_80_ = lp_ramsey_Three_tiny(v___x_79_);
lean_dec(v___x_79_);
return v___x_80_;
}
else
{
uint8_t v___x_81_; 
v___x_81_ = lp_ramsey_Check_short(v___x_79_);
lean_dec(v___x_79_);
return v___x_81_;
}
}
else
{
lean_dec(v_j_73_);
lean_dec_ref(v_g_70_);
lean_dec(v_i_69_);
return v___x_74_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Three_pairTest___lam__0___boxed(lean_object* v_i_82_, lean_object* v_g_83_, lean_object* v_n_84_, lean_object* v_twoTips_85_, lean_object* v_j_86_){
_start:
{
uint8_t v_twoTips_boxed_87_; uint8_t v_res_88_; lean_object* v_r_89_; 
v_twoTips_boxed_87_ = lean_unbox(v_twoTips_85_);
v_res_88_ = lp_ramsey_Three_pairTest___lam__0(v_i_82_, v_g_83_, v_n_84_, v_twoTips_boxed_87_, v_j_86_);
lean_dec(v_n_84_);
v_r_89_ = lean_box(v_res_88_);
return v_r_89_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Three_pairTest___lam__1(lean_object* v_g_90_, lean_object* v_n_91_, uint8_t v_twoTips_92_, lean_object* v_i_93_){
_start:
{
lean_object* v___x_94_; lean_object* v___f_95_; lean_object* v___x_96_; uint8_t v___x_97_; 
v___x_94_ = lean_box(v_twoTips_92_);
lean_inc(v_n_91_);
v___f_95_ = lean_alloc_closure((void*)(lp_ramsey_Three_pairTest___lam__0___boxed), 5, 4);
lean_closure_set(v___f_95_, 0, v_i_93_);
lean_closure_set(v___f_95_, 1, v_g_90_);
lean_closure_set(v___f_95_, 2, v_n_91_);
lean_closure_set(v___f_95_, 3, v___x_94_);
v___x_96_ = lp_ramsey_Check_vertices(v_n_91_);
lean_dec(v_n_91_);
v___x_97_ = lp_ramsey_Check_all(v___f_95_, v___x_96_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_Three_pairTest___lam__1___boxed(lean_object* v_g_98_, lean_object* v_n_99_, lean_object* v_twoTips_100_, lean_object* v_i_101_){
_start:
{
uint8_t v_twoTips_boxed_102_; uint8_t v_res_103_; lean_object* v_r_104_; 
v_twoTips_boxed_102_ = lean_unbox(v_twoTips_100_);
v_res_103_ = lp_ramsey_Three_pairTest___lam__1(v_g_98_, v_n_99_, v_twoTips_boxed_102_, v_i_101_);
v_r_104_ = lean_box(v_res_103_);
return v_r_104_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Three_pairTest(lean_object* v_n_105_, lean_object* v_g_106_, uint8_t v_twoTips_107_){
_start:
{
lean_object* v___x_108_; lean_object* v___f_109_; lean_object* v___x_110_; uint8_t v___x_111_; 
v___x_108_ = lean_box(v_twoTips_107_);
lean_inc(v_n_105_);
v___f_109_ = lean_alloc_closure((void*)(lp_ramsey_Three_pairTest___lam__1___boxed), 4, 3);
lean_closure_set(v___f_109_, 0, v_g_106_);
lean_closure_set(v___f_109_, 1, v_n_105_);
lean_closure_set(v___f_109_, 2, v___x_108_);
v___x_110_ = lp_ramsey_Check_vertices(v_n_105_);
lean_dec(v_n_105_);
v___x_111_ = lp_ramsey_Check_all(v___f_109_, v___x_110_);
return v___x_111_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_Three_pairTest___boxed(lean_object* v_n_112_, lean_object* v_g_113_, lean_object* v_twoTips_114_){
_start:
{
uint8_t v_twoTips_boxed_115_; uint8_t v_res_116_; lean_object* v_r_117_; 
v_twoTips_boxed_115_ = lean_unbox(v_twoTips_114_);
v_res_116_ = lp_ramsey_Three_pairTest(v_n_112_, v_g_113_, v_twoTips_boxed_115_);
v_r_117_ = lean_box(v_res_116_);
return v_r_117_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Three_tripRow___lam__0(lean_object* v_i_118_, lean_object* v_j_119_, lean_object* v_g_120_, lean_object* v_n_121_, lean_object* v_k_122_){
_start:
{
uint8_t v___x_123_; 
v___x_123_ = lean_nat_dec_eq(v_i_118_, v_k_122_);
if (v___x_123_ == 0)
{
uint8_t v___x_124_; 
v___x_124_ = lean_nat_dec_eq(v_j_119_, v_k_122_);
if (v___x_124_ == 0)
{
lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; uint8_t v___x_132_; 
lean_inc_ref_n(v_g_120_, 2);
v___x_125_ = lean_apply_1(v_g_120_, v_k_122_);
v___x_126_ = lean_apply_1(v_g_120_, v_j_119_);
v___x_127_ = lean_apply_1(v_g_120_, v_i_118_);
v___x_128_ = lp_ramsey_Check_vertices(v_n_121_);
v___x_129_ = lp_ramsey_Check_keep(v___x_127_, v___x_128_);
v___x_130_ = lp_ramsey_Check_keep(v___x_126_, v___x_129_);
v___x_131_ = lp_ramsey_Check_keep(v___x_125_, v___x_130_);
v___x_132_ = lp_ramsey_Three_tiny(v___x_131_);
lean_dec(v___x_131_);
return v___x_132_;
}
else
{
lean_dec(v_k_122_);
lean_dec_ref(v_g_120_);
lean_dec(v_j_119_);
lean_dec(v_i_118_);
return v___x_124_;
}
}
else
{
lean_dec(v_k_122_);
lean_dec_ref(v_g_120_);
lean_dec(v_j_119_);
lean_dec(v_i_118_);
return v___x_123_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Three_tripRow___lam__0___boxed(lean_object* v_i_133_, lean_object* v_j_134_, lean_object* v_g_135_, lean_object* v_n_136_, lean_object* v_k_137_){
_start:
{
uint8_t v_res_138_; lean_object* v_r_139_; 
v_res_138_ = lp_ramsey_Three_tripRow___lam__0(v_i_133_, v_j_134_, v_g_135_, v_n_136_, v_k_137_);
lean_dec(v_n_136_);
v_r_139_ = lean_box(v_res_138_);
return v_r_139_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Three_tripRow___lam__1(lean_object* v_i_140_, lean_object* v_g_141_, lean_object* v_n_142_, lean_object* v_j_143_){
_start:
{
uint8_t v___x_144_; 
v___x_144_ = lean_nat_dec_eq(v_i_140_, v_j_143_);
if (v___x_144_ == 0)
{
lean_object* v___f_145_; lean_object* v___x_146_; uint8_t v___x_147_; 
lean_inc(v_n_142_);
v___f_145_ = lean_alloc_closure((void*)(lp_ramsey_Three_tripRow___lam__0___boxed), 5, 4);
lean_closure_set(v___f_145_, 0, v_i_140_);
lean_closure_set(v___f_145_, 1, v_j_143_);
lean_closure_set(v___f_145_, 2, v_g_141_);
lean_closure_set(v___f_145_, 3, v_n_142_);
v___x_146_ = lp_ramsey_Check_vertices(v_n_142_);
lean_dec(v_n_142_);
v___x_147_ = lp_ramsey_Check_all(v___f_145_, v___x_146_);
return v___x_147_;
}
else
{
lean_dec(v_j_143_);
lean_dec(v_n_142_);
lean_dec_ref(v_g_141_);
lean_dec(v_i_140_);
return v___x_144_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Three_tripRow___lam__1___boxed(lean_object* v_i_148_, lean_object* v_g_149_, lean_object* v_n_150_, lean_object* v_j_151_){
_start:
{
uint8_t v_res_152_; lean_object* v_r_153_; 
v_res_152_ = lp_ramsey_Three_tripRow___lam__1(v_i_148_, v_g_149_, v_n_150_, v_j_151_);
v_r_153_ = lean_box(v_res_152_);
return v_r_153_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Three_tripRow(lean_object* v_n_154_, lean_object* v_g_155_, lean_object* v_i_156_){
_start:
{
lean_object* v___f_157_; lean_object* v___x_158_; uint8_t v___x_159_; 
lean_inc(v_n_154_);
v___f_157_ = lean_alloc_closure((void*)(lp_ramsey_Three_tripRow___lam__1___boxed), 4, 3);
lean_closure_set(v___f_157_, 0, v_i_156_);
lean_closure_set(v___f_157_, 1, v_g_155_);
lean_closure_set(v___f_157_, 2, v_n_154_);
v___x_158_ = lp_ramsey_Check_vertices(v_n_154_);
lean_dec(v_n_154_);
v___x_159_ = lp_ramsey_Check_all(v___f_157_, v___x_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_Three_tripRow___boxed(lean_object* v_n_160_, lean_object* v_g_161_, lean_object* v_i_162_){
_start:
{
uint8_t v_res_163_; lean_object* v_r_164_; 
v_res_163_ = lp_ramsey_Three_tripRow(v_n_160_, v_g_161_, v_i_162_);
v_r_164_ = lean_box(v_res_163_);
return v_r_164_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_ramsey_K9(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_ramsey_Three(uint8_t builtin) {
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
res = initialize_ramsey_K9(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

// Lean compiler output
// Module: Search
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_adj(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_adj___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_vertices(lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_vertices___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_keep(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_short(lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_short___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_sweep(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_sweep___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_all(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_all___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_skip___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_skip___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_skip(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_skip___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_search___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_search___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_search(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_search___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey___private_Search_0__Check_keep_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey___private_Search_0__Check_keep_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey___private_Search_0__Check_search_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey___private_Search_0__Check_search_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey___private_Search_0__Check_search_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey___private_Search_0__Check_search_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_nonedge(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_nonedge___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_reflected___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_reflected___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_reflected___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_reflected___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_reflected(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_reflected___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_row(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_row___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_batch(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_batch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_complement(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_Check_complement___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_Check_adj(lean_object* v_n_1_, lean_object* v_data_2_, lean_object* v_x_3_, lean_object* v_y_4_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; uint8_t v___x_11_; 
v___x_5_ = lean_nat_mul(v_x_3_, v_n_1_);
v___x_6_ = lean_nat_add(v___x_5_, v_y_4_);
lean_dec(v___x_5_);
v___x_7_ = lean_nat_shiftr(v_data_2_, v___x_6_);
lean_dec(v___x_6_);
v___x_8_ = lean_unsigned_to_nat(2u);
v___x_9_ = lean_nat_mod(v___x_7_, v___x_8_);
lean_dec(v___x_7_);
v___x_10_ = lean_unsigned_to_nat(1u);
v___x_11_ = lean_nat_dec_eq(v___x_9_, v___x_10_);
lean_dec(v___x_9_);
return v___x_11_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_adj___boxed(lean_object* v_n_12_, lean_object* v_data_13_, lean_object* v_x_14_, lean_object* v_y_15_){
_start:
{
uint8_t v_res_16_; lean_object* v_r_17_; 
v_res_16_ = lp_ramsey_Check_adj(v_n_12_, v_data_13_, v_x_14_, v_y_15_);
lean_dec(v_y_15_);
lean_dec(v_x_14_);
lean_dec(v_data_13_);
lean_dec(v_n_12_);
v_r_17_ = lean_box(v_res_16_);
return v_r_17_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_vertices(lean_object* v_x_18_){
_start:
{
lean_object* v_zero_19_; uint8_t v_isZero_20_; 
v_zero_19_ = lean_unsigned_to_nat(0u);
v_isZero_20_ = lean_nat_dec_eq(v_x_18_, v_zero_19_);
if (v_isZero_20_ == 1)
{
lean_object* v___x_21_; 
v___x_21_ = lean_box(0);
return v___x_21_;
}
else
{
lean_object* v_one_22_; lean_object* v_n_23_; lean_object* v___x_24_; lean_object* v___x_25_; 
v_one_22_ = lean_unsigned_to_nat(1u);
v_n_23_ = lean_nat_sub(v_x_18_, v_one_22_);
v___x_24_ = lp_ramsey_Check_vertices(v_n_23_);
v___x_25_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_25_, 0, v_n_23_);
lean_ctor_set(v___x_25_, 1, v___x_24_);
return v___x_25_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_vertices___boxed(lean_object* v_x_26_){
_start:
{
lean_object* v_res_27_; 
v_res_27_ = lp_ramsey_Check_vertices(v_x_26_);
lean_dec(v_x_26_);
return v_res_27_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_keep(lean_object* v_f_28_, lean_object* v_x_29_){
_start:
{
if (lean_obj_tag(v_x_29_) == 0)
{
lean_dec_ref(v_f_28_);
return v_x_29_;
}
else
{
lean_object* v_head_30_; lean_object* v_tail_31_; lean_object* v___x_33_; uint8_t v_isShared_34_; uint8_t v_isSharedCheck_42_; 
v_head_30_ = lean_ctor_get(v_x_29_, 0);
v_tail_31_ = lean_ctor_get(v_x_29_, 1);
v_isSharedCheck_42_ = !lean_is_exclusive(v_x_29_);
if (v_isSharedCheck_42_ == 0)
{
v___x_33_ = v_x_29_;
v_isShared_34_ = v_isSharedCheck_42_;
goto v_resetjp_32_;
}
else
{
lean_inc(v_tail_31_);
lean_inc(v_head_30_);
lean_dec(v_x_29_);
v___x_33_ = lean_box(0);
v_isShared_34_ = v_isSharedCheck_42_;
goto v_resetjp_32_;
}
v_resetjp_32_:
{
lean_object* v___x_35_; uint8_t v___x_36_; 
lean_inc_ref(v_f_28_);
lean_inc(v_head_30_);
v___x_35_ = lean_apply_1(v_f_28_, v_head_30_);
v___x_36_ = lean_unbox(v___x_35_);
if (v___x_36_ == 0)
{
lean_del_object(v___x_33_);
lean_dec(v_head_30_);
v_x_29_ = v_tail_31_;
goto _start;
}
else
{
lean_object* v___x_38_; lean_object* v___x_40_; 
v___x_38_ = lp_ramsey_Check_keep(v_f_28_, v_tail_31_);
if (v_isShared_34_ == 0)
{
lean_ctor_set(v___x_33_, 1, v___x_38_);
v___x_40_ = v___x_33_;
goto v_reusejp_39_;
}
else
{
lean_object* v_reuseFailAlloc_41_; 
v_reuseFailAlloc_41_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_41_, 0, v_head_30_);
lean_ctor_set(v_reuseFailAlloc_41_, 1, v___x_38_);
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
}
}
LEAN_EXPORT uint8_t lp_ramsey_Check_short(lean_object* v_x_43_){
_start:
{
if (lean_obj_tag(v_x_43_) == 0)
{
uint8_t v___x_44_; 
v___x_44_ = 1;
return v___x_44_;
}
else
{
lean_object* v_tail_45_; 
v_tail_45_ = lean_ctor_get(v_x_43_, 1);
if (lean_obj_tag(v_tail_45_) == 0)
{
uint8_t v___x_46_; 
v___x_46_ = 1;
return v___x_46_;
}
else
{
uint8_t v___x_47_; 
v___x_47_ = 0;
return v___x_47_;
}
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_short___boxed(lean_object* v_x_48_){
_start:
{
uint8_t v_res_49_; lean_object* v_r_50_; 
v_res_49_ = lp_ramsey_Check_short(v_x_48_);
lean_dec(v_x_48_);
v_r_50_ = lean_box(v_res_49_);
return v_r_50_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Check_sweep(lean_object* v_f_51_, lean_object* v_x_52_){
_start:
{
if (lean_obj_tag(v_x_52_) == 0)
{
uint8_t v___x_53_; 
lean_dec_ref(v_f_51_);
v___x_53_ = 1;
return v___x_53_;
}
else
{
lean_object* v_head_54_; lean_object* v_tail_55_; lean_object* v___x_56_; uint8_t v___x_57_; 
v_head_54_ = lean_ctor_get(v_x_52_, 0);
lean_inc(v_head_54_);
v_tail_55_ = lean_ctor_get(v_x_52_, 1);
lean_inc_n(v_tail_55_, 2);
lean_dec_ref_known(v_x_52_, 2);
lean_inc_ref(v_f_51_);
v___x_56_ = lean_apply_2(v_f_51_, v_head_54_, v_tail_55_);
v___x_57_ = lean_unbox(v___x_56_);
if (v___x_57_ == 0)
{
uint8_t v___x_58_; 
lean_dec(v_tail_55_);
lean_dec_ref(v_f_51_);
v___x_58_ = lean_unbox(v___x_56_);
return v___x_58_;
}
else
{
v_x_52_ = v_tail_55_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_sweep___boxed(lean_object* v_f_60_, lean_object* v_x_61_){
_start:
{
uint8_t v_res_62_; lean_object* v_r_63_; 
v_res_62_ = lp_ramsey_Check_sweep(v_f_60_, v_x_61_);
v_r_63_ = lean_box(v_res_62_);
return v_r_63_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Check_all(lean_object* v_f_64_, lean_object* v_x_65_){
_start:
{
if (lean_obj_tag(v_x_65_) == 0)
{
uint8_t v___x_66_; 
lean_dec_ref(v_f_64_);
v___x_66_ = 1;
return v___x_66_;
}
else
{
lean_object* v_head_67_; lean_object* v_tail_68_; lean_object* v___x_69_; uint8_t v___x_70_; 
v_head_67_ = lean_ctor_get(v_x_65_, 0);
lean_inc(v_head_67_);
v_tail_68_ = lean_ctor_get(v_x_65_, 1);
lean_inc(v_tail_68_);
lean_dec_ref_known(v_x_65_, 2);
lean_inc_ref(v_f_64_);
v___x_69_ = lean_apply_1(v_f_64_, v_head_67_);
v___x_70_ = lean_unbox(v___x_69_);
if (v___x_70_ == 0)
{
uint8_t v___x_71_; 
lean_dec(v_tail_68_);
lean_dec_ref(v_f_64_);
v___x_71_ = lean_unbox(v___x_69_);
return v___x_71_;
}
else
{
v_x_65_ = v_tail_68_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_all___boxed(lean_object* v_f_73_, lean_object* v_x_74_){
_start:
{
uint8_t v_res_75_; lean_object* v_r_76_; 
v_res_75_ = lp_ramsey_Check_all(v_f_73_, v_x_74_);
v_r_76_ = lean_box(v_res_75_);
return v_r_76_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Check_skip___lam__0(lean_object* v_cut_77_, lean_object* v_y_78_){
_start:
{
uint8_t v___x_79_; 
v___x_79_ = lean_nat_dec_lt(v_y_78_, v_cut_77_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_skip___lam__0___boxed(lean_object* v_cut_80_, lean_object* v_y_81_){
_start:
{
uint8_t v_res_82_; lean_object* v_r_83_; 
v_res_82_ = lp_ramsey_Check_skip___lam__0(v_cut_80_, v_y_81_);
lean_dec(v_y_81_);
lean_dec(v_cut_80_);
v_r_83_ = lean_box(v_res_82_);
return v_r_83_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Check_skip(lean_object* v_cut_84_, lean_object* v_d_85_, lean_object* v_xs_86_){
_start:
{
lean_object* v___x_87_; uint8_t v___x_88_; 
v___x_87_ = lean_unsigned_to_nat(0u);
v___x_88_ = lean_nat_dec_eq(v_cut_84_, v___x_87_);
if (v___x_88_ == 0)
{
lean_object* v___x_89_; uint8_t v___x_90_; 
v___x_89_ = lean_unsigned_to_nat(7u);
v___x_90_ = lean_nat_dec_le(v___x_89_, v_d_85_);
if (v___x_90_ == 0)
{
lean_dec(v_xs_86_);
lean_dec(v_cut_84_);
return v___x_90_;
}
else
{
lean_object* v___f_91_; uint8_t v___x_92_; 
v___f_91_ = lean_alloc_closure((void*)(lp_ramsey_Check_skip___lam__0___boxed), 2, 1);
lean_closure_set(v___f_91_, 0, v_cut_84_);
v___x_92_ = lp_ramsey_Check_all(v___f_91_, v_xs_86_);
return v___x_92_;
}
}
else
{
uint8_t v___x_93_; 
lean_dec(v_xs_86_);
lean_dec(v_cut_84_);
v___x_93_ = 0;
return v___x_93_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_skip___boxed(lean_object* v_cut_94_, lean_object* v_d_95_, lean_object* v_xs_96_){
_start:
{
uint8_t v_res_97_; lean_object* v_r_98_; 
v_res_97_ = lp_ramsey_Check_skip(v_cut_94_, v_d_95_, v_xs_96_);
lean_dec(v_d_95_);
v_r_98_ = lean_box(v_res_97_);
return v_r_98_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Check_search___lam__0(lean_object* v_n_99_, lean_object* v_cut_100_, lean_object* v_g_101_, uint8_t v_near_102_, lean_object* v_x_103_, lean_object* v_x_104_, lean_object* v_xs_105_){
_start:
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; uint8_t v___x_109_; 
v___x_106_ = lean_unsigned_to_nat(1u);
v___x_107_ = lean_nat_add(v_n_99_, v___x_106_);
lean_inc(v_xs_105_);
lean_inc(v_x_104_);
v___x_108_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_108_, 0, v_x_104_);
lean_ctor_set(v___x_108_, 1, v_xs_105_);
lean_inc(v_cut_100_);
v___x_109_ = lp_ramsey_Check_skip(v_cut_100_, v___x_107_, v___x_108_);
lean_dec(v___x_107_);
if (v___x_109_ == 0)
{
lean_object* v___x_110_; lean_object* v___x_111_; 
lean_inc_ref(v_g_101_);
v___x_110_ = lean_apply_1(v_g_101_, v_x_104_);
lean_inc_ref(v___x_110_);
v___x_111_ = lp_ramsey_Check_keep(v___x_110_, v_xs_105_);
if (v_near_102_ == 0)
{
lean_object* v___x_112_; uint8_t v___x_113_; 
lean_dec_ref(v___x_110_);
lean_dec(v_x_103_);
v___x_112_ = lean_box(0);
v___x_113_ = lp_ramsey_Check_search(v_g_101_, v_near_102_, v_cut_100_, v_n_99_, v___x_111_, v___x_112_);
return v___x_113_;
}
else
{
lean_object* v___x_114_; uint8_t v___x_115_; 
v___x_114_ = lp_ramsey_Check_keep(v___x_110_, v_x_103_);
v___x_115_ = lp_ramsey_Check_search(v_g_101_, v_near_102_, v_cut_100_, v_n_99_, v___x_111_, v___x_114_);
return v___x_115_;
}
}
else
{
lean_dec(v_xs_105_);
lean_dec(v_x_104_);
lean_dec(v_x_103_);
lean_dec_ref(v_g_101_);
lean_dec(v_cut_100_);
return v___x_109_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_search___lam__0___boxed(lean_object* v_n_116_, lean_object* v_cut_117_, lean_object* v_g_118_, lean_object* v_near_119_, lean_object* v_x_120_, lean_object* v_x_121_, lean_object* v_xs_122_){
_start:
{
uint8_t v_near_boxed_123_; uint8_t v_res_124_; lean_object* v_r_125_; 
v_near_boxed_123_ = lean_unbox(v_near_119_);
v_res_124_ = lp_ramsey_Check_search___lam__0(v_n_116_, v_cut_117_, v_g_118_, v_near_boxed_123_, v_x_120_, v_x_121_, v_xs_122_);
lean_dec(v_n_116_);
v_r_125_ = lean_box(v_res_124_);
return v_r_125_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Check_search(lean_object* v_g_126_, uint8_t v_near_127_, lean_object* v_cut_128_, lean_object* v_x_129_, lean_object* v_x_130_, lean_object* v_x_131_){
_start:
{
lean_object* v_zero_132_; uint8_t v_isZero_133_; 
v_zero_132_ = lean_unsigned_to_nat(0u);
v_isZero_133_ = lean_nat_dec_eq(v_x_129_, v_zero_132_);
if (v_isZero_133_ == 1)
{
lean_dec(v_x_130_);
lean_dec(v_cut_128_);
lean_dec_ref(v_g_126_);
if (v_near_127_ == 0)
{
lean_dec(v_x_131_);
return v_near_127_;
}
else
{
uint8_t v___x_134_; 
v___x_134_ = lp_ramsey_Check_short(v_x_131_);
lean_dec(v_x_131_);
return v___x_134_;
}
}
else
{
lean_object* v_one_135_; lean_object* v_n_136_; lean_object* v___x_137_; lean_object* v___f_138_; uint8_t v___x_139_; 
v_one_135_ = lean_unsigned_to_nat(1u);
v_n_136_ = lean_nat_sub(v_x_129_, v_one_135_);
v___x_137_ = lean_box(v_near_127_);
v___f_138_ = lean_alloc_closure((void*)(lp_ramsey_Check_search___lam__0___boxed), 7, 5);
lean_closure_set(v___f_138_, 0, v_n_136_);
lean_closure_set(v___f_138_, 1, v_cut_128_);
lean_closure_set(v___f_138_, 2, v_g_126_);
lean_closure_set(v___f_138_, 3, v___x_137_);
lean_closure_set(v___f_138_, 4, v_x_131_);
v___x_139_ = lp_ramsey_Check_sweep(v___f_138_, v_x_130_);
return v___x_139_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_search___boxed(lean_object* v_g_140_, lean_object* v_near_141_, lean_object* v_cut_142_, lean_object* v_x_143_, lean_object* v_x_144_, lean_object* v_x_145_){
_start:
{
uint8_t v_near_boxed_146_; uint8_t v_res_147_; lean_object* v_r_148_; 
v_near_boxed_146_ = lean_unbox(v_near_141_);
v_res_147_ = lp_ramsey_Check_search(v_g_140_, v_near_boxed_146_, v_cut_142_, v_x_143_, v_x_144_, v_x_145_);
lean_dec(v_x_143_);
v_r_148_ = lean_box(v_res_147_);
return v_r_148_;
}
}
LEAN_EXPORT lean_object* lp_ramsey___private_Search_0__Check_keep_match__1_splitter___redArg(lean_object* v_x_149_, lean_object* v_h__1_150_, lean_object* v_h__2_151_){
_start:
{
if (lean_obj_tag(v_x_149_) == 0)
{
lean_object* v___x_152_; lean_object* v___x_153_; 
lean_dec(v_h__2_151_);
v___x_152_ = lean_box(0);
v___x_153_ = lean_apply_1(v_h__1_150_, v___x_152_);
return v___x_153_;
}
else
{
lean_object* v_head_154_; lean_object* v_tail_155_; lean_object* v___x_156_; 
lean_dec(v_h__1_150_);
v_head_154_ = lean_ctor_get(v_x_149_, 0);
lean_inc(v_head_154_);
v_tail_155_ = lean_ctor_get(v_x_149_, 1);
lean_inc(v_tail_155_);
lean_dec_ref_known(v_x_149_, 2);
v___x_156_ = lean_apply_2(v_h__2_151_, v_head_154_, v_tail_155_);
return v___x_156_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey___private_Search_0__Check_keep_match__1_splitter(lean_object* v_motive_157_, lean_object* v_x_158_, lean_object* v_h__1_159_, lean_object* v_h__2_160_){
_start:
{
if (lean_obj_tag(v_x_158_) == 0)
{
lean_object* v___x_161_; lean_object* v___x_162_; 
lean_dec(v_h__2_160_);
v___x_161_ = lean_box(0);
v___x_162_ = lean_apply_1(v_h__1_159_, v___x_161_);
return v___x_162_;
}
else
{
lean_object* v_head_163_; lean_object* v_tail_164_; lean_object* v___x_165_; 
lean_dec(v_h__1_159_);
v_head_163_ = lean_ctor_get(v_x_158_, 0);
lean_inc(v_head_163_);
v_tail_164_ = lean_ctor_get(v_x_158_, 1);
lean_inc(v_tail_164_);
lean_dec_ref_known(v_x_158_, 2);
v___x_165_ = lean_apply_2(v_h__2_160_, v_head_163_, v_tail_164_);
return v___x_165_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey___private_Search_0__Check_search_match__1_splitter___redArg(lean_object* v_x_166_, lean_object* v_x_167_, lean_object* v_x_168_, lean_object* v_h__1_169_, lean_object* v_h__2_170_){
_start:
{
lean_object* v_zero_171_; uint8_t v_isZero_172_; 
v_zero_171_ = lean_unsigned_to_nat(0u);
v_isZero_172_ = lean_nat_dec_eq(v_x_166_, v_zero_171_);
if (v_isZero_172_ == 1)
{
lean_object* v___x_173_; 
lean_dec(v_h__2_170_);
v___x_173_ = lean_apply_2(v_h__1_169_, v_x_167_, v_x_168_);
return v___x_173_;
}
else
{
lean_object* v_one_174_; lean_object* v_n_175_; lean_object* v___x_176_; 
lean_dec(v_h__1_169_);
v_one_174_ = lean_unsigned_to_nat(1u);
v_n_175_ = lean_nat_sub(v_x_166_, v_one_174_);
v___x_176_ = lean_apply_3(v_h__2_170_, v_n_175_, v_x_167_, v_x_168_);
return v___x_176_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey___private_Search_0__Check_search_match__1_splitter___redArg___boxed(lean_object* v_x_177_, lean_object* v_x_178_, lean_object* v_x_179_, lean_object* v_h__1_180_, lean_object* v_h__2_181_){
_start:
{
lean_object* v_res_182_; 
v_res_182_ = lp_ramsey___private_Search_0__Check_search_match__1_splitter___redArg(v_x_177_, v_x_178_, v_x_179_, v_h__1_180_, v_h__2_181_);
lean_dec(v_x_177_);
return v_res_182_;
}
}
LEAN_EXPORT lean_object* lp_ramsey___private_Search_0__Check_search_match__1_splitter(lean_object* v_motive_183_, lean_object* v_x_184_, lean_object* v_x_185_, lean_object* v_x_186_, lean_object* v_h__1_187_, lean_object* v_h__2_188_){
_start:
{
lean_object* v_zero_189_; uint8_t v_isZero_190_; 
v_zero_189_ = lean_unsigned_to_nat(0u);
v_isZero_190_ = lean_nat_dec_eq(v_x_184_, v_zero_189_);
if (v_isZero_190_ == 1)
{
lean_object* v___x_191_; 
lean_dec(v_h__2_188_);
v___x_191_ = lean_apply_2(v_h__1_187_, v_x_185_, v_x_186_);
return v___x_191_;
}
else
{
lean_object* v_one_192_; lean_object* v_n_193_; lean_object* v___x_194_; 
lean_dec(v_h__1_187_);
v_one_192_ = lean_unsigned_to_nat(1u);
v_n_193_ = lean_nat_sub(v_x_184_, v_one_192_);
v___x_194_ = lean_apply_3(v_h__2_188_, v_n_193_, v_x_185_, v_x_186_);
return v___x_194_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey___private_Search_0__Check_search_match__1_splitter___boxed(lean_object* v_motive_195_, lean_object* v_x_196_, lean_object* v_x_197_, lean_object* v_x_198_, lean_object* v_h__1_199_, lean_object* v_h__2_200_){
_start:
{
lean_object* v_res_201_; 
v_res_201_ = lp_ramsey___private_Search_0__Check_search_match__1_splitter(v_motive_195_, v_x_196_, v_x_197_, v_x_198_, v_h__1_199_, v_h__2_200_);
lean_dec(v_x_196_);
return v_res_201_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Check_nonedge(lean_object* v_n_202_, lean_object* v_data_203_, lean_object* v_x_204_, lean_object* v_y_205_){
_start:
{
uint8_t v___x_206_; 
v___x_206_ = lean_nat_dec_eq(v_x_204_, v_y_205_);
if (v___x_206_ == 0)
{
uint8_t v___x_207_; 
v___x_207_ = lp_ramsey_Check_adj(v_n_202_, v_data_203_, v_x_204_, v_y_205_);
if (v___x_207_ == 0)
{
uint8_t v___x_208_; 
v___x_208_ = 1;
return v___x_208_;
}
else
{
return v___x_206_;
}
}
else
{
uint8_t v___x_209_; 
v___x_209_ = 0;
return v___x_209_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_nonedge___boxed(lean_object* v_n_210_, lean_object* v_data_211_, lean_object* v_x_212_, lean_object* v_y_213_){
_start:
{
uint8_t v_res_214_; lean_object* v_r_215_; 
v_res_214_ = lp_ramsey_Check_nonedge(v_n_210_, v_data_211_, v_x_212_, v_y_213_);
lean_dec(v_y_213_);
lean_dec(v_x_212_);
lean_dec(v_data_211_);
lean_dec(v_n_210_);
v_r_215_ = lean_box(v_res_214_);
return v_r_215_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Check_reflected___lam__0(lean_object* v_x_216_, lean_object* v_n_217_, lean_object* v_data_218_, lean_object* v_y_219_){
_start:
{
uint8_t v___y_221_; uint8_t v___x_225_; uint8_t v___x_226_; 
v___x_225_ = lp_ramsey_Check_adj(v_n_217_, v_data_218_, v_x_216_, v_y_219_);
v___x_226_ = lp_ramsey_Check_adj(v_n_217_, v_data_218_, v_y_219_, v_x_216_);
if (v___x_226_ == 0)
{
if (v___x_225_ == 0)
{
uint8_t v___x_227_; 
v___x_227_ = 1;
v___y_221_ = v___x_227_;
goto v___jp_220_;
}
else
{
return v___x_226_;
}
}
else
{
if (v___x_225_ == 0)
{
return v___x_225_;
}
else
{
v___y_221_ = v___x_225_;
goto v___jp_220_;
}
}
v___jp_220_:
{
uint8_t v___x_222_; 
v___x_222_ = lean_nat_dec_eq(v_x_216_, v_y_219_);
if (v___x_222_ == 0)
{
return v___y_221_;
}
else
{
uint8_t v___x_223_; 
v___x_223_ = lp_ramsey_Check_adj(v_n_217_, v_data_218_, v_x_216_, v_y_219_);
if (v___x_223_ == 0)
{
return v___y_221_;
}
else
{
uint8_t v___x_224_; 
v___x_224_ = 0;
return v___x_224_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_reflected___lam__0___boxed(lean_object* v_x_228_, lean_object* v_n_229_, lean_object* v_data_230_, lean_object* v_y_231_){
_start:
{
uint8_t v_res_232_; lean_object* v_r_233_; 
v_res_232_ = lp_ramsey_Check_reflected___lam__0(v_x_228_, v_n_229_, v_data_230_, v_y_231_);
lean_dec(v_y_231_);
lean_dec(v_data_230_);
lean_dec(v_n_229_);
lean_dec(v_x_228_);
v_r_233_ = lean_box(v_res_232_);
return v_r_233_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Check_reflected___lam__1(lean_object* v_n_234_, lean_object* v_data_235_, lean_object* v_x_236_){
_start:
{
lean_object* v___f_237_; lean_object* v___x_238_; uint8_t v___x_239_; 
lean_inc(v_n_234_);
v___f_237_ = lean_alloc_closure((void*)(lp_ramsey_Check_reflected___lam__0___boxed), 4, 3);
lean_closure_set(v___f_237_, 0, v_x_236_);
lean_closure_set(v___f_237_, 1, v_n_234_);
lean_closure_set(v___f_237_, 2, v_data_235_);
v___x_238_ = lp_ramsey_Check_vertices(v_n_234_);
lean_dec(v_n_234_);
v___x_239_ = lp_ramsey_Check_all(v___f_237_, v___x_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_reflected___lam__1___boxed(lean_object* v_n_240_, lean_object* v_data_241_, lean_object* v_x_242_){
_start:
{
uint8_t v_res_243_; lean_object* v_r_244_; 
v_res_243_ = lp_ramsey_Check_reflected___lam__1(v_n_240_, v_data_241_, v_x_242_);
v_r_244_ = lean_box(v_res_243_);
return v_r_244_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Check_reflected(lean_object* v_n_245_, lean_object* v_data_246_){
_start:
{
lean_object* v___f_247_; lean_object* v___x_248_; uint8_t v___x_249_; 
lean_inc(v_n_245_);
v___f_247_ = lean_alloc_closure((void*)(lp_ramsey_Check_reflected___lam__1___boxed), 3, 2);
lean_closure_set(v___f_247_, 0, v_n_245_);
lean_closure_set(v___f_247_, 1, v_data_246_);
v___x_248_ = lp_ramsey_Check_vertices(v_n_245_);
lean_dec(v_n_245_);
v___x_249_ = lp_ramsey_Check_all(v___f_247_, v___x_248_);
return v___x_249_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_reflected___boxed(lean_object* v_n_250_, lean_object* v_data_251_){
_start:
{
uint8_t v_res_252_; lean_object* v_r_253_; 
v_res_252_ = lp_ramsey_Check_reflected(v_n_250_, v_data_251_);
v_r_253_ = lean_box(v_res_252_);
return v_r_253_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Check_row(lean_object* v_g_254_, uint8_t v_near_255_, lean_object* v_cut_256_, lean_object* v_d_257_, lean_object* v_n_258_, lean_object* v_x_259_){
_start:
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_260_ = lean_unsigned_to_nat(1u);
v___x_261_ = lean_nat_add(v_d_257_, v___x_260_);
v___x_262_ = lp_ramsey_Check_vertices(v_x_259_);
lean_inc(v___x_262_);
lean_inc(v_x_259_);
v___x_263_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_263_, 0, v_x_259_);
lean_ctor_set(v___x_263_, 1, v___x_262_);
lean_inc(v_cut_256_);
v___x_264_ = lp_ramsey_Check_skip(v_cut_256_, v___x_261_, v___x_263_);
lean_dec(v___x_261_);
if (v___x_264_ == 0)
{
lean_object* v___x_265_; lean_object* v___x_266_; 
lean_inc_ref(v_g_254_);
v___x_265_ = lean_apply_1(v_g_254_, v_x_259_);
lean_inc_ref(v___x_265_);
v___x_266_ = lp_ramsey_Check_keep(v___x_265_, v___x_262_);
if (v_near_255_ == 0)
{
lean_object* v___x_267_; uint8_t v___x_268_; 
lean_dec_ref(v___x_265_);
v___x_267_ = lean_box(0);
v___x_268_ = lp_ramsey_Check_search(v_g_254_, v_near_255_, v_cut_256_, v_d_257_, v___x_266_, v___x_267_);
return v___x_268_;
}
else
{
lean_object* v___x_269_; lean_object* v___x_270_; uint8_t v___x_271_; 
v___x_269_ = lp_ramsey_Check_vertices(v_n_258_);
v___x_270_ = lp_ramsey_Check_keep(v___x_265_, v___x_269_);
v___x_271_ = lp_ramsey_Check_search(v_g_254_, v_near_255_, v_cut_256_, v_d_257_, v___x_266_, v___x_270_);
return v___x_271_;
}
}
else
{
lean_dec(v___x_262_);
lean_dec(v_x_259_);
lean_dec(v_cut_256_);
lean_dec_ref(v_g_254_);
return v___x_264_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_row___boxed(lean_object* v_g_272_, lean_object* v_near_273_, lean_object* v_cut_274_, lean_object* v_d_275_, lean_object* v_n_276_, lean_object* v_x_277_){
_start:
{
uint8_t v_near_boxed_278_; uint8_t v_res_279_; lean_object* v_r_280_; 
v_near_boxed_278_ = lean_unbox(v_near_273_);
v_res_279_ = lp_ramsey_Check_row(v_g_272_, v_near_boxed_278_, v_cut_274_, v_d_275_, v_n_276_, v_x_277_);
lean_dec(v_n_276_);
lean_dec(v_d_275_);
v_r_280_ = lean_box(v_res_279_);
return v_r_280_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Check_batch(lean_object* v_g_281_, uint8_t v_near_282_, lean_object* v_cut_283_, lean_object* v_d_284_, lean_object* v_n_285_, lean_object* v_x_286_){
_start:
{
lean_object* v_zero_287_; uint8_t v_isZero_288_; 
v_zero_287_ = lean_unsigned_to_nat(0u);
v_isZero_288_ = lean_nat_dec_eq(v_x_286_, v_zero_287_);
if (v_isZero_288_ == 1)
{
lean_dec(v_x_286_);
lean_dec(v_cut_283_);
lean_dec_ref(v_g_281_);
return v_isZero_288_;
}
else
{
lean_object* v_one_289_; lean_object* v_n_290_; uint8_t v___x_291_; 
v_one_289_ = lean_unsigned_to_nat(1u);
v_n_290_ = lean_nat_sub(v_x_286_, v_one_289_);
lean_dec(v_x_286_);
lean_inc(v_n_290_);
lean_inc(v_cut_283_);
lean_inc_ref(v_g_281_);
v___x_291_ = lp_ramsey_Check_row(v_g_281_, v_near_282_, v_cut_283_, v_d_284_, v_n_285_, v_n_290_);
if (v___x_291_ == 0)
{
lean_dec(v_n_290_);
lean_dec(v_cut_283_);
lean_dec_ref(v_g_281_);
return v___x_291_;
}
else
{
v_x_286_ = v_n_290_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_batch___boxed(lean_object* v_g_293_, lean_object* v_near_294_, lean_object* v_cut_295_, lean_object* v_d_296_, lean_object* v_n_297_, lean_object* v_x_298_){
_start:
{
uint8_t v_near_boxed_299_; uint8_t v_res_300_; lean_object* v_r_301_; 
v_near_boxed_299_ = lean_unbox(v_near_294_);
v_res_300_ = lp_ramsey_Check_batch(v_g_293_, v_near_boxed_299_, v_cut_295_, v_d_296_, v_n_297_, v_x_298_);
lean_dec(v_n_297_);
lean_dec(v_d_296_);
v_r_301_ = lean_box(v_res_300_);
return v_r_301_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_Check_complement(lean_object* v_g_302_, lean_object* v_x_303_, lean_object* v_y_304_){
_start:
{
uint8_t v___x_305_; 
v___x_305_ = lean_nat_dec_eq(v_x_303_, v_y_304_);
if (v___x_305_ == 0)
{
lean_object* v___x_306_; uint8_t v___x_307_; 
v___x_306_ = lean_apply_2(v_g_302_, v_x_303_, v_y_304_);
v___x_307_ = lean_unbox(v___x_306_);
if (v___x_307_ == 0)
{
uint8_t v___x_308_; 
v___x_308_ = 1;
return v___x_308_;
}
else
{
return v___x_305_;
}
}
else
{
uint8_t v___x_309_; 
lean_dec(v_y_304_);
lean_dec(v_x_303_);
lean_dec_ref(v_g_302_);
v___x_309_ = 0;
return v___x_309_;
}
}
}
LEAN_EXPORT lean_object* lp_ramsey_Check_complement___boxed(lean_object* v_g_310_, lean_object* v_x_311_, lean_object* v_y_312_){
_start:
{
uint8_t v_res_313_; lean_object* v_r_314_; 
v_res_313_ = lp_ramsey_Check_complement(v_g_310_, v_x_311_, v_y_312_);
v_r_314_ = lean_box(v_res_313_);
return v_r_314_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_ramsey_Search(uint8_t builtin) {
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

// Lean compiler output
// Module: Upper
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
lean_object* l_Bool_toNat(uint8_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_codes_Upper_wt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Upper_wt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_codes_Upper_dist___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Upper_dist___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Upper_dist___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Upper_dist(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Upper_slice___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Upper_slice(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Upper_mass___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Upper_mass(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes___private_Upper_0__Upper_slice_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes___private_Upper_0__Upper_slice_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes___private_Upper_0__Upper_wt_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes___private_Upper_0__Upper_wt_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes___private_Upper_0__Upper_mass_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes___private_Upper_0__Upper_mass_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Upper_wt___redArg(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
if (lean_obj_tag(v_x_1_) == 0)
{
lean_object* v___x_3_; 
lean_dec_ref(v_x_2_);
v___x_3_ = lean_unsigned_to_nat(0u);
return v___x_3_;
}
else
{
lean_object* v_head_4_; lean_object* v_tail_5_; lean_object* v___x_6_; uint8_t v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v_head_4_ = lean_ctor_get(v_x_1_, 0);
lean_inc(v_head_4_);
v_tail_5_ = lean_ctor_get(v_x_1_, 1);
lean_inc(v_tail_5_);
lean_dec_ref_known(v_x_1_, 2);
lean_inc_ref(v_x_2_);
v___x_6_ = lean_apply_1(v_x_2_, v_head_4_);
v___x_7_ = lean_unbox(v___x_6_);
v___x_8_ = l_Bool_toNat(v___x_7_);
v___x_9_ = lp_codes_Upper_wt___redArg(v_tail_5_, v_x_2_);
v___x_10_ = lean_nat_add(v___x_8_, v___x_9_);
lean_dec(v___x_9_);
lean_dec(v___x_8_);
return v___x_10_;
}
}
}
LEAN_EXPORT lean_object* lp_codes_Upper_wt(lean_object* v_00_u03b1_11_, lean_object* v_x_12_, lean_object* v_x_13_){
_start:
{
lean_object* v___x_14_; 
v___x_14_ = lp_codes_Upper_wt___redArg(v_x_12_, v_x_13_);
return v___x_14_;
}
}
LEAN_EXPORT uint8_t lp_codes_Upper_dist___redArg___lam__0(lean_object* v_x_15_, lean_object* v_y_16_, lean_object* v_p_17_){
_start:
{
lean_object* v___x_18_; lean_object* v___x_19_; uint8_t v___x_20_; 
lean_inc(v_p_17_);
v___x_18_ = lean_apply_1(v_x_15_, v_p_17_);
v___x_19_ = lean_apply_1(v_y_16_, v_p_17_);
v___x_20_ = lean_unbox(v___x_19_);
if (v___x_20_ == 0)
{
uint8_t v___x_21_; 
v___x_21_ = lean_unbox(v___x_18_);
return v___x_21_;
}
else
{
uint8_t v___x_22_; 
v___x_22_ = lean_unbox(v___x_18_);
if (v___x_22_ == 0)
{
uint8_t v___x_23_; 
v___x_23_ = lean_unbox(v___x_19_);
return v___x_23_;
}
else
{
uint8_t v___x_24_; 
v___x_24_ = 0;
return v___x_24_;
}
}
}
}
LEAN_EXPORT lean_object* lp_codes_Upper_dist___redArg___lam__0___boxed(lean_object* v_x_25_, lean_object* v_y_26_, lean_object* v_p_27_){
_start:
{
uint8_t v_res_28_; lean_object* v_r_29_; 
v_res_28_ = lp_codes_Upper_dist___redArg___lam__0(v_x_25_, v_y_26_, v_p_27_);
v_r_29_ = lean_box(v_res_28_);
return v_r_29_;
}
}
LEAN_EXPORT lean_object* lp_codes_Upper_dist___redArg(lean_object* v_ps_30_, lean_object* v_x_31_, lean_object* v_y_32_){
_start:
{
lean_object* v___f_33_; lean_object* v___x_34_; 
v___f_33_ = lean_alloc_closure((void*)(lp_codes_Upper_dist___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_33_, 0, v_x_31_);
lean_closure_set(v___f_33_, 1, v_y_32_);
v___x_34_ = lp_codes_Upper_wt___redArg(v_ps_30_, v___f_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* lp_codes_Upper_dist(lean_object* v_00_u03b1_35_, lean_object* v_ps_36_, lean_object* v_x_37_, lean_object* v_y_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = lp_codes_Upper_dist___redArg(v_ps_36_, v_x_37_, v_y_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* lp_codes_Upper_slice___redArg(lean_object* v_p_40_, lean_object* v_x_41_){
_start:
{
if (lean_obj_tag(v_x_41_) == 0)
{
lean_dec(v_p_40_);
return v_x_41_;
}
else
{
lean_object* v_head_42_; lean_object* v_tail_43_; lean_object* v___x_45_; uint8_t v_isShared_46_; uint8_t v_isSharedCheck_54_; 
v_head_42_ = lean_ctor_get(v_x_41_, 0);
v_tail_43_ = lean_ctor_get(v_x_41_, 1);
v_isSharedCheck_54_ = !lean_is_exclusive(v_x_41_);
if (v_isSharedCheck_54_ == 0)
{
v___x_45_ = v_x_41_;
v_isShared_46_ = v_isSharedCheck_54_;
goto v_resetjp_44_;
}
else
{
lean_inc(v_tail_43_);
lean_inc(v_head_42_);
lean_dec(v_x_41_);
v___x_45_ = lean_box(0);
v_isShared_46_ = v_isSharedCheck_54_;
goto v_resetjp_44_;
}
v_resetjp_44_:
{
lean_object* v___x_47_; uint8_t v___x_48_; 
lean_inc(v_head_42_);
lean_inc(v_p_40_);
v___x_47_ = lean_apply_1(v_head_42_, v_p_40_);
v___x_48_ = lean_unbox(v___x_47_);
if (v___x_48_ == 0)
{
lean_del_object(v___x_45_);
lean_dec(v_head_42_);
v_x_41_ = v_tail_43_;
goto _start;
}
else
{
lean_object* v___x_50_; lean_object* v___x_52_; 
v___x_50_ = lp_codes_Upper_slice___redArg(v_p_40_, v_tail_43_);
if (v_isShared_46_ == 0)
{
lean_ctor_set(v___x_45_, 1, v___x_50_);
v___x_52_ = v___x_45_;
goto v_reusejp_51_;
}
else
{
lean_object* v_reuseFailAlloc_53_; 
v_reuseFailAlloc_53_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_53_, 0, v_head_42_);
lean_ctor_set(v_reuseFailAlloc_53_, 1, v___x_50_);
v___x_52_ = v_reuseFailAlloc_53_;
goto v_reusejp_51_;
}
v_reusejp_51_:
{
return v___x_52_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_codes_Upper_slice(lean_object* v_00_u03b1_55_, lean_object* v_p_56_, lean_object* v_x_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = lp_codes_Upper_slice___redArg(v_p_56_, v_x_57_);
return v___x_58_;
}
}
LEAN_EXPORT lean_object* lp_codes_Upper_mass___redArg(lean_object* v_x_59_, lean_object* v_x_60_){
_start:
{
if (lean_obj_tag(v_x_59_) == 0)
{
lean_object* v___x_61_; 
lean_dec(v_x_60_);
v___x_61_ = lean_unsigned_to_nat(0u);
return v___x_61_;
}
else
{
lean_object* v_head_62_; lean_object* v_tail_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v_head_62_ = lean_ctor_get(v_x_59_, 0);
lean_inc(v_head_62_);
v_tail_63_ = lean_ctor_get(v_x_59_, 1);
lean_inc(v_tail_63_);
lean_dec_ref_known(v_x_59_, 2);
lean_inc(v_x_60_);
v___x_64_ = lp_codes_Upper_slice___redArg(v_head_62_, v_x_60_);
v___x_65_ = l_List_lengthTR___redArg(v___x_64_);
lean_dec(v___x_64_);
v___x_66_ = lp_codes_Upper_mass___redArg(v_tail_63_, v_x_60_);
v___x_67_ = lean_nat_add(v___x_65_, v___x_66_);
lean_dec(v___x_66_);
lean_dec(v___x_65_);
return v___x_67_;
}
}
}
LEAN_EXPORT lean_object* lp_codes_Upper_mass(lean_object* v_00_u03b1_68_, lean_object* v_x_69_, lean_object* v_x_70_){
_start:
{
lean_object* v___x_71_; 
v___x_71_ = lp_codes_Upper_mass___redArg(v_x_69_, v_x_70_);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* lp_codes___private_Upper_0__Upper_slice_match__1_splitter___redArg(lean_object* v_x_72_, lean_object* v_h__1_73_, lean_object* v_h__2_74_){
_start:
{
if (lean_obj_tag(v_x_72_) == 0)
{
lean_object* v___x_75_; lean_object* v___x_76_; 
lean_dec(v_h__2_74_);
v___x_75_ = lean_box(0);
v___x_76_ = lean_apply_1(v_h__1_73_, v___x_75_);
return v___x_76_;
}
else
{
lean_object* v_head_77_; lean_object* v_tail_78_; lean_object* v___x_79_; 
lean_dec(v_h__1_73_);
v_head_77_ = lean_ctor_get(v_x_72_, 0);
lean_inc(v_head_77_);
v_tail_78_ = lean_ctor_get(v_x_72_, 1);
lean_inc(v_tail_78_);
lean_dec_ref_known(v_x_72_, 2);
v___x_79_ = lean_apply_2(v_h__2_74_, v_head_77_, v_tail_78_);
return v___x_79_;
}
}
}
LEAN_EXPORT lean_object* lp_codes___private_Upper_0__Upper_slice_match__1_splitter(lean_object* v_00_u03b1_80_, lean_object* v_motive_81_, lean_object* v_x_82_, lean_object* v_h__1_83_, lean_object* v_h__2_84_){
_start:
{
if (lean_obj_tag(v_x_82_) == 0)
{
lean_object* v___x_85_; lean_object* v___x_86_; 
lean_dec(v_h__2_84_);
v___x_85_ = lean_box(0);
v___x_86_ = lean_apply_1(v_h__1_83_, v___x_85_);
return v___x_86_;
}
else
{
lean_object* v_head_87_; lean_object* v_tail_88_; lean_object* v___x_89_; 
lean_dec(v_h__1_83_);
v_head_87_ = lean_ctor_get(v_x_82_, 0);
lean_inc(v_head_87_);
v_tail_88_ = lean_ctor_get(v_x_82_, 1);
lean_inc(v_tail_88_);
lean_dec_ref_known(v_x_82_, 2);
v___x_89_ = lean_apply_2(v_h__2_84_, v_head_87_, v_tail_88_);
return v___x_89_;
}
}
}
LEAN_EXPORT lean_object* lp_codes___private_Upper_0__Upper_wt_match__1_splitter___redArg(lean_object* v_x_90_, lean_object* v_x_91_, lean_object* v_h__1_92_, lean_object* v_h__2_93_){
_start:
{
if (lean_obj_tag(v_x_90_) == 0)
{
lean_object* v___x_94_; 
lean_dec(v_h__2_93_);
v___x_94_ = lean_apply_1(v_h__1_92_, v_x_91_);
return v___x_94_;
}
else
{
lean_object* v_head_95_; lean_object* v_tail_96_; lean_object* v___x_97_; 
lean_dec(v_h__1_92_);
v_head_95_ = lean_ctor_get(v_x_90_, 0);
lean_inc(v_head_95_);
v_tail_96_ = lean_ctor_get(v_x_90_, 1);
lean_inc(v_tail_96_);
lean_dec_ref_known(v_x_90_, 2);
v___x_97_ = lean_apply_3(v_h__2_93_, v_head_95_, v_tail_96_, v_x_91_);
return v___x_97_;
}
}
}
LEAN_EXPORT lean_object* lp_codes___private_Upper_0__Upper_wt_match__1_splitter(lean_object* v_00_u03b1_98_, lean_object* v_motive_99_, lean_object* v_x_100_, lean_object* v_x_101_, lean_object* v_h__1_102_, lean_object* v_h__2_103_){
_start:
{
if (lean_obj_tag(v_x_100_) == 0)
{
lean_object* v___x_104_; 
lean_dec(v_h__2_103_);
v___x_104_ = lean_apply_1(v_h__1_102_, v_x_101_);
return v___x_104_;
}
else
{
lean_object* v_head_105_; lean_object* v_tail_106_; lean_object* v___x_107_; 
lean_dec(v_h__1_102_);
v_head_105_ = lean_ctor_get(v_x_100_, 0);
lean_inc(v_head_105_);
v_tail_106_ = lean_ctor_get(v_x_100_, 1);
lean_inc(v_tail_106_);
lean_dec_ref_known(v_x_100_, 2);
v___x_107_ = lean_apply_3(v_h__2_103_, v_head_105_, v_tail_106_, v_x_101_);
return v___x_107_;
}
}
}
LEAN_EXPORT lean_object* lp_codes___private_Upper_0__Upper_mass_match__1_splitter___redArg(lean_object* v_x_108_, lean_object* v_x_109_, lean_object* v_h__1_110_, lean_object* v_h__2_111_){
_start:
{
if (lean_obj_tag(v_x_108_) == 0)
{
lean_object* v___x_112_; 
lean_dec(v_h__2_111_);
v___x_112_ = lean_apply_1(v_h__1_110_, v_x_109_);
return v___x_112_;
}
else
{
lean_object* v_head_113_; lean_object* v_tail_114_; lean_object* v___x_115_; 
lean_dec(v_h__1_110_);
v_head_113_ = lean_ctor_get(v_x_108_, 0);
lean_inc(v_head_113_);
v_tail_114_ = lean_ctor_get(v_x_108_, 1);
lean_inc(v_tail_114_);
lean_dec_ref_known(v_x_108_, 2);
v___x_115_ = lean_apply_3(v_h__2_111_, v_head_113_, v_tail_114_, v_x_109_);
return v___x_115_;
}
}
}
LEAN_EXPORT lean_object* lp_codes___private_Upper_0__Upper_mass_match__1_splitter(lean_object* v_00_u03b1_116_, lean_object* v_motive_117_, lean_object* v_x_118_, lean_object* v_x_119_, lean_object* v_h__1_120_, lean_object* v_h__2_121_){
_start:
{
if (lean_obj_tag(v_x_118_) == 0)
{
lean_object* v___x_122_; 
lean_dec(v_h__2_121_);
v___x_122_ = lean_apply_1(v_h__1_120_, v_x_119_);
return v___x_122_;
}
else
{
lean_object* v_head_123_; lean_object* v_tail_124_; lean_object* v___x_125_; 
lean_dec(v_h__1_120_);
v_head_123_ = lean_ctor_get(v_x_118_, 0);
lean_inc(v_head_123_);
v_tail_124_ = lean_ctor_get(v_x_118_, 1);
lean_inc(v_tail_124_);
lean_dec_ref_known(v_x_118_, 2);
v___x_125_ = lean_apply_3(v_h__2_121_, v_head_123_, v_tail_124_, v_x_119_);
return v___x_125_;
}
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_codes_Upper(uint8_t builtin) {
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

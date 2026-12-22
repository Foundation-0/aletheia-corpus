// Lean compiler output
// Module: VergeCore.MetaSearch
// Imports: public import Init public meta import Init public import VergeCore.SignedArith public import VergeCore.ReverseMath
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
extern lean_object* lp_VergeCore_VergeCore_Z_zero;
lean_object* lp_VergeCore_VergeCore_Z_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lp_VergeCore_VergeCore_Z_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_admitGate___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_admitGate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_admitSearch___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_admitSearch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_memB(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_memB___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_filterX(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_firstWithKey(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_firstWithKey___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_isRep(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_isRep___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_stage1(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_stage2___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_stage2___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_stage2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_twoStageOrder(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_Z_negPart(lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_safeAdv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_safeAdv___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_sumZ(lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_sumZ___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_admitGate___redArg(lean_object* v_g_1_, lean_object* v_i_2_, lean_object* v_x_3_){
_start:
{
if (lean_obj_tag(v_x_3_) == 0)
{
lean_dec(v_i_2_);
lean_dec_ref(v_g_1_);
return v_x_3_;
}
else
{
lean_object* v_val_4_; lean_object* v___x_5_; uint8_t v___x_6_; 
v_val_4_ = lean_ctor_get(v_x_3_, 0);
lean_inc(v_val_4_);
v___x_5_ = lean_apply_2(v_g_1_, v_i_2_, v_val_4_);
v___x_6_ = lean_unbox(v___x_5_);
if (v___x_6_ == 0)
{
lean_object* v___x_7_; 
lean_dec_ref_known(v_x_3_, 1);
v___x_7_ = lean_box(0);
return v___x_7_;
}
else
{
return v_x_3_;
}
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_admitGate(lean_object* v_I_8_, lean_object* v_C_9_, lean_object* v_g_10_, lean_object* v_i_11_, lean_object* v_x_12_){
_start:
{
lean_object* v___x_13_; 
v___x_13_ = lp_VergeCore_VergeCore_admitGate___redArg(v_g_10_, v_i_11_, v_x_12_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_admitSearch___redArg(lean_object* v_g_14_, lean_object* v_f_15_, lean_object* v_i_16_, lean_object* v_s_17_){
_start:
{
lean_object* v___x_18_; lean_object* v___x_19_; 
lean_inc(v_i_16_);
v___x_18_ = lean_apply_2(v_f_15_, v_i_16_, v_s_17_);
v___x_19_ = lp_VergeCore_VergeCore_admitGate___redArg(v_g_14_, v_i_16_, v___x_18_);
return v___x_19_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_admitSearch(lean_object* v_I_20_, lean_object* v_C_21_, lean_object* v_S_22_, lean_object* v_g_23_, lean_object* v_f_24_, lean_object* v_i_25_, lean_object* v_s_26_){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = lp_VergeCore_VergeCore_admitSearch___redArg(v_g_23_, v_f_24_, v_i_25_, v_s_26_);
return v___x_27_;
}
}
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_memB(lean_object* v_a_28_, lean_object* v_x_29_){
_start:
{
if (lean_obj_tag(v_x_29_) == 0)
{
uint8_t v___x_30_; 
v___x_30_ = 0;
return v___x_30_;
}
else
{
lean_object* v_head_31_; lean_object* v_tail_32_; uint8_t v___x_33_; 
v_head_31_ = lean_ctor_get(v_x_29_, 0);
v_tail_32_ = lean_ctor_get(v_x_29_, 1);
v___x_33_ = lean_nat_dec_eq(v_a_28_, v_head_31_);
if (v___x_33_ == 0)
{
v_x_29_ = v_tail_32_;
goto _start;
}
else
{
return v___x_33_;
}
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_memB___boxed(lean_object* v_a_35_, lean_object* v_x_36_){
_start:
{
uint8_t v_res_37_; lean_object* v_r_38_; 
v_res_37_ = lp_VergeCore_VergeCore_memB(v_a_35_, v_x_36_);
lean_dec(v_x_36_);
lean_dec(v_a_35_);
v_r_38_ = lean_box(v_res_37_);
return v_r_38_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_filterX(lean_object* v_p_39_, lean_object* v_x_40_){
_start:
{
if (lean_obj_tag(v_x_40_) == 0)
{
lean_dec_ref(v_p_39_);
return v_x_40_;
}
else
{
lean_object* v_head_41_; lean_object* v_tail_42_; lean_object* v___x_44_; uint8_t v_isShared_45_; uint8_t v_isSharedCheck_53_; 
v_head_41_ = lean_ctor_get(v_x_40_, 0);
v_tail_42_ = lean_ctor_get(v_x_40_, 1);
v_isSharedCheck_53_ = !lean_is_exclusive(v_x_40_);
if (v_isSharedCheck_53_ == 0)
{
v___x_44_ = v_x_40_;
v_isShared_45_ = v_isSharedCheck_53_;
goto v_resetjp_43_;
}
else
{
lean_inc(v_tail_42_);
lean_inc(v_head_41_);
lean_dec(v_x_40_);
v___x_44_ = lean_box(0);
v_isShared_45_ = v_isSharedCheck_53_;
goto v_resetjp_43_;
}
v_resetjp_43_:
{
lean_object* v___x_46_; uint8_t v___x_47_; 
lean_inc_ref(v_p_39_);
lean_inc(v_head_41_);
v___x_46_ = lean_apply_1(v_p_39_, v_head_41_);
v___x_47_ = lean_unbox(v___x_46_);
if (v___x_47_ == 0)
{
lean_del_object(v___x_44_);
lean_dec(v_head_41_);
v_x_40_ = v_tail_42_;
goto _start;
}
else
{
lean_object* v___x_49_; lean_object* v___x_51_; 
v___x_49_ = lp_VergeCore_VergeCore_filterX(v_p_39_, v_tail_42_);
if (v_isShared_45_ == 0)
{
lean_ctor_set(v___x_44_, 1, v___x_49_);
v___x_51_ = v___x_44_;
goto v_reusejp_50_;
}
else
{
lean_object* v_reuseFailAlloc_52_; 
v_reuseFailAlloc_52_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_52_, 0, v_head_41_);
lean_ctor_set(v_reuseFailAlloc_52_, 1, v___x_49_);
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
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_firstWithKey(lean_object* v_key_54_, lean_object* v_k_55_, lean_object* v_x_56_){
_start:
{
if (lean_obj_tag(v_x_56_) == 0)
{
lean_object* v___x_57_; 
lean_dec_ref(v_key_54_);
v___x_57_ = lean_box(0);
return v___x_57_;
}
else
{
lean_object* v_head_58_; lean_object* v_tail_59_; lean_object* v___x_60_; uint8_t v___x_61_; 
v_head_58_ = lean_ctor_get(v_x_56_, 0);
lean_inc_n(v_head_58_, 2);
v_tail_59_ = lean_ctor_get(v_x_56_, 1);
lean_inc(v_tail_59_);
lean_dec_ref_known(v_x_56_, 2);
lean_inc_ref(v_key_54_);
v___x_60_ = lean_apply_1(v_key_54_, v_head_58_);
v___x_61_ = lean_nat_dec_eq(v___x_60_, v_k_55_);
lean_dec(v___x_60_);
if (v___x_61_ == 0)
{
lean_dec(v_head_58_);
v_x_56_ = v_tail_59_;
goto _start;
}
else
{
lean_object* v___x_63_; 
lean_dec(v_tail_59_);
lean_dec_ref(v_key_54_);
v___x_63_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_63_, 0, v_head_58_);
return v___x_63_;
}
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_firstWithKey___boxed(lean_object* v_key_64_, lean_object* v_k_65_, lean_object* v_x_66_){
_start:
{
lean_object* v_res_67_; 
v_res_67_ = lp_VergeCore_VergeCore_firstWithKey(v_key_64_, v_k_65_, v_x_66_);
lean_dec(v_k_65_);
return v_res_67_;
}
}
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_isRep(lean_object* v_key_68_, lean_object* v_order_69_, lean_object* v_x_70_){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; 
lean_inc_ref(v_key_68_);
lean_inc(v_x_70_);
v___x_71_ = lean_apply_1(v_key_68_, v_x_70_);
v___x_72_ = lp_VergeCore_VergeCore_firstWithKey(v_key_68_, v___x_71_, v_order_69_);
lean_dec(v___x_71_);
if (lean_obj_tag(v___x_72_) == 0)
{
uint8_t v___x_73_; 
lean_dec(v_x_70_);
v___x_73_ = 0;
return v___x_73_;
}
else
{
lean_object* v_val_74_; uint8_t v___x_75_; 
v_val_74_ = lean_ctor_get(v___x_72_, 0);
lean_inc(v_val_74_);
lean_dec_ref_known(v___x_72_, 1);
v___x_75_ = lean_nat_dec_eq(v_val_74_, v_x_70_);
lean_dec(v_x_70_);
lean_dec(v_val_74_);
return v___x_75_;
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_isRep___boxed(lean_object* v_key_76_, lean_object* v_order_77_, lean_object* v_x_78_){
_start:
{
uint8_t v_res_79_; lean_object* v_r_80_; 
v_res_79_ = lp_VergeCore_VergeCore_isRep(v_key_76_, v_order_77_, v_x_78_);
v_r_80_ = lean_box(v_res_79_);
return v_r_80_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_stage1(lean_object* v_key_81_, lean_object* v_order_82_){
_start:
{
lean_object* v___x_83_; lean_object* v___x_84_; 
lean_inc(v_order_82_);
v___x_83_ = lean_alloc_closure((void*)(lp_VergeCore_VergeCore_isRep___boxed), 3, 2);
lean_closure_set(v___x_83_, 0, v_key_81_);
lean_closure_set(v___x_83_, 1, v_order_82_);
v___x_84_ = lp_VergeCore_VergeCore_filterX(v___x_83_, v_order_82_);
return v___x_84_;
}
}
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_stage2___lam__0(lean_object* v_visited_85_, lean_object* v_x_86_){
_start:
{
uint8_t v___x_87_; 
v___x_87_ = lp_VergeCore_VergeCore_memB(v_x_86_, v_visited_85_);
if (v___x_87_ == 0)
{
uint8_t v___x_88_; 
v___x_88_ = 1;
return v___x_88_;
}
else
{
uint8_t v___x_89_; 
v___x_89_ = 0;
return v___x_89_;
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_stage2___lam__0___boxed(lean_object* v_visited_90_, lean_object* v_x_91_){
_start:
{
uint8_t v_res_92_; lean_object* v_r_93_; 
v_res_92_ = lp_VergeCore_VergeCore_stage2___lam__0(v_visited_90_, v_x_91_);
lean_dec(v_x_91_);
lean_dec(v_visited_90_);
v_r_93_ = lean_box(v_res_92_);
return v_r_93_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_stage2(lean_object* v_visited_94_, lean_object* v_order_95_){
_start:
{
lean_object* v___f_96_; lean_object* v___x_97_; 
v___f_96_ = lean_alloc_closure((void*)(lp_VergeCore_VergeCore_stage2___lam__0___boxed), 2, 1);
lean_closure_set(v___f_96_, 0, v_visited_94_);
v___x_97_ = lp_VergeCore_VergeCore_filterX(v___f_96_, v_order_95_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_twoStageOrder(lean_object* v_key_98_, lean_object* v_order_99_){
_start:
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; 
lean_inc(v_order_99_);
v___x_100_ = lp_VergeCore_VergeCore_stage1(v_key_98_, v_order_99_);
lean_inc(v___x_100_);
v___x_101_ = lp_VergeCore_VergeCore_stage2(v___x_100_, v_order_99_);
v___x_102_ = l_List_appendTR___redArg(v___x_100_, v___x_101_);
return v___x_102_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_Z_negPart(lean_object* v_d_103_){
_start:
{
lean_object* v_p_104_; lean_object* v_n_105_; lean_object* v___x_107_; uint8_t v_isShared_108_; uint8_t v_isSharedCheck_114_; 
v_p_104_ = lean_ctor_get(v_d_103_, 0);
v_n_105_ = lean_ctor_get(v_d_103_, 1);
v_isSharedCheck_114_ = !lean_is_exclusive(v_d_103_);
if (v_isSharedCheck_114_ == 0)
{
v___x_107_ = v_d_103_;
v_isShared_108_ = v_isSharedCheck_114_;
goto v_resetjp_106_;
}
else
{
lean_inc(v_n_105_);
lean_inc(v_p_104_);
lean_dec(v_d_103_);
v___x_107_ = lean_box(0);
v_isShared_108_ = v_isSharedCheck_114_;
goto v_resetjp_106_;
}
v_resetjp_106_:
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_112_; 
v___x_109_ = lean_unsigned_to_nat(0u);
v___x_110_ = lean_nat_sub(v_n_105_, v_p_104_);
lean_dec(v_p_104_);
lean_dec(v_n_105_);
if (v_isShared_108_ == 0)
{
lean_ctor_set(v___x_107_, 1, v___x_110_);
lean_ctor_set(v___x_107_, 0, v___x_109_);
v___x_112_ = v___x_107_;
goto v_reusejp_111_;
}
else
{
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v___x_109_);
lean_ctor_set(v_reuseFailAlloc_113_, 1, v___x_110_);
v___x_112_ = v_reuseFailAlloc_113_;
goto v_reusejp_111_;
}
v_reusejp_111_:
{
return v___x_112_;
}
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_safeAdv(lean_object* v_r_115_, lean_object* v_rBar_116_){
_start:
{
lean_object* v_p_117_; lean_object* v_n_118_; uint8_t v___x_119_; 
v_p_117_ = lean_ctor_get(v_r_115_, 0);
v_n_118_ = lean_ctor_get(v_r_115_, 1);
v___x_119_ = lean_nat_dec_le(v_p_117_, v_n_118_);
if (v___x_119_ == 0)
{
lean_object* v___x_120_; 
v___x_120_ = lp_VergeCore_VergeCore_Z_sub(v_r_115_, v_rBar_116_);
return v___x_120_;
}
else
{
lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_121_ = lp_VergeCore_VergeCore_Z_sub(v_r_115_, v_rBar_116_);
v___x_122_ = lp_VergeCore_VergeCore_Z_negPart(v___x_121_);
return v___x_122_;
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_safeAdv___boxed(lean_object* v_r_123_, lean_object* v_rBar_124_){
_start:
{
lean_object* v_res_125_; 
v_res_125_ = lp_VergeCore_VergeCore_safeAdv(v_r_123_, v_rBar_124_);
lean_dec_ref(v_r_123_);
return v_res_125_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_sumZ(lean_object* v_x_126_){
_start:
{
if (lean_obj_tag(v_x_126_) == 0)
{
lean_object* v___x_127_; 
v___x_127_ = lp_VergeCore_VergeCore_Z_zero;
return v___x_127_;
}
else
{
lean_object* v_head_128_; lean_object* v_tail_129_; lean_object* v___x_130_; lean_object* v___x_131_; 
v_head_128_ = lean_ctor_get(v_x_126_, 0);
v_tail_129_ = lean_ctor_get(v_x_126_, 1);
v___x_130_ = lp_VergeCore_VergeCore_sumZ(v_tail_129_);
v___x_131_ = lp_VergeCore_VergeCore_Z_add(v_head_128_, v___x_130_);
return v___x_131_;
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_sumZ___boxed(lean_object* v_x_132_){
_start:
{
lean_object* v_res_133_; 
v_res_133_ = lp_VergeCore_VergeCore_sumZ(v_x_132_);
lean_dec(v_x_132_);
return v_res_133_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_VergeCore_VergeCore_SignedArith(uint8_t builtin);
lean_object* initialize_VergeCore_VergeCore_ReverseMath(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_VergeCore_VergeCore_MetaSearch(uint8_t builtin) {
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
res = initialize_VergeCore_VergeCore_ReverseMath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

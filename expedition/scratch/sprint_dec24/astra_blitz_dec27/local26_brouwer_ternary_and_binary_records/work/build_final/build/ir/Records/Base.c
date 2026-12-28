// Lean compiler output
// Module: Records.Base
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
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_List_mapTR_loop___at___00Bounds_S_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Bounds_S_spec__1_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Bounds_S_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_List_foldrTR___at___00List_sumTR___at___00Bounds_S_spec__1_spec__1(lean_object*, lean_object*);
static lean_once_cell_t lp_IntegerBounds_List_sumTR___at___00Bounds_S_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_IntegerBounds_List_sumTR___at___00Bounds_S_spec__1___closed__0;
LEAN_EXPORT lean_object* lp_IntegerBounds_List_sumTR___at___00Bounds_S_spec__1(lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_S___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_S(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_List_mapTR_loop___at___00Bounds_S_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_E___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_E___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_E(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_IntegerBounds_Bounds_one___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_IntegerBounds_Bounds_one___redArg___closed__0;
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_one___redArg();
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_one___redArg___boxed(lean_object*);
static lean_once_cell_t lp_IntegerBounds_Bounds_one___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_IntegerBounds_Bounds_one___closed__0;
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_one(lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_one___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_List_mapTR_loop___at___00Bounds_pick_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_pick___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_pick(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_List_mapTR_loop___at___00Bounds_pick_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Base_0__Bounds_pick_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Base_0__Bounds_pick_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_ind(uint8_t);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_ind___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_fall(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_fall___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_List_countP_go___at___00Bounds_agree_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_agree(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_List_countP_go___at___00Bounds_dist_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_dist(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_List_countP_go___at___00Bounds_wt_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_wt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_IntegerBounds_List_mapTR_loop___at___00Bounds_S_spec__0___redArg(lean_object* v_f_1_, lean_object* v_a_2_, lean_object* v_a_3_){
_start:
{
if (lean_obj_tag(v_a_2_) == 0)
{
lean_object* v___x_4_; 
lean_dec_ref(v_f_1_);
v___x_4_ = l_List_reverse___redArg(v_a_3_);
return v___x_4_;
}
else
{
lean_object* v_head_5_; lean_object* v_tail_6_; lean_object* v___x_8_; uint8_t v_isShared_9_; uint8_t v_isSharedCheck_15_; 
v_head_5_ = lean_ctor_get(v_a_2_, 0);
v_tail_6_ = lean_ctor_get(v_a_2_, 1);
v_isSharedCheck_15_ = !lean_is_exclusive(v_a_2_);
if (v_isSharedCheck_15_ == 0)
{
v___x_8_ = v_a_2_;
v_isShared_9_ = v_isSharedCheck_15_;
goto v_resetjp_7_;
}
else
{
lean_inc(v_tail_6_);
lean_inc(v_head_5_);
lean_dec(v_a_2_);
v___x_8_ = lean_box(0);
v_isShared_9_ = v_isSharedCheck_15_;
goto v_resetjp_7_;
}
v_resetjp_7_:
{
lean_object* v___x_10_; lean_object* v___x_12_; 
lean_inc_ref(v_f_1_);
v___x_10_ = lean_apply_1(v_f_1_, v_head_5_);
if (v_isShared_9_ == 0)
{
lean_ctor_set(v___x_8_, 1, v_a_3_);
lean_ctor_set(v___x_8_, 0, v___x_10_);
v___x_12_ = v___x_8_;
goto v_reusejp_11_;
}
else
{
lean_object* v_reuseFailAlloc_14_; 
v_reuseFailAlloc_14_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_14_, 0, v___x_10_);
lean_ctor_set(v_reuseFailAlloc_14_, 1, v_a_3_);
v___x_12_ = v_reuseFailAlloc_14_;
goto v_reusejp_11_;
}
v_reusejp_11_:
{
v_a_2_ = v_tail_6_;
v_a_3_ = v___x_12_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Bounds_S_spec__1_spec__1_spec__2(lean_object* v_as_16_, size_t v_i_17_, size_t v_stop_18_, lean_object* v_b_19_){
_start:
{
uint8_t v___x_20_; 
v___x_20_ = lean_usize_dec_eq(v_i_17_, v_stop_18_);
if (v___x_20_ == 0)
{
size_t v___x_21_; size_t v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; 
v___x_21_ = ((size_t)1ULL);
v___x_22_ = lean_usize_sub(v_i_17_, v___x_21_);
v___x_23_ = lean_array_uget_borrowed(v_as_16_, v___x_22_);
v___x_24_ = lean_int_add(v___x_23_, v_b_19_);
lean_dec(v_b_19_);
v_i_17_ = v___x_22_;
v_b_19_ = v___x_24_;
goto _start;
}
else
{
return v_b_19_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Bounds_S_spec__1_spec__1_spec__2___boxed(lean_object* v_as_26_, lean_object* v_i_27_, lean_object* v_stop_28_, lean_object* v_b_29_){
_start:
{
size_t v_i_boxed_30_; size_t v_stop_boxed_31_; lean_object* v_res_32_; 
v_i_boxed_30_ = lean_unbox_usize(v_i_27_);
lean_dec(v_i_27_);
v_stop_boxed_31_ = lean_unbox_usize(v_stop_28_);
lean_dec(v_stop_28_);
v_res_32_ = lp_IntegerBounds___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Bounds_S_spec__1_spec__1_spec__2(v_as_26_, v_i_boxed_30_, v_stop_boxed_31_, v_b_29_);
lean_dec_ref(v_as_26_);
return v_res_32_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_List_foldrTR___at___00List_sumTR___at___00Bounds_S_spec__1_spec__1(lean_object* v_init_33_, lean_object* v_l_34_){
_start:
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; uint8_t v___x_38_; 
v___x_35_ = lean_array_mk(v_l_34_);
v___x_36_ = lean_array_get_size(v___x_35_);
v___x_37_ = lean_unsigned_to_nat(0u);
v___x_38_ = lean_nat_dec_lt(v___x_37_, v___x_36_);
if (v___x_38_ == 0)
{
lean_dec_ref(v___x_35_);
return v_init_33_;
}
else
{
size_t v___x_39_; size_t v___x_40_; lean_object* v___x_41_; 
v___x_39_ = lean_usize_of_nat(v___x_36_);
v___x_40_ = ((size_t)0ULL);
v___x_41_ = lp_IntegerBounds___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Bounds_S_spec__1_spec__1_spec__2(v___x_35_, v___x_39_, v___x_40_, v_init_33_);
lean_dec_ref(v___x_35_);
return v___x_41_;
}
}
}
static lean_object* _init_lp_IntegerBounds_List_sumTR___at___00Bounds_S_spec__1___closed__0(void){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_42_ = lean_unsigned_to_nat(0u);
v___x_43_ = lean_nat_to_int(v___x_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_List_sumTR___at___00Bounds_S_spec__1(lean_object* v_l_44_){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_45_ = lean_obj_once(&lp_IntegerBounds_List_sumTR___at___00Bounds_S_spec__1___closed__0, &lp_IntegerBounds_List_sumTR___at___00Bounds_S_spec__1___closed__0_once, _init_lp_IntegerBounds_List_sumTR___at___00Bounds_S_spec__1___closed__0);
v___x_46_ = lp_IntegerBounds_List_foldrTR___at___00List_sumTR___at___00Bounds_S_spec__1_spec__1(v___x_45_, v_l_44_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_S___redArg(lean_object* v_xs_47_, lean_object* v_f_48_){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_49_ = lean_box(0);
v___x_50_ = lp_IntegerBounds_List_mapTR_loop___at___00Bounds_S_spec__0___redArg(v_f_48_, v_xs_47_, v___x_49_);
v___x_51_ = lp_IntegerBounds_List_sumTR___at___00Bounds_S_spec__1(v___x_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_S(lean_object* v_00_u03b1_52_, lean_object* v_xs_53_, lean_object* v_f_54_){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = lp_IntegerBounds_Bounds_S___redArg(v_xs_53_, v_f_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_List_mapTR_loop___at___00Bounds_S_spec__0(lean_object* v_00_u03b1_56_, lean_object* v_f_57_, lean_object* v_a_58_, lean_object* v_a_59_){
_start:
{
lean_object* v___x_60_; 
v___x_60_ = lp_IntegerBounds_List_mapTR_loop___at___00Bounds_S_spec__0___redArg(v_f_57_, v_a_58_, v_a_59_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_E___lam__0(lean_object* v_a_61_, lean_object* v_i_62_, lean_object* v_F_63_, lean_object* v_j_64_){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; 
lean_inc_ref(v_a_61_);
lean_inc(v_i_62_);
v___x_65_ = lean_apply_1(v_a_61_, v_i_62_);
lean_inc(v_j_64_);
v___x_66_ = lean_apply_1(v_a_61_, v_j_64_);
v___x_67_ = lean_int_mul(v___x_65_, v___x_66_);
lean_dec(v___x_66_);
lean_dec(v___x_65_);
v___x_68_ = lean_apply_2(v_F_63_, v_i_62_, v_j_64_);
v___x_69_ = lean_int_mul(v___x_67_, v___x_68_);
lean_dec(v___x_68_);
lean_dec(v___x_67_);
return v___x_69_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_E___lam__1(lean_object* v_a_70_, lean_object* v_F_71_, lean_object* v_L_72_, lean_object* v_i_73_){
_start:
{
lean_object* v___f_74_; lean_object* v___x_75_; 
v___f_74_ = lean_alloc_closure((void*)(lp_IntegerBounds_Bounds_E___lam__0), 4, 3);
lean_closure_set(v___f_74_, 0, v_a_70_);
lean_closure_set(v___f_74_, 1, v_i_73_);
lean_closure_set(v___f_74_, 2, v_F_71_);
v___x_75_ = lp_IntegerBounds_Bounds_S___redArg(v_L_72_, v___f_74_);
return v___x_75_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_E(lean_object* v_L_76_, lean_object* v_a_77_, lean_object* v_F_78_){
_start:
{
lean_object* v___f_79_; lean_object* v___x_80_; 
lean_inc(v_L_76_);
v___f_79_ = lean_alloc_closure((void*)(lp_IntegerBounds_Bounds_E___lam__1), 4, 3);
lean_closure_set(v___f_79_, 0, v_a_77_);
lean_closure_set(v___f_79_, 1, v_F_78_);
lean_closure_set(v___f_79_, 2, v_L_76_);
v___x_80_ = lp_IntegerBounds_Bounds_S___redArg(v_L_76_, v___f_79_);
return v___x_80_;
}
}
static lean_object* _init_lp_IntegerBounds_Bounds_one___redArg___closed__0(void){
_start:
{
lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_81_ = lean_unsigned_to_nat(1u);
v___x_82_ = lean_nat_to_int(v___x_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_one___redArg(){
_start:
{
lean_object* v___x_84_; 
v___x_84_ = lean_obj_once(&lp_IntegerBounds_Bounds_one___redArg___closed__0, &lp_IntegerBounds_Bounds_one___redArg___closed__0_once, _init_lp_IntegerBounds_Bounds_one___redArg___closed__0);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_one___redArg___boxed(lean_object* v___dummy_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = lp_IntegerBounds_Bounds_one___redArg();
return v_res_86_;
}
}
static lean_object* _init_lp_IntegerBounds_Bounds_one___closed__0(void){
_start:
{
lean_object* v___x_87_; 
v___x_87_ = lp_IntegerBounds_Bounds_one___redArg();
return v___x_87_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_one(lean_object* v_x_88_){
_start:
{
lean_object* v___x_89_; 
v___x_89_ = lean_obj_once(&lp_IntegerBounds_Bounds_one___closed__0, &lp_IntegerBounds_Bounds_one___closed__0_once, _init_lp_IntegerBounds_Bounds_one___closed__0);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_one___boxed(lean_object* v_x_90_){
_start:
{
lean_object* v_res_91_; 
v_res_91_ = lp_IntegerBounds_Bounds_one(v_x_90_);
lean_dec(v_x_90_);
return v_res_91_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_List_mapTR_loop___at___00Bounds_pick_spec__0___redArg(lean_object* v_head_92_, lean_object* v_a_93_, lean_object* v_a_94_){
_start:
{
if (lean_obj_tag(v_a_93_) == 0)
{
lean_object* v___x_95_; 
lean_dec(v_head_92_);
v___x_95_ = l_List_reverse___redArg(v_a_94_);
return v___x_95_;
}
else
{
lean_object* v_head_96_; lean_object* v_tail_97_; lean_object* v___x_99_; uint8_t v_isShared_100_; uint8_t v_isSharedCheck_115_; 
v_head_96_ = lean_ctor_get(v_a_93_, 0);
v_tail_97_ = lean_ctor_get(v_a_93_, 1);
v_isSharedCheck_115_ = !lean_is_exclusive(v_a_93_);
if (v_isSharedCheck_115_ == 0)
{
v___x_99_ = v_a_93_;
v_isShared_100_ = v_isSharedCheck_115_;
goto v_resetjp_98_;
}
else
{
lean_inc(v_tail_97_);
lean_inc(v_head_96_);
lean_dec(v_a_93_);
v___x_99_ = lean_box(0);
v_isShared_100_ = v_isSharedCheck_115_;
goto v_resetjp_98_;
}
v_resetjp_98_:
{
lean_object* v_fst_101_; lean_object* v_snd_102_; lean_object* v___x_104_; uint8_t v_isShared_105_; uint8_t v_isSharedCheck_114_; 
v_fst_101_ = lean_ctor_get(v_head_96_, 0);
v_snd_102_ = lean_ctor_get(v_head_96_, 1);
v_isSharedCheck_114_ = !lean_is_exclusive(v_head_96_);
if (v_isSharedCheck_114_ == 0)
{
v___x_104_ = v_head_96_;
v_isShared_105_ = v_isSharedCheck_114_;
goto v_resetjp_103_;
}
else
{
lean_inc(v_snd_102_);
lean_inc(v_fst_101_);
lean_dec(v_head_96_);
v___x_104_ = lean_box(0);
v_isShared_105_ = v_isSharedCheck_114_;
goto v_resetjp_103_;
}
v_resetjp_103_:
{
lean_object* v___x_107_; 
lean_inc(v_head_92_);
if (v_isShared_100_ == 0)
{
lean_ctor_set(v___x_99_, 1, v_snd_102_);
lean_ctor_set(v___x_99_, 0, v_head_92_);
v___x_107_ = v___x_99_;
goto v_reusejp_106_;
}
else
{
lean_object* v_reuseFailAlloc_113_; 
v_reuseFailAlloc_113_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_113_, 0, v_head_92_);
lean_ctor_set(v_reuseFailAlloc_113_, 1, v_snd_102_);
v___x_107_ = v_reuseFailAlloc_113_;
goto v_reusejp_106_;
}
v_reusejp_106_:
{
lean_object* v___x_109_; 
if (v_isShared_105_ == 0)
{
lean_ctor_set(v___x_104_, 1, v___x_107_);
v___x_109_ = v___x_104_;
goto v_reusejp_108_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v_fst_101_);
lean_ctor_set(v_reuseFailAlloc_112_, 1, v___x_107_);
v___x_109_ = v_reuseFailAlloc_112_;
goto v_reusejp_108_;
}
v_reusejp_108_:
{
lean_object* v___x_110_; 
v___x_110_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_110_, 0, v___x_109_);
lean_ctor_set(v___x_110_, 1, v_a_94_);
v_a_93_ = v_tail_97_;
v_a_94_ = v___x_110_;
goto _start;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_pick___redArg(lean_object* v_x_116_){
_start:
{
if (lean_obj_tag(v_x_116_) == 0)
{
lean_object* v___x_117_; 
v___x_117_ = lean_box(0);
return v___x_117_;
}
else
{
lean_object* v_head_118_; lean_object* v_tail_119_; lean_object* v___x_121_; uint8_t v_isShared_122_; uint8_t v_isSharedCheck_130_; 
v_head_118_ = lean_ctor_get(v_x_116_, 0);
v_tail_119_ = lean_ctor_get(v_x_116_, 1);
v_isSharedCheck_130_ = !lean_is_exclusive(v_x_116_);
if (v_isSharedCheck_130_ == 0)
{
v___x_121_ = v_x_116_;
v_isShared_122_ = v_isSharedCheck_130_;
goto v_resetjp_120_;
}
else
{
lean_inc(v_tail_119_);
lean_inc(v_head_118_);
lean_dec(v_x_116_);
v___x_121_ = lean_box(0);
v_isShared_122_ = v_isSharedCheck_130_;
goto v_resetjp_120_;
}
v_resetjp_120_:
{
lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_128_; 
lean_inc(v_tail_119_);
lean_inc(v_head_118_);
v___x_123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_123_, 0, v_head_118_);
lean_ctor_set(v___x_123_, 1, v_tail_119_);
v___x_124_ = lp_IntegerBounds_Bounds_pick___redArg(v_tail_119_);
v___x_125_ = lean_box(0);
v___x_126_ = lp_IntegerBounds_List_mapTR_loop___at___00Bounds_pick_spec__0___redArg(v_head_118_, v___x_124_, v___x_125_);
if (v_isShared_122_ == 0)
{
lean_ctor_set(v___x_121_, 1, v___x_126_);
lean_ctor_set(v___x_121_, 0, v___x_123_);
v___x_128_ = v___x_121_;
goto v_reusejp_127_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v___x_123_);
lean_ctor_set(v_reuseFailAlloc_129_, 1, v___x_126_);
v___x_128_ = v_reuseFailAlloc_129_;
goto v_reusejp_127_;
}
v_reusejp_127_:
{
return v___x_128_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_pick(lean_object* v_00_u03b1_131_, lean_object* v_x_132_){
_start:
{
lean_object* v___x_133_; 
v___x_133_ = lp_IntegerBounds_Bounds_pick___redArg(v_x_132_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_List_mapTR_loop___at___00Bounds_pick_spec__0(lean_object* v_00_u03b1_134_, lean_object* v_head_135_, lean_object* v_a_136_, lean_object* v_a_137_){
_start:
{
lean_object* v___x_138_; 
v___x_138_ = lp_IntegerBounds_List_mapTR_loop___at___00Bounds_pick_spec__0___redArg(v_head_135_, v_a_136_, v_a_137_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Base_0__Bounds_pick_match__1_splitter___redArg(lean_object* v_x_139_, lean_object* v_h__1_140_, lean_object* v_h__2_141_){
_start:
{
if (lean_obj_tag(v_x_139_) == 0)
{
lean_object* v___x_142_; lean_object* v___x_143_; 
lean_dec(v_h__2_141_);
v___x_142_ = lean_box(0);
v___x_143_ = lean_apply_1(v_h__1_140_, v___x_142_);
return v___x_143_;
}
else
{
lean_object* v_head_144_; lean_object* v_tail_145_; lean_object* v___x_146_; 
lean_dec(v_h__1_140_);
v_head_144_ = lean_ctor_get(v_x_139_, 0);
lean_inc(v_head_144_);
v_tail_145_ = lean_ctor_get(v_x_139_, 1);
lean_inc(v_tail_145_);
lean_dec_ref_known(v_x_139_, 2);
v___x_146_ = lean_apply_2(v_h__2_141_, v_head_144_, v_tail_145_);
return v___x_146_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds___private_Records_Base_0__Bounds_pick_match__1_splitter(lean_object* v_00_u03b1_147_, lean_object* v_motive_148_, lean_object* v_x_149_, lean_object* v_h__1_150_, lean_object* v_h__2_151_){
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
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_ind(uint8_t v_p_157_){
_start:
{
if (v_p_157_ == 0)
{
lean_object* v___x_158_; 
v___x_158_ = lean_obj_once(&lp_IntegerBounds_List_sumTR___at___00Bounds_S_spec__1___closed__0, &lp_IntegerBounds_List_sumTR___at___00Bounds_S_spec__1___closed__0_once, _init_lp_IntegerBounds_List_sumTR___at___00Bounds_S_spec__1___closed__0);
return v___x_158_;
}
else
{
lean_object* v___x_159_; 
v___x_159_ = lean_obj_once(&lp_IntegerBounds_Bounds_one___redArg___closed__0, &lp_IntegerBounds_Bounds_one___redArg___closed__0_once, _init_lp_IntegerBounds_Bounds_one___redArg___closed__0);
return v___x_159_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_ind___boxed(lean_object* v_p_160_){
_start:
{
uint8_t v_p_boxed_161_; lean_object* v_res_162_; 
v_p_boxed_161_ = lean_unbox(v_p_160_);
v_res_162_ = lp_IntegerBounds_Bounds_ind(v_p_boxed_161_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_fall(lean_object* v_n_163_, lean_object* v_x_164_){
_start:
{
lean_object* v_zero_165_; uint8_t v_isZero_166_; 
v_zero_165_ = lean_unsigned_to_nat(0u);
v_isZero_166_ = lean_nat_dec_eq(v_x_164_, v_zero_165_);
if (v_isZero_166_ == 1)
{
lean_object* v___x_167_; 
lean_dec(v_n_163_);
v___x_167_ = lean_obj_once(&lp_IntegerBounds_Bounds_one___redArg___closed__0, &lp_IntegerBounds_Bounds_one___redArg___closed__0_once, _init_lp_IntegerBounds_Bounds_one___redArg___closed__0);
return v___x_167_;
}
else
{
lean_object* v_one_168_; lean_object* v_n_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
v_one_168_ = lean_unsigned_to_nat(1u);
v_n_169_ = lean_nat_sub(v_x_164_, v_one_168_);
lean_inc(v_n_163_);
v___x_170_ = lean_nat_to_int(v_n_163_);
v___x_171_ = lean_nat_sub(v_n_163_, v_one_168_);
lean_dec(v_n_163_);
v___x_172_ = lp_IntegerBounds_Bounds_fall(v___x_171_, v_n_169_);
lean_dec(v_n_169_);
v___x_173_ = lean_int_mul(v___x_170_, v___x_172_);
lean_dec(v___x_172_);
lean_dec(v___x_170_);
return v___x_173_;
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_fall___boxed(lean_object* v_n_174_, lean_object* v_x_175_){
_start:
{
lean_object* v_res_176_; 
v_res_176_ = lp_IntegerBounds_Bounds_fall(v_n_174_, v_x_175_);
lean_dec(v_x_175_);
return v_res_176_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_List_countP_go___at___00Bounds_agree_spec__0(lean_object* v_i_177_, lean_object* v_j_178_, lean_object* v_a_179_, lean_object* v_a_180_){
_start:
{
if (lean_obj_tag(v_a_179_) == 0)
{
lean_dec(v_j_178_);
lean_dec(v_i_177_);
return v_a_180_;
}
else
{
lean_object* v_head_181_; lean_object* v_tail_182_; lean_object* v___x_183_; lean_object* v___x_184_; uint8_t v___x_185_; 
v_head_181_ = lean_ctor_get(v_a_179_, 0);
lean_inc_n(v_head_181_, 2);
v_tail_182_ = lean_ctor_get(v_a_179_, 1);
lean_inc(v_tail_182_);
lean_dec_ref_known(v_a_179_, 2);
lean_inc(v_i_177_);
v___x_183_ = lean_apply_1(v_head_181_, v_i_177_);
lean_inc(v_j_178_);
v___x_184_ = lean_apply_1(v_head_181_, v_j_178_);
v___x_185_ = lean_nat_dec_eq(v___x_183_, v___x_184_);
lean_dec(v___x_184_);
lean_dec(v___x_183_);
if (v___x_185_ == 0)
{
v_a_179_ = v_tail_182_;
goto _start;
}
else
{
lean_object* v___x_187_; lean_object* v___x_188_; 
v___x_187_ = lean_unsigned_to_nat(1u);
v___x_188_ = lean_nat_add(v_a_180_, v___x_187_);
lean_dec(v_a_180_);
v_a_179_ = v_tail_182_;
v_a_180_ = v___x_188_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_agree(lean_object* v_cs_190_, lean_object* v_i_191_, lean_object* v_j_192_){
_start:
{
lean_object* v___x_193_; lean_object* v___x_194_; 
v___x_193_ = lean_unsigned_to_nat(0u);
v___x_194_ = lp_IntegerBounds_List_countP_go___at___00Bounds_agree_spec__0(v_i_191_, v_j_192_, v_cs_190_, v___x_193_);
return v___x_194_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_List_countP_go___at___00Bounds_dist_spec__0(lean_object* v_i_195_, lean_object* v_j_196_, lean_object* v_a_197_, lean_object* v_a_198_){
_start:
{
if (lean_obj_tag(v_a_197_) == 0)
{
lean_dec(v_j_196_);
lean_dec(v_i_195_);
return v_a_198_;
}
else
{
lean_object* v_head_199_; lean_object* v_tail_200_; lean_object* v___x_201_; lean_object* v___x_202_; uint8_t v___x_203_; 
v_head_199_ = lean_ctor_get(v_a_197_, 0);
lean_inc_n(v_head_199_, 2);
v_tail_200_ = lean_ctor_get(v_a_197_, 1);
lean_inc(v_tail_200_);
lean_dec_ref_known(v_a_197_, 2);
lean_inc(v_i_195_);
v___x_201_ = lean_apply_1(v_head_199_, v_i_195_);
lean_inc(v_j_196_);
v___x_202_ = lean_apply_1(v_head_199_, v_j_196_);
v___x_203_ = lean_nat_dec_eq(v___x_201_, v___x_202_);
lean_dec(v___x_202_);
lean_dec(v___x_201_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; lean_object* v___x_205_; 
v___x_204_ = lean_unsigned_to_nat(1u);
v___x_205_ = lean_nat_add(v_a_198_, v___x_204_);
lean_dec(v_a_198_);
v_a_197_ = v_tail_200_;
v_a_198_ = v___x_205_;
goto _start;
}
else
{
v_a_197_ = v_tail_200_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_dist(lean_object* v_cs_208_, lean_object* v_i_209_, lean_object* v_j_210_){
_start:
{
lean_object* v___x_211_; lean_object* v___x_212_; 
v___x_211_ = lean_unsigned_to_nat(0u);
v___x_212_ = lp_IntegerBounds_List_countP_go___at___00Bounds_dist_spec__0(v_i_209_, v_j_210_, v_cs_208_, v___x_211_);
return v___x_212_;
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_List_countP_go___at___00Bounds_wt_spec__0(lean_object* v_i_213_, lean_object* v_a_214_, lean_object* v_a_215_){
_start:
{
if (lean_obj_tag(v_a_214_) == 0)
{
lean_dec(v_i_213_);
return v_a_215_;
}
else
{
lean_object* v_head_216_; lean_object* v_tail_217_; lean_object* v___x_218_; lean_object* v___x_219_; uint8_t v___x_220_; 
v_head_216_ = lean_ctor_get(v_a_214_, 0);
lean_inc(v_head_216_);
v_tail_217_ = lean_ctor_get(v_a_214_, 1);
lean_inc(v_tail_217_);
lean_dec_ref_known(v_a_214_, 2);
lean_inc(v_i_213_);
v___x_218_ = lean_apply_1(v_head_216_, v_i_213_);
v___x_219_ = lean_unsigned_to_nat(1u);
v___x_220_ = lean_nat_dec_eq(v___x_218_, v___x_219_);
lean_dec(v___x_218_);
if (v___x_220_ == 0)
{
v_a_214_ = v_tail_217_;
goto _start;
}
else
{
lean_object* v___x_222_; 
v___x_222_ = lean_nat_add(v_a_215_, v___x_219_);
lean_dec(v_a_215_);
v_a_214_ = v_tail_217_;
v_a_215_ = v___x_222_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_IntegerBounds_Bounds_wt(lean_object* v_cs_224_, lean_object* v_i_225_){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_226_ = lean_unsigned_to_nat(0u);
v___x_227_ = lp_IntegerBounds_List_countP_go___at___00Bounds_wt_spec__0(v_i_225_, v_cs_224_, v___x_226_);
return v___x_227_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_IntegerBounds_Records_Base(uint8_t builtin) {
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

// Lean compiler output
// Module: Spectral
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
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Spectral_S_spec__1_spec__1_spec__2(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* lp_codes___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Spectral_S_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_List_foldrTR___at___00List_sumTR___at___00Spectral_S_spec__1_spec__1(lean_object*, lean_object*);
static lean_once_cell_t lp_codes_List_sumTR___at___00Spectral_S_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_codes_List_sumTR___at___00Spectral_S_spec__1___closed__0;
LEAN_EXPORT lean_object* lp_codes_List_sumTR___at___00Spectral_S_spec__1(lean_object*);
LEAN_EXPORT lean_object* lp_codes_List_mapTR_loop___at___00Spectral_S_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_S___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_S(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_List_mapTR_loop___at___00Spectral_S_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_codes_Spectral_bit___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_codes_Spectral_bit___closed__0;
LEAN_EXPORT lean_object* lp_codes_Spectral_bit(uint8_t);
LEAN_EXPORT lean_object* lp_codes_Spectral_bit___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_cell___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_cell___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_cell(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_cell___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_K(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_K___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_gram___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_gram___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_gram(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_gram___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_diff___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_diff(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes___private_Spectral_0__Spectral_K_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes___private_Spectral_0__Spectral_K_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes___private_Spectral_0__Spectral_K_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes___private_Spectral_0__Spectral_K_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_quad___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_quad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_quad___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_quad(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_wt___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_wt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_wt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_codes_Spectral_dist___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_dist___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_dist___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_dist(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_codes_Spectral_column___redArg(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_column___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_codes_Spectral_column(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_column___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_codes_Spectral_near___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_codes_Spectral_near___redArg___closed__0;
LEAN_EXPORT uint8_t lp_codes_Spectral_near___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_near___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_codes_Spectral_near(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_near___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_value___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_value___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_value(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_poly(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_poly___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_score___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_score___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes_Spectral_score(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_codes___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Spectral_S_spec__1_spec__1_spec__2(lean_object* v_as_1_, size_t v_i_2_, size_t v_stop_3_, lean_object* v_b_4_){
_start:
{
uint8_t v___x_5_; 
v___x_5_ = lean_usize_dec_eq(v_i_2_, v_stop_3_);
if (v___x_5_ == 0)
{
size_t v___x_6_; size_t v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_6_ = ((size_t)1ULL);
v___x_7_ = lean_usize_sub(v_i_2_, v___x_6_);
v___x_8_ = lean_array_uget_borrowed(v_as_1_, v___x_7_);
v___x_9_ = lean_int_add(v___x_8_, v_b_4_);
lean_dec(v_b_4_);
v_i_2_ = v___x_7_;
v_b_4_ = v___x_9_;
goto _start;
}
else
{
return v_b_4_;
}
}
}
LEAN_EXPORT lean_object* lp_codes___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Spectral_S_spec__1_spec__1_spec__2___boxed(lean_object* v_as_11_, lean_object* v_i_12_, lean_object* v_stop_13_, lean_object* v_b_14_){
_start:
{
size_t v_i_boxed_15_; size_t v_stop_boxed_16_; lean_object* v_res_17_; 
v_i_boxed_15_ = lean_unbox_usize(v_i_12_);
lean_dec(v_i_12_);
v_stop_boxed_16_ = lean_unbox_usize(v_stop_13_);
lean_dec(v_stop_13_);
v_res_17_ = lp_codes___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Spectral_S_spec__1_spec__1_spec__2(v_as_11_, v_i_boxed_15_, v_stop_boxed_16_, v_b_14_);
lean_dec_ref(v_as_11_);
return v_res_17_;
}
}
LEAN_EXPORT lean_object* lp_codes_List_foldrTR___at___00List_sumTR___at___00Spectral_S_spec__1_spec__1(lean_object* v_init_18_, lean_object* v_l_19_){
_start:
{
lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; uint8_t v___x_23_; 
v___x_20_ = lean_array_mk(v_l_19_);
v___x_21_ = lean_array_get_size(v___x_20_);
v___x_22_ = lean_unsigned_to_nat(0u);
v___x_23_ = lean_nat_dec_lt(v___x_22_, v___x_21_);
if (v___x_23_ == 0)
{
lean_dec_ref(v___x_20_);
return v_init_18_;
}
else
{
size_t v___x_24_; size_t v___x_25_; lean_object* v___x_26_; 
v___x_24_ = lean_usize_of_nat(v___x_21_);
v___x_25_ = ((size_t)0ULL);
v___x_26_ = lp_codes___private_Init_Data_Array_Basic_0__Array_foldrMUnsafe_fold___at___00List_foldrTR___at___00List_sumTR___at___00Spectral_S_spec__1_spec__1_spec__2(v___x_20_, v___x_24_, v___x_25_, v_init_18_);
lean_dec_ref(v___x_20_);
return v___x_26_;
}
}
}
static lean_object* _init_lp_codes_List_sumTR___at___00Spectral_S_spec__1___closed__0(void){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_27_ = lean_unsigned_to_nat(0u);
v___x_28_ = lean_nat_to_int(v___x_27_);
return v___x_28_;
}
}
LEAN_EXPORT lean_object* lp_codes_List_sumTR___at___00Spectral_S_spec__1(lean_object* v_l_29_){
_start:
{
lean_object* v___x_30_; lean_object* v___x_31_; 
v___x_30_ = lean_obj_once(&lp_codes_List_sumTR___at___00Spectral_S_spec__1___closed__0, &lp_codes_List_sumTR___at___00Spectral_S_spec__1___closed__0_once, _init_lp_codes_List_sumTR___at___00Spectral_S_spec__1___closed__0);
v___x_31_ = lp_codes_List_foldrTR___at___00List_sumTR___at___00Spectral_S_spec__1_spec__1(v___x_30_, v_l_29_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* lp_codes_List_mapTR_loop___at___00Spectral_S_spec__0___redArg(lean_object* v_f_32_, lean_object* v_a_33_, lean_object* v_a_34_){
_start:
{
if (lean_obj_tag(v_a_33_) == 0)
{
lean_object* v___x_35_; 
lean_dec_ref(v_f_32_);
v___x_35_ = l_List_reverse___redArg(v_a_34_);
return v___x_35_;
}
else
{
lean_object* v_head_36_; lean_object* v_tail_37_; lean_object* v___x_39_; uint8_t v_isShared_40_; uint8_t v_isSharedCheck_46_; 
v_head_36_ = lean_ctor_get(v_a_33_, 0);
v_tail_37_ = lean_ctor_get(v_a_33_, 1);
v_isSharedCheck_46_ = !lean_is_exclusive(v_a_33_);
if (v_isSharedCheck_46_ == 0)
{
v___x_39_ = v_a_33_;
v_isShared_40_ = v_isSharedCheck_46_;
goto v_resetjp_38_;
}
else
{
lean_inc(v_tail_37_);
lean_inc(v_head_36_);
lean_dec(v_a_33_);
v___x_39_ = lean_box(0);
v_isShared_40_ = v_isSharedCheck_46_;
goto v_resetjp_38_;
}
v_resetjp_38_:
{
lean_object* v___x_41_; lean_object* v___x_43_; 
lean_inc_ref(v_f_32_);
v___x_41_ = lean_apply_1(v_f_32_, v_head_36_);
if (v_isShared_40_ == 0)
{
lean_ctor_set(v___x_39_, 1, v_a_34_);
lean_ctor_set(v___x_39_, 0, v___x_41_);
v___x_43_ = v___x_39_;
goto v_reusejp_42_;
}
else
{
lean_object* v_reuseFailAlloc_45_; 
v_reuseFailAlloc_45_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_45_, 0, v___x_41_);
lean_ctor_set(v_reuseFailAlloc_45_, 1, v_a_34_);
v___x_43_ = v_reuseFailAlloc_45_;
goto v_reusejp_42_;
}
v_reusejp_42_:
{
v_a_33_ = v_tail_37_;
v_a_34_ = v___x_43_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_S___redArg(lean_object* v_xs_47_, lean_object* v_f_48_){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_49_ = lean_box(0);
v___x_50_ = lp_codes_List_mapTR_loop___at___00Spectral_S_spec__0___redArg(v_f_48_, v_xs_47_, v___x_49_);
v___x_51_ = lp_codes_List_sumTR___at___00Spectral_S_spec__1(v___x_50_);
return v___x_51_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_S(lean_object* v_00_u03b1_52_, lean_object* v_xs_53_, lean_object* v_f_54_){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = lp_codes_Spectral_S___redArg(v_xs_53_, v_f_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* lp_codes_List_mapTR_loop___at___00Spectral_S_spec__0(lean_object* v_00_u03b1_56_, lean_object* v_f_57_, lean_object* v_a_58_, lean_object* v_a_59_){
_start:
{
lean_object* v___x_60_; 
v___x_60_ = lp_codes_List_mapTR_loop___at___00Spectral_S_spec__0___redArg(v_f_57_, v_a_58_, v_a_59_);
return v___x_60_;
}
}
static lean_object* _init_lp_codes_Spectral_bit___closed__0(void){
_start:
{
lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_61_ = lean_unsigned_to_nat(1u);
v___x_62_ = lean_nat_to_int(v___x_61_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_bit(uint8_t v_b_63_){
_start:
{
if (v_b_63_ == 0)
{
lean_object* v___x_64_; 
v___x_64_ = lean_obj_once(&lp_codes_List_sumTR___at___00Spectral_S_spec__1___closed__0, &lp_codes_List_sumTR___at___00Spectral_S_spec__1___closed__0_once, _init_lp_codes_List_sumTR___at___00Spectral_S_spec__1___closed__0);
return v___x_64_;
}
else
{
lean_object* v___x_65_; 
v___x_65_ = lean_obj_once(&lp_codes_Spectral_bit___closed__0, &lp_codes_Spectral_bit___closed__0_once, _init_lp_codes_Spectral_bit___closed__0);
return v___x_65_;
}
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_bit___boxed(lean_object* v_b_66_){
_start:
{
uint8_t v_b_boxed_67_; lean_object* v_res_68_; 
v_b_boxed_67_ = lean_unbox(v_b_66_);
v_res_68_ = lp_codes_Spectral_bit(v_b_boxed_67_);
return v_res_68_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_cell___redArg(lean_object* v_x_69_, lean_object* v_y_70_, uint8_t v_i_71_, uint8_t v_j_72_, lean_object* v_p_73_){
_start:
{
uint8_t v___y_75_; lean_object* v___x_82_; 
lean_inc(v_p_73_);
v___x_82_ = lean_apply_1(v_x_69_, v_p_73_);
if (v_i_71_ == 0)
{
uint8_t v___x_83_; 
v___x_83_ = lean_unbox(v___x_82_);
if (v___x_83_ == 0)
{
uint8_t v___x_84_; 
v___x_84_ = 1;
v___y_75_ = v___x_84_;
goto v___jp_74_;
}
else
{
lean_object* v___x_85_; 
lean_dec(v_p_73_);
lean_dec_ref(v_y_70_);
v___x_85_ = lp_codes_Spectral_bit(v_i_71_);
return v___x_85_;
}
}
else
{
uint8_t v___x_86_; 
v___x_86_ = lean_unbox(v___x_82_);
if (v___x_86_ == 0)
{
uint8_t v___x_87_; lean_object* v___x_88_; 
lean_dec(v_p_73_);
lean_dec_ref(v_y_70_);
v___x_87_ = lean_unbox(v___x_82_);
v___x_88_ = lp_codes_Spectral_bit(v___x_87_);
return v___x_88_;
}
else
{
uint8_t v___x_89_; 
v___x_89_ = lean_unbox(v___x_82_);
v___y_75_ = v___x_89_;
goto v___jp_74_;
}
}
v___jp_74_:
{
lean_object* v___x_76_; 
v___x_76_ = lean_apply_1(v_y_70_, v_p_73_);
if (v_j_72_ == 0)
{
uint8_t v___x_77_; 
v___x_77_ = lean_unbox(v___x_76_);
if (v___x_77_ == 0)
{
lean_object* v___x_78_; 
v___x_78_ = lp_codes_Spectral_bit(v___y_75_);
return v___x_78_;
}
else
{
lean_object* v___x_79_; 
v___x_79_ = lp_codes_Spectral_bit(v_j_72_);
return v___x_79_;
}
}
else
{
uint8_t v___x_80_; lean_object* v___x_81_; 
v___x_80_ = lean_unbox(v___x_76_);
v___x_81_ = lp_codes_Spectral_bit(v___x_80_);
return v___x_81_;
}
}
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_cell___redArg___boxed(lean_object* v_x_90_, lean_object* v_y_91_, lean_object* v_i_92_, lean_object* v_j_93_, lean_object* v_p_94_){
_start:
{
uint8_t v_i_boxed_95_; uint8_t v_j_boxed_96_; lean_object* v_res_97_; 
v_i_boxed_95_ = lean_unbox(v_i_92_);
v_j_boxed_96_ = lean_unbox(v_j_93_);
v_res_97_ = lp_codes_Spectral_cell___redArg(v_x_90_, v_y_91_, v_i_boxed_95_, v_j_boxed_96_, v_p_94_);
return v_res_97_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_cell(lean_object* v_00_u03b1_98_, lean_object* v_x_99_, lean_object* v_y_100_, uint8_t v_i_101_, uint8_t v_j_102_, lean_object* v_p_103_){
_start:
{
lean_object* v___x_104_; 
v___x_104_ = lp_codes_Spectral_cell___redArg(v_x_99_, v_y_100_, v_i_101_, v_j_102_, v_p_103_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_cell___boxed(lean_object* v_00_u03b1_105_, lean_object* v_x_106_, lean_object* v_y_107_, lean_object* v_i_108_, lean_object* v_j_109_, lean_object* v_p_110_){
_start:
{
uint8_t v_i_boxed_111_; uint8_t v_j_boxed_112_; lean_object* v_res_113_; 
v_i_boxed_111_ = lean_unbox(v_i_108_);
v_j_boxed_112_ = lean_unbox(v_j_109_);
v_res_113_ = lp_codes_Spectral_cell(v_00_u03b1_105_, v_x_106_, v_y_107_, v_i_boxed_111_, v_j_boxed_112_, v_p_110_);
return v_res_113_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_K(lean_object* v_x_114_, lean_object* v_x_115_, lean_object* v_x_116_, lean_object* v_x_117_, lean_object* v_x_118_){
_start:
{
lean_object* v_zero_119_; uint8_t v_isZero_120_; 
v_zero_119_ = lean_unsigned_to_nat(0u);
v_isZero_120_ = lean_nat_dec_eq(v_x_114_, v_zero_119_);
if (v_isZero_120_ == 1)
{
lean_object* v___x_121_; 
v___x_121_ = lean_obj_once(&lp_codes_Spectral_bit___closed__0, &lp_codes_Spectral_bit___closed__0_once, _init_lp_codes_Spectral_bit___closed__0);
return v___x_121_;
}
else
{
lean_object* v_one_122_; lean_object* v_n_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v_one_122_ = lean_unsigned_to_nat(1u);
v_n_123_ = lean_nat_sub(v_x_114_, v_one_122_);
v___x_124_ = lean_int_mul(v_x_115_, v_x_118_);
v___x_125_ = lean_obj_once(&lp_codes_Spectral_bit___closed__0, &lp_codes_Spectral_bit___closed__0_once, _init_lp_codes_Spectral_bit___closed__0);
v___x_126_ = lean_int_sub(v_x_115_, v___x_125_);
v___x_127_ = lean_int_sub(v_x_118_, v___x_125_);
v___x_128_ = lp_codes_Spectral_K(v_n_123_, v___x_126_, v_x_116_, v_x_117_, v___x_127_);
lean_dec(v___x_127_);
lean_dec(v___x_126_);
v___x_129_ = lean_int_mul(v___x_124_, v___x_128_);
lean_dec(v___x_128_);
lean_dec(v___x_124_);
v___x_130_ = lean_int_mul(v_x_116_, v_x_117_);
v___x_131_ = lean_int_sub(v_x_116_, v___x_125_);
v___x_132_ = lean_int_sub(v_x_117_, v___x_125_);
v___x_133_ = lp_codes_Spectral_K(v_n_123_, v_x_115_, v___x_131_, v___x_132_, v_x_118_);
lean_dec(v___x_132_);
lean_dec(v___x_131_);
lean_dec(v_n_123_);
v___x_134_ = lean_int_mul(v___x_130_, v___x_133_);
lean_dec(v___x_133_);
lean_dec(v___x_130_);
v___x_135_ = lean_int_sub(v___x_129_, v___x_134_);
lean_dec(v___x_134_);
lean_dec(v___x_129_);
return v___x_135_;
}
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_K___boxed(lean_object* v_x_136_, lean_object* v_x_137_, lean_object* v_x_138_, lean_object* v_x_139_, lean_object* v_x_140_){
_start:
{
lean_object* v_res_141_; 
v_res_141_ = lp_codes_Spectral_K(v_x_136_, v_x_137_, v_x_138_, v_x_139_, v_x_140_);
lean_dec(v_x_140_);
lean_dec(v_x_139_);
lean_dec(v_x_138_);
lean_dec(v_x_137_);
lean_dec(v_x_136_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_gram___redArg(lean_object* v_j_142_, lean_object* v_ps_143_, lean_object* v_x_144_, lean_object* v_y_145_){
_start:
{
uint8_t v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; uint8_t v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; 
v___x_146_ = 1;
v___x_147_ = lean_box(v___x_146_);
v___x_148_ = lean_box(v___x_146_);
lean_inc_ref_n(v_y_145_, 3);
lean_inc_ref_n(v_x_144_, 3);
v___x_149_ = lean_alloc_closure((void*)(lp_codes_Spectral_cell___boxed), 6, 5);
lean_closure_set(v___x_149_, 0, lean_box(0));
lean_closure_set(v___x_149_, 1, v_x_144_);
lean_closure_set(v___x_149_, 2, v_y_145_);
lean_closure_set(v___x_149_, 3, v___x_147_);
lean_closure_set(v___x_149_, 4, v___x_148_);
lean_inc_n(v_ps_143_, 3);
v___x_150_ = lp_codes_Spectral_S___redArg(v_ps_143_, v___x_149_);
v___x_151_ = 0;
v___x_152_ = lean_box(v___x_146_);
v___x_153_ = lean_box(v___x_151_);
v___x_154_ = lean_alloc_closure((void*)(lp_codes_Spectral_cell___boxed), 6, 5);
lean_closure_set(v___x_154_, 0, lean_box(0));
lean_closure_set(v___x_154_, 1, v_x_144_);
lean_closure_set(v___x_154_, 2, v_y_145_);
lean_closure_set(v___x_154_, 3, v___x_152_);
lean_closure_set(v___x_154_, 4, v___x_153_);
v___x_155_ = lp_codes_Spectral_S___redArg(v_ps_143_, v___x_154_);
v___x_156_ = lean_box(v___x_151_);
v___x_157_ = lean_box(v___x_146_);
v___x_158_ = lean_alloc_closure((void*)(lp_codes_Spectral_cell___boxed), 6, 5);
lean_closure_set(v___x_158_, 0, lean_box(0));
lean_closure_set(v___x_158_, 1, v_x_144_);
lean_closure_set(v___x_158_, 2, v_y_145_);
lean_closure_set(v___x_158_, 3, v___x_156_);
lean_closure_set(v___x_158_, 4, v___x_157_);
v___x_159_ = lp_codes_Spectral_S___redArg(v_ps_143_, v___x_158_);
v___x_160_ = lean_box(v___x_151_);
v___x_161_ = lean_box(v___x_151_);
v___x_162_ = lean_alloc_closure((void*)(lp_codes_Spectral_cell___boxed), 6, 5);
lean_closure_set(v___x_162_, 0, lean_box(0));
lean_closure_set(v___x_162_, 1, v_x_144_);
lean_closure_set(v___x_162_, 2, v_y_145_);
lean_closure_set(v___x_162_, 3, v___x_160_);
lean_closure_set(v___x_162_, 4, v___x_161_);
v___x_163_ = lp_codes_Spectral_S___redArg(v_ps_143_, v___x_162_);
v___x_164_ = lp_codes_Spectral_K(v_j_142_, v___x_150_, v___x_155_, v___x_159_, v___x_163_);
lean_dec(v___x_163_);
lean_dec(v___x_159_);
lean_dec(v___x_155_);
lean_dec(v___x_150_);
return v___x_164_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_gram___redArg___boxed(lean_object* v_j_165_, lean_object* v_ps_166_, lean_object* v_x_167_, lean_object* v_y_168_){
_start:
{
lean_object* v_res_169_; 
v_res_169_ = lp_codes_Spectral_gram___redArg(v_j_165_, v_ps_166_, v_x_167_, v_y_168_);
lean_dec(v_j_165_);
return v_res_169_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_gram(lean_object* v_00_u03b1_170_, lean_object* v_j_171_, lean_object* v_ps_172_, lean_object* v_x_173_, lean_object* v_y_174_){
_start:
{
lean_object* v___x_175_; 
v___x_175_ = lp_codes_Spectral_gram___redArg(v_j_171_, v_ps_172_, v_x_173_, v_y_174_);
return v___x_175_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_gram___boxed(lean_object* v_00_u03b1_176_, lean_object* v_j_177_, lean_object* v_ps_178_, lean_object* v_x_179_, lean_object* v_y_180_){
_start:
{
lean_object* v_res_181_; 
v_res_181_ = lp_codes_Spectral_gram(v_00_u03b1_176_, v_j_177_, v_ps_178_, v_x_179_, v_y_180_);
lean_dec(v_j_177_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_diff___redArg(lean_object* v_p_182_, lean_object* v_q_183_, lean_object* v_x_184_){
_start:
{
lean_object* v___x_185_; uint8_t v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; uint8_t v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; 
lean_inc_ref(v_x_184_);
v___x_185_ = lean_apply_1(v_x_184_, v_p_182_);
v___x_186_ = lean_unbox(v___x_185_);
v___x_187_ = lp_codes_Spectral_bit(v___x_186_);
v___x_188_ = lean_apply_1(v_x_184_, v_q_183_);
v___x_189_ = lean_unbox(v___x_188_);
v___x_190_ = lp_codes_Spectral_bit(v___x_189_);
v___x_191_ = lean_int_sub(v___x_187_, v___x_190_);
lean_dec(v___x_190_);
lean_dec(v___x_187_);
return v___x_191_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_diff(lean_object* v_00_u03b1_192_, lean_object* v_p_193_, lean_object* v_q_194_, lean_object* v_x_195_){
_start:
{
lean_object* v___x_196_; 
v___x_196_ = lp_codes_Spectral_diff___redArg(v_p_193_, v_q_194_, v_x_195_);
return v___x_196_;
}
}
LEAN_EXPORT lean_object* lp_codes___private_Spectral_0__Spectral_K_match__1_splitter___redArg(lean_object* v_x_197_, lean_object* v_x_198_, lean_object* v_x_199_, lean_object* v_x_200_, lean_object* v_x_201_, lean_object* v_h__1_202_, lean_object* v_h__2_203_){
_start:
{
lean_object* v_zero_204_; uint8_t v_isZero_205_; 
v_zero_204_ = lean_unsigned_to_nat(0u);
v_isZero_205_ = lean_nat_dec_eq(v_x_197_, v_zero_204_);
if (v_isZero_205_ == 1)
{
lean_object* v___x_206_; 
lean_dec(v_h__2_203_);
v___x_206_ = lean_apply_4(v_h__1_202_, v_x_198_, v_x_199_, v_x_200_, v_x_201_);
return v___x_206_;
}
else
{
lean_object* v_one_207_; lean_object* v_n_208_; lean_object* v___x_209_; 
lean_dec(v_h__1_202_);
v_one_207_ = lean_unsigned_to_nat(1u);
v_n_208_ = lean_nat_sub(v_x_197_, v_one_207_);
v___x_209_ = lean_apply_5(v_h__2_203_, v_n_208_, v_x_198_, v_x_199_, v_x_200_, v_x_201_);
return v___x_209_;
}
}
}
LEAN_EXPORT lean_object* lp_codes___private_Spectral_0__Spectral_K_match__1_splitter___redArg___boxed(lean_object* v_x_210_, lean_object* v_x_211_, lean_object* v_x_212_, lean_object* v_x_213_, lean_object* v_x_214_, lean_object* v_h__1_215_, lean_object* v_h__2_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = lp_codes___private_Spectral_0__Spectral_K_match__1_splitter___redArg(v_x_210_, v_x_211_, v_x_212_, v_x_213_, v_x_214_, v_h__1_215_, v_h__2_216_);
lean_dec(v_x_210_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* lp_codes___private_Spectral_0__Spectral_K_match__1_splitter(lean_object* v_motive_218_, lean_object* v_x_219_, lean_object* v_x_220_, lean_object* v_x_221_, lean_object* v_x_222_, lean_object* v_x_223_, lean_object* v_h__1_224_, lean_object* v_h__2_225_){
_start:
{
lean_object* v_zero_226_; uint8_t v_isZero_227_; 
v_zero_226_ = lean_unsigned_to_nat(0u);
v_isZero_227_ = lean_nat_dec_eq(v_x_219_, v_zero_226_);
if (v_isZero_227_ == 1)
{
lean_object* v___x_228_; 
lean_dec(v_h__2_225_);
v___x_228_ = lean_apply_4(v_h__1_224_, v_x_220_, v_x_221_, v_x_222_, v_x_223_);
return v___x_228_;
}
else
{
lean_object* v_one_229_; lean_object* v_n_230_; lean_object* v___x_231_; 
lean_dec(v_h__1_224_);
v_one_229_ = lean_unsigned_to_nat(1u);
v_n_230_ = lean_nat_sub(v_x_219_, v_one_229_);
v___x_231_ = lean_apply_5(v_h__2_225_, v_n_230_, v_x_220_, v_x_221_, v_x_222_, v_x_223_);
return v___x_231_;
}
}
}
LEAN_EXPORT lean_object* lp_codes___private_Spectral_0__Spectral_K_match__1_splitter___boxed(lean_object* v_motive_232_, lean_object* v_x_233_, lean_object* v_x_234_, lean_object* v_x_235_, lean_object* v_x_236_, lean_object* v_x_237_, lean_object* v_h__1_238_, lean_object* v_h__2_239_){
_start:
{
lean_object* v_res_240_; 
v_res_240_ = lp_codes___private_Spectral_0__Spectral_K_match__1_splitter(v_motive_232_, v_x_233_, v_x_234_, v_x_235_, v_x_236_, v_x_237_, v_h__1_238_, v_h__2_239_);
lean_dec(v_x_233_);
return v_res_240_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_quad___redArg___lam__0(lean_object* v_v_241_, lean_object* v_x_242_, lean_object* v_G_243_, lean_object* v_y_244_){
_start:
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; 
lean_inc_ref(v_v_241_);
lean_inc(v_x_242_);
v___x_245_ = lean_apply_1(v_v_241_, v_x_242_);
lean_inc(v_y_244_);
v___x_246_ = lean_apply_1(v_v_241_, v_y_244_);
v___x_247_ = lean_int_mul(v___x_245_, v___x_246_);
lean_dec(v___x_246_);
lean_dec(v___x_245_);
v___x_248_ = lean_apply_2(v_G_243_, v_x_242_, v_y_244_);
v___x_249_ = lean_int_mul(v___x_247_, v___x_248_);
lean_dec(v___x_248_);
lean_dec(v___x_247_);
return v___x_249_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_quad___redArg___lam__1(lean_object* v_v_250_, lean_object* v_G_251_, lean_object* v_xs_252_, lean_object* v_x_253_){
_start:
{
lean_object* v___f_254_; lean_object* v___x_255_; 
v___f_254_ = lean_alloc_closure((void*)(lp_codes_Spectral_quad___redArg___lam__0), 4, 3);
lean_closure_set(v___f_254_, 0, v_v_250_);
lean_closure_set(v___f_254_, 1, v_x_253_);
lean_closure_set(v___f_254_, 2, v_G_251_);
v___x_255_ = lp_codes_Spectral_S___redArg(v_xs_252_, v___f_254_);
return v___x_255_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_quad___redArg(lean_object* v_xs_256_, lean_object* v_v_257_, lean_object* v_G_258_){
_start:
{
lean_object* v___f_259_; lean_object* v___x_260_; 
lean_inc(v_xs_256_);
v___f_259_ = lean_alloc_closure((void*)(lp_codes_Spectral_quad___redArg___lam__1), 4, 3);
lean_closure_set(v___f_259_, 0, v_v_257_);
lean_closure_set(v___f_259_, 1, v_G_258_);
lean_closure_set(v___f_259_, 2, v_xs_256_);
v___x_260_ = lp_codes_Spectral_S___redArg(v_xs_256_, v___f_259_);
return v___x_260_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_quad(lean_object* v_00_u03b2_261_, lean_object* v_xs_262_, lean_object* v_v_263_, lean_object* v_G_264_){
_start:
{
lean_object* v___x_265_; 
v___x_265_ = lp_codes_Spectral_quad___redArg(v_xs_262_, v_v_263_, v_G_264_);
return v___x_265_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_wt___redArg___lam__0(lean_object* v_x_266_, lean_object* v_p_267_){
_start:
{
lean_object* v___x_268_; uint8_t v___x_269_; lean_object* v___x_270_; 
v___x_268_ = lean_apply_1(v_x_266_, v_p_267_);
v___x_269_ = lean_unbox(v___x_268_);
v___x_270_ = lp_codes_Spectral_bit(v___x_269_);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_wt___redArg(lean_object* v_ps_271_, lean_object* v_x_272_){
_start:
{
lean_object* v___f_273_; lean_object* v___x_274_; 
v___f_273_ = lean_alloc_closure((void*)(lp_codes_Spectral_wt___redArg___lam__0), 2, 1);
lean_closure_set(v___f_273_, 0, v_x_272_);
v___x_274_ = lp_codes_Spectral_S___redArg(v_ps_271_, v___f_273_);
return v___x_274_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_wt(lean_object* v_00_u03b1_275_, lean_object* v_ps_276_, lean_object* v_x_277_){
_start:
{
lean_object* v___x_278_; 
v___x_278_ = lp_codes_Spectral_wt___redArg(v_ps_276_, v_x_277_);
return v___x_278_;
}
}
LEAN_EXPORT uint8_t lp_codes_Spectral_dist___redArg___lam__0(lean_object* v_x_279_, lean_object* v_y_280_, lean_object* v_p_281_){
_start:
{
lean_object* v___x_282_; lean_object* v___x_283_; uint8_t v___x_284_; 
lean_inc(v_p_281_);
v___x_282_ = lean_apply_1(v_x_279_, v_p_281_);
v___x_283_ = lean_apply_1(v_y_280_, v_p_281_);
v___x_284_ = lean_unbox(v___x_283_);
if (v___x_284_ == 0)
{
uint8_t v___x_285_; 
v___x_285_ = lean_unbox(v___x_282_);
return v___x_285_;
}
else
{
uint8_t v___x_286_; 
v___x_286_ = lean_unbox(v___x_282_);
if (v___x_286_ == 0)
{
uint8_t v___x_287_; 
v___x_287_ = lean_unbox(v___x_283_);
return v___x_287_;
}
else
{
uint8_t v___x_288_; 
v___x_288_ = 0;
return v___x_288_;
}
}
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_dist___redArg___lam__0___boxed(lean_object* v_x_289_, lean_object* v_y_290_, lean_object* v_p_291_){
_start:
{
uint8_t v_res_292_; lean_object* v_r_293_; 
v_res_292_ = lp_codes_Spectral_dist___redArg___lam__0(v_x_289_, v_y_290_, v_p_291_);
v_r_293_ = lean_box(v_res_292_);
return v_r_293_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_dist___redArg(lean_object* v_ps_294_, lean_object* v_x_295_, lean_object* v_y_296_){
_start:
{
lean_object* v___f_297_; lean_object* v___x_298_; 
v___f_297_ = lean_alloc_closure((void*)(lp_codes_Spectral_dist___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_297_, 0, v_x_295_);
lean_closure_set(v___f_297_, 1, v_y_296_);
v___x_298_ = lp_codes_Spectral_wt___redArg(v_ps_294_, v___f_297_);
return v___x_298_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_dist(lean_object* v_00_u03b1_299_, lean_object* v_ps_300_, lean_object* v_x_301_, lean_object* v_y_302_){
_start:
{
lean_object* v___x_303_; 
v___x_303_ = lp_codes_Spectral_dist___redArg(v_ps_300_, v_x_301_, v_y_302_);
return v___x_303_;
}
}
LEAN_EXPORT uint8_t lp_codes_Spectral_column___redArg(lean_object* v_p_304_, uint8_t v_t_305_, lean_object* v_x_306_){
_start:
{
lean_object* v___x_307_; 
v___x_307_ = lean_apply_1(v_x_306_, v_p_304_);
if (v_t_305_ == 0)
{
uint8_t v___x_308_; 
v___x_308_ = lean_unbox(v___x_307_);
if (v___x_308_ == 0)
{
uint8_t v___x_309_; 
v___x_309_ = 1;
return v___x_309_;
}
else
{
return v_t_305_;
}
}
else
{
uint8_t v___x_310_; 
v___x_310_ = lean_unbox(v___x_307_);
return v___x_310_;
}
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_column___redArg___boxed(lean_object* v_p_311_, lean_object* v_t_312_, lean_object* v_x_313_){
_start:
{
uint8_t v_t_boxed_314_; uint8_t v_res_315_; lean_object* v_r_316_; 
v_t_boxed_314_ = lean_unbox(v_t_312_);
v_res_315_ = lp_codes_Spectral_column___redArg(v_p_311_, v_t_boxed_314_, v_x_313_);
v_r_316_ = lean_box(v_res_315_);
return v_r_316_;
}
}
LEAN_EXPORT uint8_t lp_codes_Spectral_column(lean_object* v_00_u03b1_317_, lean_object* v_p_318_, uint8_t v_t_319_, lean_object* v_x_320_){
_start:
{
uint8_t v___x_321_; 
v___x_321_ = lp_codes_Spectral_column___redArg(v_p_318_, v_t_319_, v_x_320_);
return v___x_321_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_column___boxed(lean_object* v_00_u03b1_322_, lean_object* v_p_323_, lean_object* v_t_324_, lean_object* v_x_325_){
_start:
{
uint8_t v_t_boxed_326_; uint8_t v_res_327_; lean_object* v_r_328_; 
v_t_boxed_326_ = lean_unbox(v_t_324_);
v_res_327_ = lp_codes_Spectral_column(v_00_u03b1_322_, v_p_323_, v_t_boxed_326_, v_x_325_);
v_r_328_ = lean_box(v_res_327_);
return v_r_328_;
}
}
static lean_object* _init_lp_codes_Spectral_near___redArg___closed__0(void){
_start:
{
lean_object* v___x_329_; lean_object* v___x_330_; 
v___x_329_ = lean_unsigned_to_nat(10u);
v___x_330_ = lean_nat_to_int(v___x_329_);
return v___x_330_;
}
}
LEAN_EXPORT uint8_t lp_codes_Spectral_near___redArg(lean_object* v_ps_331_, lean_object* v_x_332_, lean_object* v_y_333_){
_start:
{
lean_object* v___x_334_; lean_object* v___x_335_; uint8_t v___x_336_; 
v___x_334_ = lp_codes_Spectral_dist___redArg(v_ps_331_, v_x_332_, v_y_333_);
v___x_335_ = lean_obj_once(&lp_codes_Spectral_near___redArg___closed__0, &lp_codes_Spectral_near___redArg___closed__0_once, _init_lp_codes_Spectral_near___redArg___closed__0);
v___x_336_ = lean_int_dec_eq(v___x_334_, v___x_335_);
lean_dec(v___x_334_);
return v___x_336_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_near___redArg___boxed(lean_object* v_ps_337_, lean_object* v_x_338_, lean_object* v_y_339_){
_start:
{
uint8_t v_res_340_; lean_object* v_r_341_; 
v_res_340_ = lp_codes_Spectral_near___redArg(v_ps_337_, v_x_338_, v_y_339_);
v_r_341_ = lean_box(v_res_340_);
return v_r_341_;
}
}
LEAN_EXPORT uint8_t lp_codes_Spectral_near(lean_object* v_00_u03b1_342_, lean_object* v_ps_343_, lean_object* v_x_344_, lean_object* v_y_345_){
_start:
{
uint8_t v___x_346_; 
v___x_346_ = lp_codes_Spectral_near___redArg(v_ps_343_, v_x_344_, v_y_345_);
return v___x_346_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_near___boxed(lean_object* v_00_u03b1_347_, lean_object* v_ps_348_, lean_object* v_x_349_, lean_object* v_y_350_){
_start:
{
uint8_t v_res_351_; lean_object* v_r_352_; 
v_res_351_ = lp_codes_Spectral_near(v_00_u03b1_347_, v_ps_348_, v_x_349_, v_y_350_);
v_r_352_ = lean_box(v_res_351_);
return v_r_352_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_value___lam__0(lean_object* v_a_353_, lean_object* v_b_354_, lean_object* v_c_355_, lean_object* v_d_356_, lean_object* v_t_357_){
_start:
{
lean_object* v_fst_358_; lean_object* v_snd_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; 
v_fst_358_ = lean_ctor_get(v_t_357_, 0);
lean_inc(v_fst_358_);
v_snd_359_ = lean_ctor_get(v_t_357_, 1);
lean_inc(v_snd_359_);
lean_dec_ref(v_t_357_);
v___x_360_ = lean_nat_to_int(v_snd_359_);
v___x_361_ = lp_codes_Spectral_K(v_fst_358_, v_a_353_, v_b_354_, v_c_355_, v_d_356_);
lean_dec(v_fst_358_);
v___x_362_ = lean_int_mul(v___x_360_, v___x_361_);
lean_dec(v___x_361_);
lean_dec(v___x_360_);
return v___x_362_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_value___lam__0___boxed(lean_object* v_a_363_, lean_object* v_b_364_, lean_object* v_c_365_, lean_object* v_d_366_, lean_object* v_t_367_){
_start:
{
lean_object* v_res_368_; 
v_res_368_ = lp_codes_Spectral_value___lam__0(v_a_363_, v_b_364_, v_c_365_, v_d_366_, v_t_367_);
lean_dec(v_d_366_);
lean_dec(v_c_365_);
lean_dec(v_b_364_);
lean_dec(v_a_363_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_value(lean_object* v_cs_369_, lean_object* v_a_370_, lean_object* v_b_371_, lean_object* v_c_372_, lean_object* v_d_373_){
_start:
{
lean_object* v___f_374_; lean_object* v___x_375_; 
v___f_374_ = lean_alloc_closure((void*)(lp_codes_Spectral_value___lam__0___boxed), 5, 4);
lean_closure_set(v___f_374_, 0, v_a_370_);
lean_closure_set(v___f_374_, 1, v_b_371_);
lean_closure_set(v___f_374_, 2, v_c_372_);
lean_closure_set(v___f_374_, 3, v_d_373_);
v___x_375_ = lp_codes_Spectral_S___redArg(v_cs_369_, v___f_374_);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_poly(lean_object* v_cs_376_, lean_object* v_n_377_, lean_object* v_w_378_, lean_object* v_i_379_){
_start:
{
lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; 
v___x_380_ = lean_int_sub(v_w_378_, v_i_379_);
v___x_381_ = lean_int_sub(v_n_377_, v_w_378_);
v___x_382_ = lean_int_sub(v___x_381_, v_i_379_);
lean_dec(v___x_381_);
lean_inc(v_i_379_);
v___x_383_ = lp_codes_Spectral_value(v_cs_376_, v___x_380_, v_i_379_, v_i_379_, v___x_382_);
return v___x_383_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_poly___boxed(lean_object* v_cs_384_, lean_object* v_n_385_, lean_object* v_w_386_, lean_object* v_i_387_){
_start:
{
lean_object* v_res_388_; 
v_res_388_ = lp_codes_Spectral_poly(v_cs_384_, v_n_385_, v_w_386_, v_i_387_);
lean_dec(v_w_386_);
lean_dec(v_n_385_);
return v_res_388_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_score___redArg___lam__0(lean_object* v_ps_389_, lean_object* v_x_390_, lean_object* v_y_391_, lean_object* v_t_392_){
_start:
{
lean_object* v_fst_393_; lean_object* v_snd_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v_fst_393_ = lean_ctor_get(v_t_392_, 0);
lean_inc(v_fst_393_);
v_snd_394_ = lean_ctor_get(v_t_392_, 1);
lean_inc(v_snd_394_);
lean_dec_ref(v_t_392_);
v___x_395_ = lean_nat_to_int(v_snd_394_);
v___x_396_ = lp_codes_Spectral_gram___redArg(v_fst_393_, v_ps_389_, v_x_390_, v_y_391_);
lean_dec(v_fst_393_);
v___x_397_ = lean_int_mul(v___x_395_, v___x_396_);
lean_dec(v___x_396_);
lean_dec(v___x_395_);
return v___x_397_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_score___redArg(lean_object* v_cs_398_, lean_object* v_ps_399_, lean_object* v_x_400_, lean_object* v_y_401_){
_start:
{
lean_object* v___f_402_; lean_object* v___x_403_; 
v___f_402_ = lean_alloc_closure((void*)(lp_codes_Spectral_score___redArg___lam__0), 4, 3);
lean_closure_set(v___f_402_, 0, v_ps_399_);
lean_closure_set(v___f_402_, 1, v_x_400_);
lean_closure_set(v___f_402_, 2, v_y_401_);
v___x_403_ = lp_codes_Spectral_S___redArg(v_cs_398_, v___f_402_);
return v___x_403_;
}
}
LEAN_EXPORT lean_object* lp_codes_Spectral_score(lean_object* v_00_u03b1_404_, lean_object* v_cs_405_, lean_object* v_ps_406_, lean_object* v_x_407_, lean_object* v_y_408_){
_start:
{
lean_object* v___x_409_; 
v___x_409_ = lp_codes_Spectral_score___redArg(v_cs_405_, v_ps_406_, v_x_407_, v_y_408_);
return v___x_409_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_codes_Spectral(uint8_t builtin) {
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

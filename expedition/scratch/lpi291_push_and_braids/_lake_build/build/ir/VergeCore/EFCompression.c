// Lean compiler output
// Module: VergeCore.EFCompression
// Imports: public import Init public meta import Init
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
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_instDecidableEqEFCompressionSpec_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instDecidableEqEFCompressionSpec_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_instDecidableEqEFCompressionSpec(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instDecidableEqEFCompressionSpec___boxed(lean_object*, lean_object*);
static const lean_string_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__0 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__0_value;
static const lean_string_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "kBase"};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__1 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__1_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__1_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__2 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__2_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__2_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__3 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__3_value;
static const lean_string_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__4 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__4_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__4_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__5 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__5_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__3_value),((lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__5_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__6 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__6_value;
static lean_once_cell_t lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__7;
static const lean_string_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__8 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__8_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__8_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__9 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__9_value;
static const lean_string_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "kDef"};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__10 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__10_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__10_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__11 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__11_value;
static lean_once_cell_t lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__12;
static const lean_string_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "kFact"};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__13 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__13_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__13_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__14 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__14_value;
static const lean_string_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__15 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__15_value;
static lean_once_cell_t lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__16;
static lean_once_cell_t lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__17;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__0_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__18 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__18_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__15_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__19 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__19_value;
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object lp_VergeCore_VergeCore_instReprEFCompressionSpec___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec___closed__0 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec___closed__0_value;
LEAN_EXPORT const lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec = (const lean_object*)&lp_VergeCore_VergeCore_instReprEFCompressionSpec___closed__0_value;
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_efDeltaK(lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_efDeltaK___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_instDecidableEqEFCompressionSpec_decEq(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
lean_object* v_kBase_3_; lean_object* v_kDef_4_; lean_object* v_kFact_5_; lean_object* v_kBase_6_; lean_object* v_kDef_7_; lean_object* v_kFact_8_; uint8_t v___x_9_; 
v_kBase_3_ = lean_ctor_get(v_x_1_, 0);
v_kDef_4_ = lean_ctor_get(v_x_1_, 1);
v_kFact_5_ = lean_ctor_get(v_x_1_, 2);
v_kBase_6_ = lean_ctor_get(v_x_2_, 0);
v_kDef_7_ = lean_ctor_get(v_x_2_, 1);
v_kFact_8_ = lean_ctor_get(v_x_2_, 2);
v___x_9_ = lean_nat_dec_eq(v_kBase_3_, v_kBase_6_);
if (v___x_9_ == 0)
{
return v___x_9_;
}
else
{
uint8_t v___x_10_; 
v___x_10_ = lean_nat_dec_eq(v_kDef_4_, v_kDef_7_);
if (v___x_10_ == 0)
{
return v___x_10_;
}
else
{
uint8_t v___x_11_; 
v___x_11_ = lean_nat_dec_eq(v_kFact_5_, v_kFact_8_);
return v___x_11_;
}
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instDecidableEqEFCompressionSpec_decEq___boxed(lean_object* v_x_12_, lean_object* v_x_13_){
_start:
{
uint8_t v_res_14_; lean_object* v_r_15_; 
v_res_14_ = lp_VergeCore_VergeCore_instDecidableEqEFCompressionSpec_decEq(v_x_12_, v_x_13_);
lean_dec_ref(v_x_13_);
lean_dec_ref(v_x_12_);
v_r_15_ = lean_box(v_res_14_);
return v_r_15_;
}
}
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_instDecidableEqEFCompressionSpec(lean_object* v_x_16_, lean_object* v_x_17_){
_start:
{
uint8_t v___x_18_; 
v___x_18_ = lp_VergeCore_VergeCore_instDecidableEqEFCompressionSpec_decEq(v_x_16_, v_x_17_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instDecidableEqEFCompressionSpec___boxed(lean_object* v_x_19_, lean_object* v_x_20_){
_start:
{
uint8_t v_res_21_; lean_object* v_r_22_; 
v_res_21_ = lp_VergeCore_VergeCore_instDecidableEqEFCompressionSpec(v_x_19_, v_x_20_);
lean_dec_ref(v_x_20_);
lean_dec_ref(v_x_19_);
v_r_22_ = lean_box(v_res_21_);
return v_r_22_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_36_; lean_object* v___x_37_; 
v___x_36_ = lean_unsigned_to_nat(9u);
v___x_37_ = lean_nat_to_int(v___x_36_);
return v___x_37_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__12(void){
_start:
{
lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_44_ = lean_unsigned_to_nat(8u);
v___x_45_ = lean_nat_to_int(v___x_44_);
return v___x_45_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__16(void){
_start:
{
lean_object* v___x_50_; lean_object* v___x_51_; 
v___x_50_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__0));
v___x_51_ = lean_string_length(v___x_50_);
return v___x_51_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__17(void){
_start:
{
lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_52_ = lean_obj_once(&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__16, &lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__16_once, _init_lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__16);
v___x_53_ = lean_nat_to_int(v___x_52_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg(lean_object* v_x_58_){
_start:
{
lean_object* v_kBase_59_; lean_object* v_kDef_60_; lean_object* v_kFact_61_; lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; uint8_t v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; 
v_kBase_59_ = lean_ctor_get(v_x_58_, 0);
lean_inc(v_kBase_59_);
v_kDef_60_ = lean_ctor_get(v_x_58_, 1);
lean_inc(v_kDef_60_);
v_kFact_61_ = lean_ctor_get(v_x_58_, 2);
lean_inc(v_kFact_61_);
lean_dec_ref(v_x_58_);
v___x_62_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__5));
v___x_63_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__6));
v___x_64_ = lean_obj_once(&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__7, &lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__7_once, _init_lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__7);
v___x_65_ = l_Nat_reprFast(v_kBase_59_);
v___x_66_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_66_, 0, v___x_65_);
v___x_67_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_67_, 0, v___x_64_);
lean_ctor_set(v___x_67_, 1, v___x_66_);
v___x_68_ = 0;
v___x_69_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_69_, 0, v___x_67_);
lean_ctor_set_uint8(v___x_69_, sizeof(void*)*1, v___x_68_);
v___x_70_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_70_, 0, v___x_63_);
lean_ctor_set(v___x_70_, 1, v___x_69_);
v___x_71_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__9));
v___x_72_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_72_, 0, v___x_70_);
lean_ctor_set(v___x_72_, 1, v___x_71_);
v___x_73_ = lean_box(1);
v___x_74_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_74_, 0, v___x_72_);
lean_ctor_set(v___x_74_, 1, v___x_73_);
v___x_75_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__11));
v___x_76_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_74_);
lean_ctor_set(v___x_76_, 1, v___x_75_);
v___x_77_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_77_, 0, v___x_76_);
lean_ctor_set(v___x_77_, 1, v___x_62_);
v___x_78_ = lean_obj_once(&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__12, &lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__12_once, _init_lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__12);
v___x_79_ = l_Nat_reprFast(v_kDef_60_);
v___x_80_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_80_, 0, v___x_79_);
v___x_81_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_81_, 0, v___x_78_);
lean_ctor_set(v___x_81_, 1, v___x_80_);
v___x_82_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_82_, 0, v___x_81_);
lean_ctor_set_uint8(v___x_82_, sizeof(void*)*1, v___x_68_);
v___x_83_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_83_, 0, v___x_77_);
lean_ctor_set(v___x_83_, 1, v___x_82_);
v___x_84_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_84_, 0, v___x_83_);
lean_ctor_set(v___x_84_, 1, v___x_71_);
v___x_85_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_85_, 0, v___x_84_);
lean_ctor_set(v___x_85_, 1, v___x_73_);
v___x_86_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__14));
v___x_87_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_87_, 0, v___x_85_);
lean_ctor_set(v___x_87_, 1, v___x_86_);
v___x_88_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_88_, 0, v___x_87_);
lean_ctor_set(v___x_88_, 1, v___x_62_);
v___x_89_ = l_Nat_reprFast(v_kFact_61_);
v___x_90_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_90_, 0, v___x_89_);
v___x_91_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_91_, 0, v___x_64_);
lean_ctor_set(v___x_91_, 1, v___x_90_);
v___x_92_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_92_, 0, v___x_91_);
lean_ctor_set_uint8(v___x_92_, sizeof(void*)*1, v___x_68_);
v___x_93_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_93_, 0, v___x_88_);
lean_ctor_set(v___x_93_, 1, v___x_92_);
v___x_94_ = lean_obj_once(&lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__17, &lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__17_once, _init_lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__17);
v___x_95_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__18));
v___x_96_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_96_, 0, v___x_95_);
lean_ctor_set(v___x_96_, 1, v___x_93_);
v___x_97_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg___closed__19));
v___x_98_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_98_, 0, v___x_96_);
lean_ctor_set(v___x_98_, 1, v___x_97_);
v___x_99_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_94_);
lean_ctor_set(v___x_99_, 1, v___x_98_);
v___x_100_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_100_, 0, v___x_99_);
lean_ctor_set_uint8(v___x_100_, sizeof(void*)*1, v___x_68_);
return v___x_100_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr(lean_object* v_x_101_, lean_object* v_prec_102_){
_start:
{
lean_object* v___x_103_; 
v___x_103_ = lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___redArg(v_x_101_);
return v___x_103_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr___boxed(lean_object* v_x_104_, lean_object* v_prec_105_){
_start:
{
lean_object* v_res_106_; 
v_res_106_ = lp_VergeCore_VergeCore_instReprEFCompressionSpec_repr(v_x_104_, v_prec_105_);
lean_dec(v_prec_105_);
return v_res_106_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_efDeltaK(lean_object* v_s_109_){
_start:
{
lean_object* v_kBase_110_; lean_object* v_kDef_111_; lean_object* v_kFact_112_; lean_object* v___x_113_; lean_object* v___x_114_; 
v_kBase_110_ = lean_ctor_get(v_s_109_, 0);
v_kDef_111_ = lean_ctor_get(v_s_109_, 1);
v_kFact_112_ = lean_ctor_get(v_s_109_, 2);
v___x_113_ = lean_nat_add(v_kDef_111_, v_kFact_112_);
v___x_114_ = lean_nat_sub(v_kBase_110_, v___x_113_);
lean_dec(v___x_113_);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_efDeltaK___boxed(lean_object* v_s_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = lp_VergeCore_VergeCore_efDeltaK(v_s_115_);
lean_dec_ref(v_s_115_);
return v_res_116_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_VergeCore_VergeCore_EFCompression(uint8_t builtin) {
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
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

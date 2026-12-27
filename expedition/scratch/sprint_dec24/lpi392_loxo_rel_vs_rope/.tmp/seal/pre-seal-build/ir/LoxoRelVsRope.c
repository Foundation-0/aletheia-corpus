// Lean compiler output
// Module: LoxoRelVsRope
// Imports: public import Init public meta import Init public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic public import Mathlib.Analysis.SpecialFunctions.Log.Basic public import Mathlib.Tactic.Linarith public import Mathlib.Tactic.Ring public import Mathlib.Tactic.FieldSimp public import Mathlib.Tactic.Positivity public import Mathlib.Tactic.NormNum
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
extern lean_object* lp_mathlib_Complex_I;
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(lean_object*);
extern lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_zero;
lean_object* lp_mathlib_Complex_ofReal(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Rat_neg(lean_object*);
uint8_t l_Rat_instDecidableLe(lean_object*, lean_object*);
extern lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_one;
lean_object* l_Rat_ofInt(lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_dot(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_eta(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Complex_mulAux___at___00Loxo_mul_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_mul(lean_object*, lean_object*);
static const lean_string_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__0 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__0_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__1 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__1_value;
static const lean_string_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "LoxoRelVsRope"};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__2 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__2_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__1_value),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__2_value),LEAN_SCALAR_PTR_LITERAL(48, 90, 239, 43, 19, 144, 207, 138)}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__3 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__3_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(9, 188, 180, 182, 181, 235, 146, 22)}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__4 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__4_value;
static const lean_string_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Loxo"};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__5 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__5_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__4_value),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__5_value),LEAN_SCALAR_PTR_LITERAL(120, 156, 21, 157, 233, 103, 102, 219)}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__6 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__6_value;
static const lean_string_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 7, .m_data = "term_⬝_"};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__7 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__7_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__6_value),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__7_value),LEAN_SCALAR_PTR_LITERAL(161, 73, 69, 9, 65, 81, 64, 214)}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__8 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__8_value;
static const lean_string_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "andthen"};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__9 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__9_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__9_value),LEAN_SCALAR_PTR_LITERAL(40, 255, 78, 30, 143, 119, 117, 174)}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__10 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__10_value;
static const lean_string_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 3, .m_data = " ⬝ "};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__11 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__11_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__11_value)}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__12 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__12_value;
static const lean_string_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "term"};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__13 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__13_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__13_value),LEAN_SCALAR_PTR_LITERAL(187, 230, 181, 162, 253, 146, 122, 119)}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__14 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__14_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__14_value),((lean_object*)(((size_t)(71) << 1) | 1))}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__15 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__15_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 2}, .m_objs = {((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__10_value),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__12_value),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__15_value)}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__16 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__16_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 4}, .m_objs = {((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__8_value),((lean_object*)(((size_t)(70) << 1) | 1)),((lean_object*)(((size_t)(70) << 1) | 1)),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__16_value)}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__17 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__17_value;
LEAN_EXPORT const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d__ = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__17_value;
static const lean_string_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__0 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__0_value;
static const lean_string_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__1 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__1_value;
static const lean_string_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__2 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__2_value;
static const lean_string_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "app"};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__3 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__3_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__4_value_aux_0),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__4_value_aux_1),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__4_value_aux_2),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(69, 118, 10, 41, 220, 156, 243, 179)}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__4 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__4_value;
static const lean_string_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "mul"};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__5 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__5_value;
static lean_once_cell_t lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__6;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(28, 230, 203, 28, 122, 147, 142, 51)}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__7 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__7_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__5_value),LEAN_SCALAR_PTR_LITERAL(114, 80, 68, 122, 185, 69, 95, 112)}};
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__8_value_aux_0),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(201, 143, 82, 104, 168, 190, 76, 25)}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__8 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__8_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__8_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__9 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__9_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__10 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__10_value;
static const lean_string_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__11 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__11_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__11_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__12 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__12_value;
LEAN_EXPORT lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______unexpand__Loxo__mul__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ident"};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______unexpand__Loxo__mul__1___closed__0 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______unexpand__Loxo__mul__1___closed__0_value;
static const lean_ctor_object lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______unexpand__Loxo__mul__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______unexpand__Loxo__mul__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 159, 208, 51, 14, 60, 6, 71)}};
static const lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______unexpand__Loxo__mul__1___closed__1 = (const lean_object*)&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______unexpand__Loxo__mul__1___closed__1_value;
LEAN_EXPORT lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______unexpand__Loxo__mul__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______unexpand__Loxo__mul__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_det(lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_adj(lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_herm(lean_object*);
static lean_once_cell_t lp_loxoRelVsRope_Loxo_diag___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_loxoRelVsRope_Loxo_diag___closed__0;
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_diag(lean_object*, lean_object*);
static lean_once_cell_t lp_loxoRelVsRope_Loxo_one___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_loxoRelVsRope_Loxo_one___closed__0;
static lean_once_cell_t lp_loxoRelVsRope_Loxo_one___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_loxoRelVsRope_Loxo_one___closed__1;
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_one;
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_neg(lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_inv(lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_tr(lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_A;
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_B;
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_upper(lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_lower(lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_quarter(lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_bil(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_phase(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_npowRec___at___00Loxo_oscillator_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_npowRec___at___00Loxo_oscillator_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__4(lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3(lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2(lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Nat_cast___at___00Loxo_oscillator_spec__1(lean_object*);
static lean_once_cell_t lp_loxoRelVsRope_Loxo_oscillator___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_loxoRelVsRope_Loxo_oscillator___closed__0;
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_oscillator(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_abs___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__1(lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_CauSeq_const___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__5___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_CauSeq_const___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_CauSeq_const___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__5___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_CauSeq_const___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_CauSeq_const___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__4_spec__5(lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Int_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__4_spec__6(lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_spiral(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_dot(lean_object* v_u_1_, lean_object* v_v_2_){
_start:
{
lean_object* v_fst_3_; lean_object* v_snd_4_; lean_object* v_fst_5_; lean_object* v_snd_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v_fst_3_ = lean_ctor_get(v_u_1_, 0);
lean_inc(v_fst_3_);
v_snd_4_ = lean_ctor_get(v_u_1_, 1);
lean_inc(v_snd_4_);
lean_dec_ref(v_u_1_);
v_fst_5_ = lean_ctor_get(v_v_2_, 0);
lean_inc(v_fst_5_);
v_snd_6_ = lean_ctor_get(v_v_2_, 1);
lean_inc(v_snd_6_);
lean_dec_ref(v_v_2_);
v___x_7_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_fst_3_, v_fst_5_);
v___x_8_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_snd_4_, v_snd_6_);
v___x_9_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v___x_7_, v___x_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_eta(lean_object* v_p_10_, lean_object* v_q_11_){
_start:
{
lean_object* v_t_12_; lean_object* v_z_13_; lean_object* v_xy_14_; lean_object* v_t_15_; lean_object* v_z_16_; lean_object* v_xy_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; 
v_t_12_ = lean_ctor_get(v_p_10_, 0);
lean_inc(v_t_12_);
v_z_13_ = lean_ctor_get(v_p_10_, 1);
lean_inc(v_z_13_);
v_xy_14_ = lean_ctor_get(v_p_10_, 2);
lean_inc_ref(v_xy_14_);
lean_dec_ref(v_p_10_);
v_t_15_ = lean_ctor_get(v_q_11_, 0);
lean_inc(v_t_15_);
v_z_16_ = lean_ctor_get(v_q_11_, 1);
lean_inc(v_z_16_);
v_xy_17_ = lean_ctor_get(v_q_11_, 2);
lean_inc_ref(v_xy_17_);
lean_dec_ref(v_q_11_);
v___x_18_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_t_12_, v_t_15_);
v___x_19_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_z_13_, v_z_16_);
v___x_20_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v___x_19_);
v___x_21_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v___x_18_, v___x_20_);
v___x_22_ = lp_loxoRelVsRope_Loxo_dot(v_xy_14_, v_xy_17_);
v___x_23_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v___x_22_);
v___x_24_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v___x_21_, v___x_23_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Complex_mulAux___at___00Loxo_mul_spec__0(lean_object* v_re_25_, lean_object* v_im_26_, lean_object* v_z_27_){
_start:
{
lean_object* v_re_28_; lean_object* v_im_29_; lean_object* v___x_31_; uint8_t v_isShared_32_; uint8_t v_isSharedCheck_43_; 
v_re_28_ = lean_ctor_get(v_z_27_, 0);
v_im_29_ = lean_ctor_get(v_z_27_, 1);
v_isSharedCheck_43_ = !lean_is_exclusive(v_z_27_);
if (v_isSharedCheck_43_ == 0)
{
v___x_31_ = v_z_27_;
v_isShared_32_ = v_isSharedCheck_43_;
goto v_resetjp_30_;
}
else
{
lean_inc(v_im_29_);
lean_inc(v_re_28_);
lean_dec(v_z_27_);
v___x_31_ = lean_box(0);
v_isShared_32_ = v_isSharedCheck_43_;
goto v_resetjp_30_;
}
v_resetjp_30_:
{
lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_41_; 
lean_inc(v_re_28_);
lean_inc(v_re_25_);
v___x_33_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_re_25_, v_re_28_);
lean_inc(v_im_29_);
lean_inc(v_im_26_);
v___x_34_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_im_26_, v_im_29_);
v___x_35_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v___x_34_);
v___x_36_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v___x_33_, v___x_35_);
v___x_37_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_re_25_, v_im_29_);
v___x_38_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_im_26_, v_re_28_);
v___x_39_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v___x_37_, v___x_38_);
if (v_isShared_32_ == 0)
{
lean_ctor_set(v___x_31_, 1, v___x_39_);
lean_ctor_set(v___x_31_, 0, v___x_36_);
v___x_41_ = v___x_31_;
goto v_reusejp_40_;
}
else
{
lean_object* v_reuseFailAlloc_42_; 
v_reuseFailAlloc_42_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_42_, 0, v___x_36_);
lean_ctor_set(v_reuseFailAlloc_42_, 1, v___x_39_);
v___x_41_ = v_reuseFailAlloc_42_;
goto v_reusejp_40_;
}
v_reusejp_40_:
{
return v___x_41_;
}
}
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_mul(lean_object* v_x_44_, lean_object* v_y_45_){
_start:
{
lean_object* v_a_46_; lean_object* v_b_47_; lean_object* v_c_48_; lean_object* v_d_49_; lean_object* v_a_50_; lean_object* v_b_51_; lean_object* v_c_52_; lean_object* v_d_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_128_; 
v_a_46_ = lean_ctor_get(v_x_44_, 0);
lean_inc_ref(v_a_46_);
v_b_47_ = lean_ctor_get(v_x_44_, 1);
lean_inc_ref(v_b_47_);
v_c_48_ = lean_ctor_get(v_x_44_, 2);
lean_inc_ref(v_c_48_);
v_d_49_ = lean_ctor_get(v_x_44_, 3);
lean_inc_ref(v_d_49_);
lean_dec_ref(v_x_44_);
v_a_50_ = lean_ctor_get(v_y_45_, 0);
v_b_51_ = lean_ctor_get(v_y_45_, 1);
v_c_52_ = lean_ctor_get(v_y_45_, 2);
v_d_53_ = lean_ctor_get(v_y_45_, 3);
v_isSharedCheck_128_ = !lean_is_exclusive(v_y_45_);
if (v_isSharedCheck_128_ == 0)
{
v___x_55_ = v_y_45_;
v_isShared_56_ = v_isSharedCheck_128_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_d_53_);
lean_inc(v_c_52_);
lean_inc(v_b_51_);
lean_inc(v_a_50_);
lean_dec(v_y_45_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_128_;
goto v_resetjp_54_;
}
v_resetjp_54_:
{
lean_object* v_re_57_; lean_object* v_im_58_; lean_object* v_re_59_; lean_object* v_im_60_; lean_object* v___x_61_; lean_object* v_re_62_; lean_object* v_im_63_; lean_object* v___x_64_; lean_object* v_re_65_; lean_object* v_im_66_; lean_object* v___x_67_; lean_object* v_re_68_; lean_object* v_im_69_; lean_object* v___x_70_; lean_object* v_re_71_; lean_object* v_im_72_; lean_object* v_re_73_; lean_object* v_im_74_; lean_object* v_re_75_; lean_object* v_im_76_; lean_object* v___x_77_; lean_object* v_re_78_; lean_object* v_im_79_; lean_object* v___x_81_; uint8_t v_isShared_82_; uint8_t v_isSharedCheck_127_; 
v_re_57_ = lean_ctor_get(v_a_46_, 0);
lean_inc_n(v_re_57_, 2);
v_im_58_ = lean_ctor_get(v_a_46_, 1);
lean_inc_n(v_im_58_, 2);
lean_dec_ref(v_a_46_);
v_re_59_ = lean_ctor_get(v_b_47_, 0);
lean_inc_n(v_re_59_, 2);
v_im_60_ = lean_ctor_get(v_b_47_, 1);
lean_inc_n(v_im_60_, 2);
lean_dec_ref(v_b_47_);
lean_inc_ref(v_a_50_);
v___x_61_ = lp_loxoRelVsRope_Complex_mulAux___at___00Loxo_mul_spec__0(v_re_57_, v_im_58_, v_a_50_);
v_re_62_ = lean_ctor_get(v___x_61_, 0);
lean_inc(v_re_62_);
v_im_63_ = lean_ctor_get(v___x_61_, 1);
lean_inc(v_im_63_);
lean_dec_ref(v___x_61_);
lean_inc_ref(v_c_52_);
v___x_64_ = lp_loxoRelVsRope_Complex_mulAux___at___00Loxo_mul_spec__0(v_re_59_, v_im_60_, v_c_52_);
v_re_65_ = lean_ctor_get(v___x_64_, 0);
lean_inc(v_re_65_);
v_im_66_ = lean_ctor_get(v___x_64_, 1);
lean_inc(v_im_66_);
lean_dec_ref(v___x_64_);
lean_inc_ref(v_b_51_);
v___x_67_ = lp_loxoRelVsRope_Complex_mulAux___at___00Loxo_mul_spec__0(v_re_57_, v_im_58_, v_b_51_);
v_re_68_ = lean_ctor_get(v___x_67_, 0);
lean_inc(v_re_68_);
v_im_69_ = lean_ctor_get(v___x_67_, 1);
lean_inc(v_im_69_);
lean_dec_ref(v___x_67_);
lean_inc_ref(v_d_53_);
v___x_70_ = lp_loxoRelVsRope_Complex_mulAux___at___00Loxo_mul_spec__0(v_re_59_, v_im_60_, v_d_53_);
v_re_71_ = lean_ctor_get(v___x_70_, 0);
lean_inc(v_re_71_);
v_im_72_ = lean_ctor_get(v___x_70_, 1);
lean_inc(v_im_72_);
lean_dec_ref(v___x_70_);
v_re_73_ = lean_ctor_get(v_c_48_, 0);
lean_inc_n(v_re_73_, 2);
v_im_74_ = lean_ctor_get(v_c_48_, 1);
lean_inc_n(v_im_74_, 2);
lean_dec_ref(v_c_48_);
v_re_75_ = lean_ctor_get(v_d_49_, 0);
lean_inc(v_re_75_);
v_im_76_ = lean_ctor_get(v_d_49_, 1);
lean_inc(v_im_76_);
lean_dec_ref(v_d_49_);
v___x_77_ = lp_loxoRelVsRope_Complex_mulAux___at___00Loxo_mul_spec__0(v_re_73_, v_im_74_, v_a_50_);
v_re_78_ = lean_ctor_get(v___x_77_, 0);
v_im_79_ = lean_ctor_get(v___x_77_, 1);
v_isSharedCheck_127_ = !lean_is_exclusive(v___x_77_);
if (v_isSharedCheck_127_ == 0)
{
v___x_81_ = v___x_77_;
v_isShared_82_ = v_isSharedCheck_127_;
goto v_resetjp_80_;
}
else
{
lean_inc(v_im_79_);
lean_inc(v_re_78_);
lean_dec(v___x_77_);
v___x_81_ = lean_box(0);
v_isShared_82_ = v_isSharedCheck_127_;
goto v_resetjp_80_;
}
v_resetjp_80_:
{
lean_object* v___x_83_; lean_object* v_re_84_; lean_object* v_im_85_; lean_object* v___x_87_; uint8_t v_isShared_88_; uint8_t v_isSharedCheck_126_; 
lean_inc(v_im_76_);
lean_inc(v_re_75_);
v___x_83_ = lp_loxoRelVsRope_Complex_mulAux___at___00Loxo_mul_spec__0(v_re_75_, v_im_76_, v_c_52_);
v_re_84_ = lean_ctor_get(v___x_83_, 0);
v_im_85_ = lean_ctor_get(v___x_83_, 1);
v_isSharedCheck_126_ = !lean_is_exclusive(v___x_83_);
if (v_isSharedCheck_126_ == 0)
{
v___x_87_ = v___x_83_;
v_isShared_88_ = v_isSharedCheck_126_;
goto v_resetjp_86_;
}
else
{
lean_inc(v_im_85_);
lean_inc(v_re_84_);
lean_dec(v___x_83_);
v___x_87_ = lean_box(0);
v_isShared_88_ = v_isSharedCheck_126_;
goto v_resetjp_86_;
}
v_resetjp_86_:
{
lean_object* v___x_89_; lean_object* v_re_90_; lean_object* v_im_91_; lean_object* v___x_93_; uint8_t v_isShared_94_; uint8_t v_isSharedCheck_125_; 
v___x_89_ = lp_loxoRelVsRope_Complex_mulAux___at___00Loxo_mul_spec__0(v_re_73_, v_im_74_, v_b_51_);
v_re_90_ = lean_ctor_get(v___x_89_, 0);
v_im_91_ = lean_ctor_get(v___x_89_, 1);
v_isSharedCheck_125_ = !lean_is_exclusive(v___x_89_);
if (v_isSharedCheck_125_ == 0)
{
v___x_93_ = v___x_89_;
v_isShared_94_ = v_isSharedCheck_125_;
goto v_resetjp_92_;
}
else
{
lean_inc(v_im_91_);
lean_inc(v_re_90_);
lean_dec(v___x_89_);
v___x_93_ = lean_box(0);
v_isShared_94_ = v_isSharedCheck_125_;
goto v_resetjp_92_;
}
v_resetjp_92_:
{
lean_object* v___x_95_; lean_object* v_re_96_; lean_object* v_im_97_; lean_object* v___x_99_; uint8_t v_isShared_100_; uint8_t v_isSharedCheck_124_; 
v___x_95_ = lp_loxoRelVsRope_Complex_mulAux___at___00Loxo_mul_spec__0(v_re_75_, v_im_76_, v_d_53_);
v_re_96_ = lean_ctor_get(v___x_95_, 0);
v_im_97_ = lean_ctor_get(v___x_95_, 1);
v_isSharedCheck_124_ = !lean_is_exclusive(v___x_95_);
if (v_isSharedCheck_124_ == 0)
{
v___x_99_ = v___x_95_;
v_isShared_100_ = v_isSharedCheck_124_;
goto v_resetjp_98_;
}
else
{
lean_inc(v_im_97_);
lean_inc(v_re_96_);
lean_dec(v___x_95_);
v___x_99_ = lean_box(0);
v_isShared_100_ = v_isSharedCheck_124_;
goto v_resetjp_98_;
}
v_resetjp_98_:
{
lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_104_; 
v___x_101_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_re_62_, v_re_65_);
v___x_102_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_im_63_, v_im_66_);
if (v_isShared_100_ == 0)
{
lean_ctor_set(v___x_99_, 1, v___x_102_);
lean_ctor_set(v___x_99_, 0, v___x_101_);
v___x_104_ = v___x_99_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_123_; 
v_reuseFailAlloc_123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_123_, 0, v___x_101_);
lean_ctor_set(v_reuseFailAlloc_123_, 1, v___x_102_);
v___x_104_ = v_reuseFailAlloc_123_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_108_; 
v___x_105_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_re_68_, v_re_71_);
v___x_106_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_im_69_, v_im_72_);
if (v_isShared_94_ == 0)
{
lean_ctor_set(v___x_93_, 1, v___x_106_);
lean_ctor_set(v___x_93_, 0, v___x_105_);
v___x_108_ = v___x_93_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v___x_105_);
lean_ctor_set(v_reuseFailAlloc_122_, 1, v___x_106_);
v___x_108_ = v_reuseFailAlloc_122_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
lean_object* v___x_109_; lean_object* v___x_110_; lean_object* v___x_112_; 
v___x_109_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_re_78_, v_re_84_);
v___x_110_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_im_79_, v_im_85_);
if (v_isShared_88_ == 0)
{
lean_ctor_set(v___x_87_, 1, v___x_110_);
lean_ctor_set(v___x_87_, 0, v___x_109_);
v___x_112_ = v___x_87_;
goto v_reusejp_111_;
}
else
{
lean_object* v_reuseFailAlloc_121_; 
v_reuseFailAlloc_121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_121_, 0, v___x_109_);
lean_ctor_set(v_reuseFailAlloc_121_, 1, v___x_110_);
v___x_112_ = v_reuseFailAlloc_121_;
goto v_reusejp_111_;
}
v_reusejp_111_:
{
lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_116_; 
v___x_113_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_re_90_, v_re_96_);
v___x_114_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_im_91_, v_im_97_);
if (v_isShared_82_ == 0)
{
lean_ctor_set(v___x_81_, 1, v___x_114_);
lean_ctor_set(v___x_81_, 0, v___x_113_);
v___x_116_ = v___x_81_;
goto v_reusejp_115_;
}
else
{
lean_object* v_reuseFailAlloc_120_; 
v_reuseFailAlloc_120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_120_, 0, v___x_113_);
lean_ctor_set(v_reuseFailAlloc_120_, 1, v___x_114_);
v___x_116_ = v_reuseFailAlloc_120_;
goto v_reusejp_115_;
}
v_reusejp_115_:
{
lean_object* v___x_118_; 
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 3, v___x_116_);
lean_ctor_set(v___x_55_, 2, v___x_112_);
lean_ctor_set(v___x_55_, 1, v___x_108_);
lean_ctor_set(v___x_55_, 0, v___x_104_);
v___x_118_ = v___x_55_;
goto v_reusejp_117_;
}
else
{
lean_object* v_reuseFailAlloc_119_; 
v_reuseFailAlloc_119_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_119_, 0, v___x_104_);
lean_ctor_set(v_reuseFailAlloc_119_, 1, v___x_108_);
lean_ctor_set(v_reuseFailAlloc_119_, 2, v___x_112_);
lean_ctor_set(v_reuseFailAlloc_119_, 3, v___x_116_);
v___x_118_ = v_reuseFailAlloc_119_;
goto v_reusejp_117_;
}
v_reusejp_117_:
{
return v___x_118_;
}
}
}
}
}
}
}
}
}
}
}
}
static lean_object* _init_lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__6(void){
_start:
{
lean_object* v___x_179_; lean_object* v___x_180_; 
v___x_179_ = ((lean_object*)(lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__5));
v___x_180_ = l_String_toRawSubstring_x27(v___x_179_);
return v___x_180_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1(lean_object* v_x_195_, lean_object* v_a_196_, lean_object* v_a_197_){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; uint8_t v___x_200_; 
v___x_198_ = lean_unsigned_to_nat(0u);
v___x_199_ = ((lean_object*)(lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__8));
lean_inc(v_x_195_);
v___x_200_ = l_Lean_Syntax_isOfKind(v_x_195_, v___x_199_);
if (v___x_200_ == 0)
{
lean_object* v___x_201_; lean_object* v___x_202_; 
lean_dec(v_x_195_);
v___x_201_ = lean_box(1);
v___x_202_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_202_, 0, v___x_201_);
lean_ctor_set(v___x_202_, 1, v_a_197_);
return v___x_202_;
}
else
{
lean_object* v_quotContext_203_; lean_object* v_currMacroScope_204_; lean_object* v_ref_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; uint8_t v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; 
v_quotContext_203_ = lean_ctor_get(v_a_196_, 1);
v_currMacroScope_204_ = lean_ctor_get(v_a_196_, 2);
v_ref_205_ = lean_ctor_get(v_a_196_, 5);
v___x_206_ = l_Lean_Syntax_getArg(v_x_195_, v___x_198_);
v___x_207_ = lean_unsigned_to_nat(2u);
v___x_208_ = l_Lean_Syntax_getArg(v_x_195_, v___x_207_);
lean_dec(v_x_195_);
v___x_209_ = 0;
v___x_210_ = l_Lean_SourceInfo_fromRef(v_ref_205_, v___x_209_);
v___x_211_ = ((lean_object*)(lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__4));
v___x_212_ = lean_obj_once(&lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__6, &lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__6_once, _init_lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__6);
v___x_213_ = ((lean_object*)(lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__7));
lean_inc(v_currMacroScope_204_);
lean_inc(v_quotContext_203_);
v___x_214_ = l_Lean_addMacroScope(v_quotContext_203_, v___x_213_, v_currMacroScope_204_);
v___x_215_ = ((lean_object*)(lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__10));
lean_inc_n(v___x_210_, 2);
v___x_216_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_216_, 0, v___x_210_);
lean_ctor_set(v___x_216_, 1, v___x_212_);
lean_ctor_set(v___x_216_, 2, v___x_214_);
lean_ctor_set(v___x_216_, 3, v___x_215_);
v___x_217_ = ((lean_object*)(lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__12));
v___x_218_ = l_Lean_Syntax_node2(v___x_210_, v___x_217_, v___x_206_, v___x_208_);
v___x_219_ = l_Lean_Syntax_node2(v___x_210_, v___x_211_, v___x_216_, v___x_218_);
v___x_220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_220_, 0, v___x_219_);
lean_ctor_set(v___x_220_, 1, v_a_197_);
return v___x_220_;
}
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___boxed(lean_object* v_x_221_, lean_object* v_a_222_, lean_object* v_a_223_){
_start:
{
lean_object* v_res_224_; 
v_res_224_ = lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1(v_x_221_, v_a_222_, v_a_223_);
lean_dec_ref(v_a_222_);
return v_res_224_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______unexpand__Loxo__mul__1(lean_object* v_x_228_, lean_object* v_a_229_, lean_object* v_a_230_){
_start:
{
lean_object* v___x_231_; uint8_t v___x_232_; 
v___x_231_ = ((lean_object*)(lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______macroRules____private__LoxoRelVsRope__0__Loxo__term___u2b1d____1___closed__4));
lean_inc(v_x_228_);
v___x_232_ = l_Lean_Syntax_isOfKind(v_x_228_, v___x_231_);
if (v___x_232_ == 0)
{
lean_object* v___x_233_; lean_object* v___x_234_; 
lean_dec(v_x_228_);
v___x_233_ = lean_box(0);
v___x_234_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_234_, 0, v___x_233_);
lean_ctor_set(v___x_234_, 1, v_a_230_);
return v___x_234_;
}
else
{
lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_237_; uint8_t v___x_238_; 
v___x_235_ = lean_unsigned_to_nat(0u);
v___x_236_ = l_Lean_Syntax_getArg(v_x_228_, v___x_235_);
v___x_237_ = ((lean_object*)(lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______unexpand__Loxo__mul__1___closed__1));
lean_inc(v___x_236_);
v___x_238_ = l_Lean_Syntax_isOfKind(v___x_236_, v___x_237_);
if (v___x_238_ == 0)
{
lean_object* v___x_239_; lean_object* v___x_240_; 
lean_dec(v___x_236_);
lean_dec(v_x_228_);
v___x_239_ = lean_box(0);
v___x_240_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_240_, 0, v___x_239_);
lean_ctor_set(v___x_240_, 1, v_a_230_);
return v___x_240_;
}
else
{
lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; uint8_t v___x_244_; 
v___x_241_ = lean_unsigned_to_nat(1u);
v___x_242_ = l_Lean_Syntax_getArg(v_x_228_, v___x_241_);
lean_dec(v_x_228_);
v___x_243_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_242_);
v___x_244_ = l_Lean_Syntax_matchesNull(v___x_242_, v___x_243_);
if (v___x_244_ == 0)
{
lean_object* v___x_245_; lean_object* v___x_246_; 
lean_dec(v___x_242_);
lean_dec(v___x_236_);
v___x_245_ = lean_box(0);
v___x_246_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_246_, 0, v___x_245_);
lean_ctor_set(v___x_246_, 1, v_a_230_);
return v___x_246_;
}
else
{
lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v_ref_249_; uint8_t v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_247_ = l_Lean_Syntax_getArg(v___x_242_, v___x_235_);
v___x_248_ = l_Lean_Syntax_getArg(v___x_242_, v___x_241_);
lean_dec(v___x_242_);
v_ref_249_ = l_Lean_replaceRef(v___x_236_, v_a_229_);
lean_dec(v___x_236_);
v___x_250_ = 0;
v___x_251_ = l_Lean_SourceInfo_fromRef(v_ref_249_, v___x_250_);
lean_dec(v_ref_249_);
v___x_252_ = ((lean_object*)(lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__8));
v___x_253_ = ((lean_object*)(lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo_term___u2b1d___00__closed__11));
lean_inc(v___x_251_);
v___x_254_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_254_, 0, v___x_251_);
lean_ctor_set(v___x_254_, 1, v___x_253_);
v___x_255_ = l_Lean_Syntax_node3(v___x_251_, v___x_252_, v___x_247_, v___x_254_, v___x_248_);
v___x_256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_256_, 0, v___x_255_);
lean_ctor_set(v___x_256_, 1, v_a_230_);
return v___x_256_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______unexpand__Loxo__mul__1___boxed(lean_object* v_x_257_, lean_object* v_a_258_, lean_object* v_a_259_){
_start:
{
lean_object* v_res_260_; 
v_res_260_ = lp_loxoRelVsRope___private_LoxoRelVsRope_0__Loxo___aux__LoxoRelVsRope______unexpand__Loxo__mul__1(v_x_257_, v_a_258_, v_a_259_);
lean_dec(v_a_258_);
return v_res_260_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_det(lean_object* v_x_261_){
_start:
{
lean_object* v_a_262_; lean_object* v_b_263_; lean_object* v_c_264_; lean_object* v_d_265_; lean_object* v_re_266_; lean_object* v_im_267_; lean_object* v_re_268_; lean_object* v_im_269_; lean_object* v___x_270_; lean_object* v_re_271_; lean_object* v_im_272_; lean_object* v___x_273_; lean_object* v_re_274_; lean_object* v_im_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_286_; 
v_a_262_ = lean_ctor_get(v_x_261_, 0);
lean_inc_ref(v_a_262_);
v_b_263_ = lean_ctor_get(v_x_261_, 1);
lean_inc_ref(v_b_263_);
v_c_264_ = lean_ctor_get(v_x_261_, 2);
lean_inc_ref(v_c_264_);
v_d_265_ = lean_ctor_get(v_x_261_, 3);
lean_inc_ref(v_d_265_);
lean_dec_ref(v_x_261_);
v_re_266_ = lean_ctor_get(v_a_262_, 0);
lean_inc(v_re_266_);
v_im_267_ = lean_ctor_get(v_a_262_, 1);
lean_inc(v_im_267_);
lean_dec_ref(v_a_262_);
v_re_268_ = lean_ctor_get(v_b_263_, 0);
lean_inc(v_re_268_);
v_im_269_ = lean_ctor_get(v_b_263_, 1);
lean_inc(v_im_269_);
lean_dec_ref(v_b_263_);
v___x_270_ = lp_loxoRelVsRope_Complex_mulAux___at___00Loxo_mul_spec__0(v_re_266_, v_im_267_, v_d_265_);
v_re_271_ = lean_ctor_get(v___x_270_, 0);
lean_inc(v_re_271_);
v_im_272_ = lean_ctor_get(v___x_270_, 1);
lean_inc(v_im_272_);
lean_dec_ref(v___x_270_);
v___x_273_ = lp_loxoRelVsRope_Complex_mulAux___at___00Loxo_mul_spec__0(v_re_268_, v_im_269_, v_c_264_);
v_re_274_ = lean_ctor_get(v___x_273_, 0);
v_im_275_ = lean_ctor_get(v___x_273_, 1);
v_isSharedCheck_286_ = !lean_is_exclusive(v___x_273_);
if (v_isSharedCheck_286_ == 0)
{
v___x_277_ = v___x_273_;
v_isShared_278_ = v_isSharedCheck_286_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_im_275_);
lean_inc(v_re_274_);
lean_dec(v___x_273_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_286_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_284_; 
v___x_279_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_re_274_);
v___x_280_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_re_271_, v___x_279_);
v___x_281_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_im_275_);
v___x_282_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_im_272_, v___x_281_);
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 1, v___x_282_);
lean_ctor_set(v___x_277_, 0, v___x_280_);
v___x_284_ = v___x_277_;
goto v_reusejp_283_;
}
else
{
lean_object* v_reuseFailAlloc_285_; 
v_reuseFailAlloc_285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_285_, 0, v___x_280_);
lean_ctor_set(v_reuseFailAlloc_285_, 1, v___x_282_);
v___x_284_ = v_reuseFailAlloc_285_;
goto v_reusejp_283_;
}
v_reusejp_283_:
{
return v___x_284_;
}
}
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_adj(lean_object* v_x_287_){
_start:
{
lean_object* v_a_288_; lean_object* v_c_289_; lean_object* v_b_290_; lean_object* v_d_291_; lean_object* v___x_293_; uint8_t v_isShared_294_; uint8_t v_isSharedCheck_338_; 
v_a_288_ = lean_ctor_get(v_x_287_, 0);
v_c_289_ = lean_ctor_get(v_x_287_, 2);
v_b_290_ = lean_ctor_get(v_x_287_, 1);
v_d_291_ = lean_ctor_get(v_x_287_, 3);
v_isSharedCheck_338_ = !lean_is_exclusive(v_x_287_);
if (v_isSharedCheck_338_ == 0)
{
v___x_293_ = v_x_287_;
v_isShared_294_ = v_isSharedCheck_338_;
goto v_resetjp_292_;
}
else
{
lean_inc(v_d_291_);
lean_inc(v_c_289_);
lean_inc(v_b_290_);
lean_inc(v_a_288_);
lean_dec(v_x_287_);
v___x_293_ = lean_box(0);
v_isShared_294_ = v_isSharedCheck_338_;
goto v_resetjp_292_;
}
v_resetjp_292_:
{
lean_object* v_re_295_; lean_object* v_im_296_; lean_object* v___x_298_; uint8_t v_isShared_299_; uint8_t v_isSharedCheck_337_; 
v_re_295_ = lean_ctor_get(v_a_288_, 0);
v_im_296_ = lean_ctor_get(v_a_288_, 1);
v_isSharedCheck_337_ = !lean_is_exclusive(v_a_288_);
if (v_isSharedCheck_337_ == 0)
{
v___x_298_ = v_a_288_;
v_isShared_299_ = v_isSharedCheck_337_;
goto v_resetjp_297_;
}
else
{
lean_inc(v_im_296_);
lean_inc(v_re_295_);
lean_dec(v_a_288_);
v___x_298_ = lean_box(0);
v_isShared_299_ = v_isSharedCheck_337_;
goto v_resetjp_297_;
}
v_resetjp_297_:
{
lean_object* v_re_300_; lean_object* v_im_301_; lean_object* v___x_303_; uint8_t v_isShared_304_; uint8_t v_isSharedCheck_336_; 
v_re_300_ = lean_ctor_get(v_c_289_, 0);
v_im_301_ = lean_ctor_get(v_c_289_, 1);
v_isSharedCheck_336_ = !lean_is_exclusive(v_c_289_);
if (v_isSharedCheck_336_ == 0)
{
v___x_303_ = v_c_289_;
v_isShared_304_ = v_isSharedCheck_336_;
goto v_resetjp_302_;
}
else
{
lean_inc(v_im_301_);
lean_inc(v_re_300_);
lean_dec(v_c_289_);
v___x_303_ = lean_box(0);
v_isShared_304_ = v_isSharedCheck_336_;
goto v_resetjp_302_;
}
v_resetjp_302_:
{
lean_object* v_re_305_; lean_object* v_im_306_; lean_object* v___x_308_; uint8_t v_isShared_309_; uint8_t v_isSharedCheck_335_; 
v_re_305_ = lean_ctor_get(v_b_290_, 0);
v_im_306_ = lean_ctor_get(v_b_290_, 1);
v_isSharedCheck_335_ = !lean_is_exclusive(v_b_290_);
if (v_isSharedCheck_335_ == 0)
{
v___x_308_ = v_b_290_;
v_isShared_309_ = v_isSharedCheck_335_;
goto v_resetjp_307_;
}
else
{
lean_inc(v_im_306_);
lean_inc(v_re_305_);
lean_dec(v_b_290_);
v___x_308_ = lean_box(0);
v_isShared_309_ = v_isSharedCheck_335_;
goto v_resetjp_307_;
}
v_resetjp_307_:
{
lean_object* v_re_310_; lean_object* v_im_311_; lean_object* v___x_313_; uint8_t v_isShared_314_; uint8_t v_isSharedCheck_334_; 
v_re_310_ = lean_ctor_get(v_d_291_, 0);
v_im_311_ = lean_ctor_get(v_d_291_, 1);
v_isSharedCheck_334_ = !lean_is_exclusive(v_d_291_);
if (v_isSharedCheck_334_ == 0)
{
v___x_313_ = v_d_291_;
v_isShared_314_ = v_isSharedCheck_334_;
goto v_resetjp_312_;
}
else
{
lean_inc(v_im_311_);
lean_inc(v_re_310_);
lean_dec(v_d_291_);
v___x_313_ = lean_box(0);
v_isShared_314_ = v_isSharedCheck_334_;
goto v_resetjp_312_;
}
v_resetjp_312_:
{
lean_object* v___x_315_; lean_object* v___x_317_; 
v___x_315_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_im_296_);
if (v_isShared_314_ == 0)
{
lean_ctor_set(v___x_313_, 1, v___x_315_);
lean_ctor_set(v___x_313_, 0, v_re_295_);
v___x_317_ = v___x_313_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_333_; 
v_reuseFailAlloc_333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_333_, 0, v_re_295_);
lean_ctor_set(v_reuseFailAlloc_333_, 1, v___x_315_);
v___x_317_ = v_reuseFailAlloc_333_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
lean_object* v___x_318_; lean_object* v___x_320_; 
v___x_318_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_im_301_);
if (v_isShared_309_ == 0)
{
lean_ctor_set(v___x_308_, 1, v___x_318_);
lean_ctor_set(v___x_308_, 0, v_re_300_);
v___x_320_ = v___x_308_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v_re_300_);
lean_ctor_set(v_reuseFailAlloc_332_, 1, v___x_318_);
v___x_320_ = v_reuseFailAlloc_332_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
lean_object* v___x_321_; lean_object* v___x_323_; 
v___x_321_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_im_306_);
if (v_isShared_304_ == 0)
{
lean_ctor_set(v___x_303_, 1, v___x_321_);
lean_ctor_set(v___x_303_, 0, v_re_305_);
v___x_323_ = v___x_303_;
goto v_reusejp_322_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v_re_305_);
lean_ctor_set(v_reuseFailAlloc_331_, 1, v___x_321_);
v___x_323_ = v_reuseFailAlloc_331_;
goto v_reusejp_322_;
}
v_reusejp_322_:
{
lean_object* v___x_324_; lean_object* v___x_326_; 
v___x_324_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_im_311_);
if (v_isShared_299_ == 0)
{
lean_ctor_set(v___x_298_, 1, v___x_324_);
lean_ctor_set(v___x_298_, 0, v_re_310_);
v___x_326_ = v___x_298_;
goto v_reusejp_325_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v_re_310_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v___x_324_);
v___x_326_ = v_reuseFailAlloc_330_;
goto v_reusejp_325_;
}
v_reusejp_325_:
{
lean_object* v___x_328_; 
if (v_isShared_294_ == 0)
{
lean_ctor_set(v___x_293_, 3, v___x_326_);
lean_ctor_set(v___x_293_, 2, v___x_323_);
lean_ctor_set(v___x_293_, 1, v___x_320_);
lean_ctor_set(v___x_293_, 0, v___x_317_);
v___x_328_ = v___x_293_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v___x_317_);
lean_ctor_set(v_reuseFailAlloc_329_, 1, v___x_320_);
lean_ctor_set(v_reuseFailAlloc_329_, 2, v___x_323_);
lean_ctor_set(v_reuseFailAlloc_329_, 3, v___x_326_);
v___x_328_ = v_reuseFailAlloc_329_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
return v___x_328_;
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_herm(lean_object* v_p_339_){
_start:
{
lean_object* v_xy_340_; lean_object* v_t_341_; lean_object* v_z_342_; lean_object* v_fst_343_; lean_object* v_snd_344_; lean_object* v___x_345_; lean_object* v_re_346_; lean_object* v_im_347_; lean_object* v___x_348_; lean_object* v_re_349_; lean_object* v_im_350_; lean_object* v___x_352_; uint8_t v_isShared_353_; uint8_t v_isSharedCheck_380_; 
v_xy_340_ = lean_ctor_get(v_p_339_, 2);
lean_inc_ref(v_xy_340_);
v_t_341_ = lean_ctor_get(v_p_339_, 0);
lean_inc(v_t_341_);
v_z_342_ = lean_ctor_get(v_p_339_, 1);
lean_inc(v_z_342_);
lean_dec_ref(v_p_339_);
v_fst_343_ = lean_ctor_get(v_xy_340_, 0);
lean_inc(v_fst_343_);
v_snd_344_ = lean_ctor_get(v_xy_340_, 1);
lean_inc(v_snd_344_);
lean_dec_ref(v_xy_340_);
v___x_345_ = lp_mathlib_Complex_ofReal(v_snd_344_);
v_re_346_ = lean_ctor_get(v___x_345_, 0);
lean_inc(v_re_346_);
v_im_347_ = lean_ctor_get(v___x_345_, 1);
lean_inc(v_im_347_);
lean_dec_ref(v___x_345_);
v___x_348_ = lp_mathlib_Complex_ofReal(v_fst_343_);
v_re_349_ = lean_ctor_get(v___x_348_, 0);
v_im_350_ = lean_ctor_get(v___x_348_, 1);
v_isSharedCheck_380_ = !lean_is_exclusive(v___x_348_);
if (v_isSharedCheck_380_ == 0)
{
v___x_352_ = v___x_348_;
v_isShared_353_ = v_isSharedCheck_380_;
goto v_resetjp_351_;
}
else
{
lean_inc(v_im_350_);
lean_inc(v_re_349_);
lean_dec(v___x_348_);
v___x_352_ = lean_box(0);
v_isShared_353_ = v_isSharedCheck_380_;
goto v_resetjp_351_;
}
v_resetjp_351_:
{
lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v_re_356_; lean_object* v_im_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_379_; 
v___x_354_ = lp_mathlib_Complex_I;
v___x_355_ = lp_loxoRelVsRope_Complex_mulAux___at___00Loxo_mul_spec__0(v_re_346_, v_im_347_, v___x_354_);
v_re_356_ = lean_ctor_get(v___x_355_, 0);
v_im_357_ = lean_ctor_get(v___x_355_, 1);
v_isSharedCheck_379_ = !lean_is_exclusive(v___x_355_);
if (v_isSharedCheck_379_ == 0)
{
v___x_359_ = v___x_355_;
v_isShared_360_ = v_isSharedCheck_379_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_im_357_);
lean_inc(v_re_356_);
lean_dec(v___x_355_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_379_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_366_; 
lean_inc(v_z_342_);
lean_inc(v_t_341_);
v___x_361_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_t_341_, v_z_342_);
v___x_362_ = lp_mathlib_Complex_ofReal(v___x_361_);
lean_inc(v_re_356_);
lean_inc(v_re_349_);
v___x_363_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_re_349_, v_re_356_);
lean_inc(v_im_357_);
lean_inc(v_im_350_);
v___x_364_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_im_350_, v_im_357_);
if (v_isShared_360_ == 0)
{
lean_ctor_set(v___x_359_, 1, v___x_364_);
lean_ctor_set(v___x_359_, 0, v___x_363_);
v___x_366_ = v___x_359_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_378_; 
v_reuseFailAlloc_378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_378_, 0, v___x_363_);
lean_ctor_set(v_reuseFailAlloc_378_, 1, v___x_364_);
v___x_366_ = v_reuseFailAlloc_378_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_372_; 
v___x_367_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_re_356_);
v___x_368_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_re_349_, v___x_367_);
v___x_369_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_im_357_);
v___x_370_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_im_350_, v___x_369_);
if (v_isShared_353_ == 0)
{
lean_ctor_set(v___x_352_, 1, v___x_370_);
lean_ctor_set(v___x_352_, 0, v___x_368_);
v___x_372_ = v___x_352_;
goto v_reusejp_371_;
}
else
{
lean_object* v_reuseFailAlloc_377_; 
v_reuseFailAlloc_377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_377_, 0, v___x_368_);
lean_ctor_set(v_reuseFailAlloc_377_, 1, v___x_370_);
v___x_372_ = v_reuseFailAlloc_377_;
goto v_reusejp_371_;
}
v_reusejp_371_:
{
lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; 
v___x_373_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_z_342_);
v___x_374_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_t_341_, v___x_373_);
v___x_375_ = lp_mathlib_Complex_ofReal(v___x_374_);
v___x_376_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_376_, 0, v___x_362_);
lean_ctor_set(v___x_376_, 1, v___x_366_);
lean_ctor_set(v___x_376_, 2, v___x_372_);
lean_ctor_set(v___x_376_, 3, v___x_375_);
return v___x_376_;
}
}
}
}
}
}
static lean_object* _init_lp_loxoRelVsRope_Loxo_diag___closed__0(void){
_start:
{
lean_object* v___x_381_; lean_object* v___x_382_; 
v___x_381_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_zero;
v___x_382_ = lp_mathlib_Complex_ofReal(v___x_381_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_diag(lean_object* v_u_383_, lean_object* v_v_384_){
_start:
{
lean_object* v___x_385_; lean_object* v___x_386_; 
v___x_385_ = lean_obj_once(&lp_loxoRelVsRope_Loxo_diag___closed__0, &lp_loxoRelVsRope_Loxo_diag___closed__0_once, _init_lp_loxoRelVsRope_Loxo_diag___closed__0);
v___x_386_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_386_, 0, v_u_383_);
lean_ctor_set(v___x_386_, 1, v___x_385_);
lean_ctor_set(v___x_386_, 2, v___x_385_);
lean_ctor_set(v___x_386_, 3, v_v_384_);
return v___x_386_;
}
}
static lean_object* _init_lp_loxoRelVsRope_Loxo_one___closed__0(void){
_start:
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_one;
v___x_388_ = lp_mathlib_Complex_ofReal(v___x_387_);
return v___x_388_;
}
}
static lean_object* _init_lp_loxoRelVsRope_Loxo_one___closed__1(void){
_start:
{
lean_object* v___x_389_; lean_object* v___x_390_; 
v___x_389_ = lean_obj_once(&lp_loxoRelVsRope_Loxo_one___closed__0, &lp_loxoRelVsRope_Loxo_one___closed__0_once, _init_lp_loxoRelVsRope_Loxo_one___closed__0);
v___x_390_ = lp_loxoRelVsRope_Loxo_diag(v___x_389_, v___x_389_);
return v___x_390_;
}
}
static lean_object* _init_lp_loxoRelVsRope_Loxo_one(void){
_start:
{
lean_object* v___x_391_; 
v___x_391_ = lean_obj_once(&lp_loxoRelVsRope_Loxo_one___closed__1, &lp_loxoRelVsRope_Loxo_one___closed__1_once, _init_lp_loxoRelVsRope_Loxo_one___closed__1);
return v___x_391_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_neg(lean_object* v_x_392_){
_start:
{
lean_object* v_a_393_; lean_object* v_b_394_; lean_object* v_c_395_; lean_object* v_d_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_447_; 
v_a_393_ = lean_ctor_get(v_x_392_, 0);
v_b_394_ = lean_ctor_get(v_x_392_, 1);
v_c_395_ = lean_ctor_get(v_x_392_, 2);
v_d_396_ = lean_ctor_get(v_x_392_, 3);
v_isSharedCheck_447_ = !lean_is_exclusive(v_x_392_);
if (v_isSharedCheck_447_ == 0)
{
v___x_398_ = v_x_392_;
v_isShared_399_ = v_isSharedCheck_447_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_d_396_);
lean_inc(v_c_395_);
lean_inc(v_b_394_);
lean_inc(v_a_393_);
lean_dec(v_x_392_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_447_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
lean_object* v_re_400_; lean_object* v_im_401_; lean_object* v___x_403_; uint8_t v_isShared_404_; uint8_t v_isSharedCheck_446_; 
v_re_400_ = lean_ctor_get(v_a_393_, 0);
v_im_401_ = lean_ctor_get(v_a_393_, 1);
v_isSharedCheck_446_ = !lean_is_exclusive(v_a_393_);
if (v_isSharedCheck_446_ == 0)
{
v___x_403_ = v_a_393_;
v_isShared_404_ = v_isSharedCheck_446_;
goto v_resetjp_402_;
}
else
{
lean_inc(v_im_401_);
lean_inc(v_re_400_);
lean_dec(v_a_393_);
v___x_403_ = lean_box(0);
v_isShared_404_ = v_isSharedCheck_446_;
goto v_resetjp_402_;
}
v_resetjp_402_:
{
lean_object* v_re_405_; lean_object* v_im_406_; lean_object* v___x_408_; uint8_t v_isShared_409_; uint8_t v_isSharedCheck_445_; 
v_re_405_ = lean_ctor_get(v_b_394_, 0);
v_im_406_ = lean_ctor_get(v_b_394_, 1);
v_isSharedCheck_445_ = !lean_is_exclusive(v_b_394_);
if (v_isSharedCheck_445_ == 0)
{
v___x_408_ = v_b_394_;
v_isShared_409_ = v_isSharedCheck_445_;
goto v_resetjp_407_;
}
else
{
lean_inc(v_im_406_);
lean_inc(v_re_405_);
lean_dec(v_b_394_);
v___x_408_ = lean_box(0);
v_isShared_409_ = v_isSharedCheck_445_;
goto v_resetjp_407_;
}
v_resetjp_407_:
{
lean_object* v_re_410_; lean_object* v_im_411_; lean_object* v___x_413_; uint8_t v_isShared_414_; uint8_t v_isSharedCheck_444_; 
v_re_410_ = lean_ctor_get(v_c_395_, 0);
v_im_411_ = lean_ctor_get(v_c_395_, 1);
v_isSharedCheck_444_ = !lean_is_exclusive(v_c_395_);
if (v_isSharedCheck_444_ == 0)
{
v___x_413_ = v_c_395_;
v_isShared_414_ = v_isSharedCheck_444_;
goto v_resetjp_412_;
}
else
{
lean_inc(v_im_411_);
lean_inc(v_re_410_);
lean_dec(v_c_395_);
v___x_413_ = lean_box(0);
v_isShared_414_ = v_isSharedCheck_444_;
goto v_resetjp_412_;
}
v_resetjp_412_:
{
lean_object* v_re_415_; lean_object* v_im_416_; lean_object* v___x_418_; uint8_t v_isShared_419_; uint8_t v_isSharedCheck_443_; 
v_re_415_ = lean_ctor_get(v_d_396_, 0);
v_im_416_ = lean_ctor_get(v_d_396_, 1);
v_isSharedCheck_443_ = !lean_is_exclusive(v_d_396_);
if (v_isSharedCheck_443_ == 0)
{
v___x_418_ = v_d_396_;
v_isShared_419_ = v_isSharedCheck_443_;
goto v_resetjp_417_;
}
else
{
lean_inc(v_im_416_);
lean_inc(v_re_415_);
lean_dec(v_d_396_);
v___x_418_ = lean_box(0);
v_isShared_419_ = v_isSharedCheck_443_;
goto v_resetjp_417_;
}
v_resetjp_417_:
{
lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_423_; 
v___x_420_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_re_400_);
v___x_421_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_im_401_);
if (v_isShared_419_ == 0)
{
lean_ctor_set(v___x_418_, 1, v___x_421_);
lean_ctor_set(v___x_418_, 0, v___x_420_);
v___x_423_ = v___x_418_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_442_; 
v_reuseFailAlloc_442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_442_, 0, v___x_420_);
lean_ctor_set(v_reuseFailAlloc_442_, 1, v___x_421_);
v___x_423_ = v_reuseFailAlloc_442_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_427_; 
v___x_424_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_re_405_);
v___x_425_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_im_406_);
if (v_isShared_414_ == 0)
{
lean_ctor_set(v___x_413_, 1, v___x_425_);
lean_ctor_set(v___x_413_, 0, v___x_424_);
v___x_427_ = v___x_413_;
goto v_reusejp_426_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v___x_424_);
lean_ctor_set(v_reuseFailAlloc_441_, 1, v___x_425_);
v___x_427_ = v_reuseFailAlloc_441_;
goto v_reusejp_426_;
}
v_reusejp_426_:
{
lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_431_; 
v___x_428_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_re_410_);
v___x_429_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_im_411_);
if (v_isShared_409_ == 0)
{
lean_ctor_set(v___x_408_, 1, v___x_429_);
lean_ctor_set(v___x_408_, 0, v___x_428_);
v___x_431_ = v___x_408_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_440_; 
v_reuseFailAlloc_440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_440_, 0, v___x_428_);
lean_ctor_set(v_reuseFailAlloc_440_, 1, v___x_429_);
v___x_431_ = v_reuseFailAlloc_440_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_435_; 
v___x_432_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_re_415_);
v___x_433_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_im_416_);
if (v_isShared_404_ == 0)
{
lean_ctor_set(v___x_403_, 1, v___x_433_);
lean_ctor_set(v___x_403_, 0, v___x_432_);
v___x_435_ = v___x_403_;
goto v_reusejp_434_;
}
else
{
lean_object* v_reuseFailAlloc_439_; 
v_reuseFailAlloc_439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_439_, 0, v___x_432_);
lean_ctor_set(v_reuseFailAlloc_439_, 1, v___x_433_);
v___x_435_ = v_reuseFailAlloc_439_;
goto v_reusejp_434_;
}
v_reusejp_434_:
{
lean_object* v___x_437_; 
if (v_isShared_399_ == 0)
{
lean_ctor_set(v___x_398_, 3, v___x_435_);
lean_ctor_set(v___x_398_, 2, v___x_431_);
lean_ctor_set(v___x_398_, 1, v___x_427_);
lean_ctor_set(v___x_398_, 0, v___x_423_);
v___x_437_ = v___x_398_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_438_; 
v_reuseFailAlloc_438_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_438_, 0, v___x_423_);
lean_ctor_set(v_reuseFailAlloc_438_, 1, v___x_427_);
lean_ctor_set(v_reuseFailAlloc_438_, 2, v___x_431_);
lean_ctor_set(v_reuseFailAlloc_438_, 3, v___x_435_);
v___x_437_ = v_reuseFailAlloc_438_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
return v___x_437_;
}
}
}
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_inv(lean_object* v_x_448_){
_start:
{
lean_object* v_b_449_; lean_object* v_c_450_; lean_object* v_a_451_; lean_object* v_d_452_; lean_object* v___x_454_; uint8_t v_isShared_455_; uint8_t v_isSharedCheck_481_; 
v_b_449_ = lean_ctor_get(v_x_448_, 1);
v_c_450_ = lean_ctor_get(v_x_448_, 2);
v_a_451_ = lean_ctor_get(v_x_448_, 0);
v_d_452_ = lean_ctor_get(v_x_448_, 3);
v_isSharedCheck_481_ = !lean_is_exclusive(v_x_448_);
if (v_isSharedCheck_481_ == 0)
{
v___x_454_ = v_x_448_;
v_isShared_455_ = v_isSharedCheck_481_;
goto v_resetjp_453_;
}
else
{
lean_inc(v_d_452_);
lean_inc(v_c_450_);
lean_inc(v_b_449_);
lean_inc(v_a_451_);
lean_dec(v_x_448_);
v___x_454_ = lean_box(0);
v_isShared_455_ = v_isSharedCheck_481_;
goto v_resetjp_453_;
}
v_resetjp_453_:
{
lean_object* v_re_456_; lean_object* v_im_457_; lean_object* v___x_459_; uint8_t v_isShared_460_; uint8_t v_isSharedCheck_480_; 
v_re_456_ = lean_ctor_get(v_b_449_, 0);
v_im_457_ = lean_ctor_get(v_b_449_, 1);
v_isSharedCheck_480_ = !lean_is_exclusive(v_b_449_);
if (v_isSharedCheck_480_ == 0)
{
v___x_459_ = v_b_449_;
v_isShared_460_ = v_isSharedCheck_480_;
goto v_resetjp_458_;
}
else
{
lean_inc(v_im_457_);
lean_inc(v_re_456_);
lean_dec(v_b_449_);
v___x_459_ = lean_box(0);
v_isShared_460_ = v_isSharedCheck_480_;
goto v_resetjp_458_;
}
v_resetjp_458_:
{
lean_object* v_re_461_; lean_object* v_im_462_; lean_object* v___x_464_; uint8_t v_isShared_465_; uint8_t v_isSharedCheck_479_; 
v_re_461_ = lean_ctor_get(v_c_450_, 0);
v_im_462_ = lean_ctor_get(v_c_450_, 1);
v_isSharedCheck_479_ = !lean_is_exclusive(v_c_450_);
if (v_isSharedCheck_479_ == 0)
{
v___x_464_ = v_c_450_;
v_isShared_465_ = v_isSharedCheck_479_;
goto v_resetjp_463_;
}
else
{
lean_inc(v_im_462_);
lean_inc(v_re_461_);
lean_dec(v_c_450_);
v___x_464_ = lean_box(0);
v_isShared_465_ = v_isSharedCheck_479_;
goto v_resetjp_463_;
}
v_resetjp_463_:
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_469_; 
v___x_466_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_re_456_);
v___x_467_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_im_457_);
if (v_isShared_465_ == 0)
{
lean_ctor_set(v___x_464_, 1, v___x_467_);
lean_ctor_set(v___x_464_, 0, v___x_466_);
v___x_469_ = v___x_464_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_478_; 
v_reuseFailAlloc_478_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_478_, 0, v___x_466_);
lean_ctor_set(v_reuseFailAlloc_478_, 1, v___x_467_);
v___x_469_ = v_reuseFailAlloc_478_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_473_; 
v___x_470_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_re_461_);
v___x_471_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_im_462_);
if (v_isShared_460_ == 0)
{
lean_ctor_set(v___x_459_, 1, v___x_471_);
lean_ctor_set(v___x_459_, 0, v___x_470_);
v___x_473_ = v___x_459_;
goto v_reusejp_472_;
}
else
{
lean_object* v_reuseFailAlloc_477_; 
v_reuseFailAlloc_477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_477_, 0, v___x_470_);
lean_ctor_set(v_reuseFailAlloc_477_, 1, v___x_471_);
v___x_473_ = v_reuseFailAlloc_477_;
goto v_reusejp_472_;
}
v_reusejp_472_:
{
lean_object* v___x_475_; 
if (v_isShared_455_ == 0)
{
lean_ctor_set(v___x_454_, 3, v_a_451_);
lean_ctor_set(v___x_454_, 2, v___x_473_);
lean_ctor_set(v___x_454_, 1, v___x_469_);
lean_ctor_set(v___x_454_, 0, v_d_452_);
v___x_475_ = v___x_454_;
goto v_reusejp_474_;
}
else
{
lean_object* v_reuseFailAlloc_476_; 
v_reuseFailAlloc_476_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_476_, 0, v_d_452_);
lean_ctor_set(v_reuseFailAlloc_476_, 1, v___x_469_);
lean_ctor_set(v_reuseFailAlloc_476_, 2, v___x_473_);
lean_ctor_set(v_reuseFailAlloc_476_, 3, v_a_451_);
v___x_475_ = v_reuseFailAlloc_476_;
goto v_reusejp_474_;
}
v_reusejp_474_:
{
return v___x_475_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_tr(lean_object* v_x_482_){
_start:
{
lean_object* v_a_483_; lean_object* v_d_484_; lean_object* v_re_485_; lean_object* v_im_486_; lean_object* v_re_487_; lean_object* v_im_488_; lean_object* v___x_490_; uint8_t v_isShared_491_; uint8_t v_isSharedCheck_497_; 
v_a_483_ = lean_ctor_get(v_x_482_, 0);
lean_inc_ref(v_a_483_);
v_d_484_ = lean_ctor_get(v_x_482_, 3);
lean_inc_ref(v_d_484_);
lean_dec_ref(v_x_482_);
v_re_485_ = lean_ctor_get(v_a_483_, 0);
lean_inc(v_re_485_);
v_im_486_ = lean_ctor_get(v_a_483_, 1);
lean_inc(v_im_486_);
lean_dec_ref(v_a_483_);
v_re_487_ = lean_ctor_get(v_d_484_, 0);
v_im_488_ = lean_ctor_get(v_d_484_, 1);
v_isSharedCheck_497_ = !lean_is_exclusive(v_d_484_);
if (v_isSharedCheck_497_ == 0)
{
v___x_490_ = v_d_484_;
v_isShared_491_ = v_isSharedCheck_497_;
goto v_resetjp_489_;
}
else
{
lean_inc(v_im_488_);
lean_inc(v_re_487_);
lean_dec(v_d_484_);
v___x_490_ = lean_box(0);
v_isShared_491_ = v_isSharedCheck_497_;
goto v_resetjp_489_;
}
v_resetjp_489_:
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_495_; 
v___x_492_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_re_485_, v_re_487_);
v___x_493_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_im_486_, v_im_488_);
if (v_isShared_491_ == 0)
{
lean_ctor_set(v___x_490_, 1, v___x_493_);
lean_ctor_set(v___x_490_, 0, v___x_492_);
v___x_495_ = v___x_490_;
goto v_reusejp_494_;
}
else
{
lean_object* v_reuseFailAlloc_496_; 
v_reuseFailAlloc_496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_496_, 0, v___x_492_);
lean_ctor_set(v_reuseFailAlloc_496_, 1, v___x_493_);
v___x_495_ = v_reuseFailAlloc_496_;
goto v_reusejp_494_;
}
v_reusejp_494_:
{
return v___x_495_;
}
}
}
}
static lean_object* _init_lp_loxoRelVsRope_Loxo_A(void){
_start:
{
lean_object* v___x_498_; lean_object* v_re_499_; lean_object* v_im_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; 
v___x_498_ = lp_mathlib_Complex_I;
v_re_499_ = lean_ctor_get(v___x_498_, 0);
v_im_500_ = lean_ctor_get(v___x_498_, 1);
lean_inc(v_re_499_);
v___x_501_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_re_499_);
lean_inc(v_im_500_);
v___x_502_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_im_500_);
v___x_503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_503_, 0, v___x_501_);
lean_ctor_set(v___x_503_, 1, v___x_502_);
v___x_504_ = lp_loxoRelVsRope_Loxo_diag(v___x_498_, v___x_503_);
return v___x_504_;
}
}
static lean_object* _init_lp_loxoRelVsRope_Loxo_B(void){
_start:
{
lean_object* v___x_505_; lean_object* v_re_506_; lean_object* v_im_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; 
v___x_505_ = lean_obj_once(&lp_loxoRelVsRope_Loxo_one___closed__0, &lp_loxoRelVsRope_Loxo_one___closed__0_once, _init_lp_loxoRelVsRope_Loxo_one___closed__0);
v_re_506_ = lean_ctor_get(v___x_505_, 0);
v_im_507_ = lean_ctor_get(v___x_505_, 1);
v___x_508_ = lean_obj_once(&lp_loxoRelVsRope_Loxo_diag___closed__0, &lp_loxoRelVsRope_Loxo_diag___closed__0_once, _init_lp_loxoRelVsRope_Loxo_diag___closed__0);
lean_inc(v_re_506_);
v___x_509_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_re_506_);
lean_inc(v_im_507_);
v___x_510_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_im_507_);
v___x_511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_511_, 0, v___x_509_);
lean_ctor_set(v___x_511_, 1, v___x_510_);
v___x_512_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_512_, 0, v___x_508_);
lean_ctor_set(v___x_512_, 1, v___x_505_);
lean_ctor_set(v___x_512_, 2, v___x_511_);
lean_ctor_set(v___x_512_, 3, v___x_508_);
return v___x_512_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_upper(lean_object* v_z_513_){
_start:
{
lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; 
v___x_514_ = lean_obj_once(&lp_loxoRelVsRope_Loxo_one___closed__0, &lp_loxoRelVsRope_Loxo_one___closed__0_once, _init_lp_loxoRelVsRope_Loxo_one___closed__0);
v___x_515_ = lean_obj_once(&lp_loxoRelVsRope_Loxo_diag___closed__0, &lp_loxoRelVsRope_Loxo_diag___closed__0_once, _init_lp_loxoRelVsRope_Loxo_diag___closed__0);
v___x_516_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_516_, 0, v___x_514_);
lean_ctor_set(v___x_516_, 1, v_z_513_);
lean_ctor_set(v___x_516_, 2, v___x_515_);
lean_ctor_set(v___x_516_, 3, v___x_514_);
return v___x_516_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_lower(lean_object* v_z_517_){
_start:
{
lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; 
v___x_518_ = lean_obj_once(&lp_loxoRelVsRope_Loxo_one___closed__0, &lp_loxoRelVsRope_Loxo_one___closed__0_once, _init_lp_loxoRelVsRope_Loxo_one___closed__0);
v___x_519_ = lean_obj_once(&lp_loxoRelVsRope_Loxo_diag___closed__0, &lp_loxoRelVsRope_Loxo_diag___closed__0_once, _init_lp_loxoRelVsRope_Loxo_diag___closed__0);
v___x_520_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_520_, 0, v___x_518_);
lean_ctor_set(v___x_520_, 1, v___x_519_);
lean_ctor_set(v___x_520_, 2, v_z_517_);
lean_ctor_set(v___x_520_, 3, v___x_518_);
return v___x_520_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_quarter(lean_object* v_x_521_){
_start:
{
lean_object* v_fst_522_; lean_object* v_snd_523_; lean_object* v___x_525_; uint8_t v_isShared_526_; uint8_t v_isSharedCheck_531_; 
v_fst_522_ = lean_ctor_get(v_x_521_, 0);
v_snd_523_ = lean_ctor_get(v_x_521_, 1);
v_isSharedCheck_531_ = !lean_is_exclusive(v_x_521_);
if (v_isSharedCheck_531_ == 0)
{
v___x_525_ = v_x_521_;
v_isShared_526_ = v_isSharedCheck_531_;
goto v_resetjp_524_;
}
else
{
lean_inc(v_snd_523_);
lean_inc(v_fst_522_);
lean_dec(v_x_521_);
v___x_525_ = lean_box(0);
v_isShared_526_ = v_isSharedCheck_531_;
goto v_resetjp_524_;
}
v_resetjp_524_:
{
lean_object* v___x_527_; lean_object* v___x_529_; 
v___x_527_ = l_Rat_neg(v_snd_523_);
if (v_isShared_526_ == 0)
{
lean_ctor_set(v___x_525_, 1, v_fst_522_);
lean_ctor_set(v___x_525_, 0, v___x_527_);
v___x_529_ = v___x_525_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v___x_527_);
lean_ctor_set(v_reuseFailAlloc_530_, 1, v_fst_522_);
v___x_529_ = v_reuseFailAlloc_530_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
return v___x_529_;
}
}
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_bil(lean_object* v_a_532_, lean_object* v_b_533_, lean_object* v_c_534_, lean_object* v_d_535_, lean_object* v_x_536_, lean_object* v_y_537_){
_start:
{
lean_object* v_fst_538_; lean_object* v_snd_539_; lean_object* v_fst_540_; lean_object* v_snd_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; 
v_fst_538_ = lean_ctor_get(v_x_536_, 0);
lean_inc(v_fst_538_);
v_snd_539_ = lean_ctor_get(v_x_536_, 1);
lean_inc(v_snd_539_);
lean_dec_ref(v_x_536_);
v_fst_540_ = lean_ctor_get(v_y_537_, 0);
lean_inc_n(v_fst_540_, 2);
v_snd_541_ = lean_ctor_get(v_y_537_, 1);
lean_inc_n(v_snd_541_, 2);
lean_dec_ref(v_y_537_);
v___x_542_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_a_532_, v_fst_540_);
v___x_543_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_b_533_, v_snd_541_);
v___x_544_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v___x_542_, v___x_543_);
v___x_545_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_fst_538_, v___x_544_);
v___x_546_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_c_534_, v_fst_540_);
v___x_547_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_d_535_, v_snd_541_);
v___x_548_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v___x_546_, v___x_547_);
v___x_549_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_snd_539_, v___x_548_);
v___x_550_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v___x_545_, v___x_549_);
return v___x_550_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_phase(lean_object* v_g_551_, lean_object* v_w_552_, lean_object* v_p_553_){
_start:
{
lean_object* v_fst_554_; lean_object* v_snd_555_; lean_object* v___x_557_; uint8_t v_isShared_558_; uint8_t v_isSharedCheck_566_; 
v_fst_554_ = lean_ctor_get(v_p_553_, 0);
v_snd_555_ = lean_ctor_get(v_p_553_, 1);
v_isSharedCheck_566_ = !lean_is_exclusive(v_p_553_);
if (v_isSharedCheck_566_ == 0)
{
v___x_557_ = v_p_553_;
v_isShared_558_ = v_isSharedCheck_566_;
goto v_resetjp_556_;
}
else
{
lean_inc(v_snd_555_);
lean_inc(v_fst_554_);
lean_dec(v_p_553_);
v___x_557_ = lean_box(0);
v_isShared_558_ = v_isSharedCheck_566_;
goto v_resetjp_556_;
}
v_resetjp_556_:
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_564_; 
lean_inc(v_fst_554_);
v___x_559_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_w_552_, v_fst_554_);
v___x_560_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_g_551_, v_fst_554_);
v___x_561_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v_snd_555_, v___x_560_);
v___x_562_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v___x_561_);
if (v_isShared_558_ == 0)
{
lean_ctor_set(v___x_557_, 1, v___x_562_);
lean_ctor_set(v___x_557_, 0, v___x_559_);
v___x_564_ = v___x_557_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_565_; 
v_reuseFailAlloc_565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_565_, 0, v___x_559_);
lean_ctor_set(v_reuseFailAlloc_565_, 1, v___x_562_);
v___x_564_ = v_reuseFailAlloc_565_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
return v___x_564_;
}
}
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_npowRec___at___00Loxo_oscillator_spec__0(lean_object* v_x_567_, lean_object* v_x_568_){
_start:
{
lean_object* v_zero_569_; uint8_t v_isZero_570_; 
v_zero_569_ = lean_unsigned_to_nat(0u);
v_isZero_570_ = lean_nat_dec_eq(v_x_567_, v_zero_569_);
if (v_isZero_570_ == 1)
{
lean_object* v___x_571_; 
lean_dec(v_x_568_);
v___x_571_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_one;
return v___x_571_;
}
else
{
lean_object* v_one_572_; lean_object* v_n_573_; lean_object* v___x_574_; lean_object* v___x_575_; 
v_one_572_ = lean_unsigned_to_nat(1u);
v_n_573_ = lean_nat_sub(v_x_567_, v_one_572_);
lean_inc(v_x_568_);
v___x_574_ = lp_loxoRelVsRope_npowRec___at___00Loxo_oscillator_spec__0(v_n_573_, v_x_568_);
lean_dec(v_n_573_);
v___x_575_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v___x_574_, v_x_568_);
return v___x_575_;
}
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_npowRec___at___00Loxo_oscillator_spec__0___boxed(lean_object* v_x_576_, lean_object* v_x_577_){
_start:
{
lean_object* v_res_578_; 
v_res_578_ = lp_loxoRelVsRope_npowRec___at___00Loxo_oscillator_spec__0(v_x_576_, v_x_577_);
lean_dec(v_x_576_);
return v_res_578_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__4(lean_object* v_a_579_){
_start:
{
lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_580_ = lean_nat_to_int(v_a_579_);
v___x_581_ = l_Rat_ofInt(v___x_580_);
return v___x_581_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3___lam__0(lean_object* v___x_582_, lean_object* v_x_583_){
_start:
{
lean_inc_ref(v___x_582_);
return v___x_582_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3___lam__0___boxed(lean_object* v___x_584_, lean_object* v_x_585_){
_start:
{
lean_object* v_res_586_; 
v_res_586_ = lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3___lam__0(v___x_584_, v_x_585_);
lean_dec(v_x_585_);
lean_dec_ref(v___x_584_);
return v_res_586_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3(lean_object* v_a_587_){
_start:
{
lean_object* v___x_588_; lean_object* v___f_589_; 
v___x_588_ = lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__4(v_a_587_);
v___f_589_ = lean_alloc_closure((void*)(lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3___lam__0___boxed), 2, 1);
lean_closure_set(v___f_589_, 0, v___x_588_);
return v___f_589_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2(lean_object* v_a_590_){
_start:
{
lean_object* v___x_591_; 
v___x_591_ = lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3(v_a_590_);
return v___x_591_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Nat_cast___at___00Loxo_oscillator_spec__1(lean_object* v_a_592_){
_start:
{
lean_object* v___x_593_; 
v___x_593_ = lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3(v_a_592_);
return v___x_593_;
}
}
static lean_object* _init_lp_loxoRelVsRope_Loxo_oscillator___closed__0(void){
_start:
{
lean_object* v___x_594_; lean_object* v___x_595_; 
v___x_594_ = lean_unsigned_to_nat(2u);
v___x_595_ = lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3(v___x_594_);
return v___x_595_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_oscillator(lean_object* v_g_596_, lean_object* v_w_597_, lean_object* v_p_598_){
_start:
{
lean_object* v_fst_599_; lean_object* v_snd_600_; lean_object* v___x_602_; uint8_t v_isShared_603_; uint8_t v_isSharedCheck_618_; 
v_fst_599_ = lean_ctor_get(v_p_598_, 0);
v_snd_600_ = lean_ctor_get(v_p_598_, 1);
v_isSharedCheck_618_ = !lean_is_exclusive(v_p_598_);
if (v_isSharedCheck_618_ == 0)
{
v___x_602_ = v_p_598_;
v_isShared_603_ = v_isSharedCheck_618_;
goto v_resetjp_601_;
}
else
{
lean_inc(v_snd_600_);
lean_inc(v_fst_599_);
lean_dec(v_p_598_);
v___x_602_ = lean_box(0);
v_isShared_603_ = v_isSharedCheck_618_;
goto v_resetjp_601_;
}
v_resetjp_601_:
{
lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_616_; 
v___x_604_ = lean_unsigned_to_nat(2u);
v___x_605_ = lp_loxoRelVsRope_npowRec___at___00Loxo_oscillator_spec__0(v___x_604_, v_w_597_);
lean_inc(v_g_596_);
v___x_606_ = lp_loxoRelVsRope_npowRec___at___00Loxo_oscillator_spec__0(v___x_604_, v_g_596_);
v___x_607_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v___x_605_, v___x_606_);
v___x_608_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v___x_607_);
v___x_609_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v___x_608_, v_fst_599_);
v___x_610_ = lean_obj_once(&lp_loxoRelVsRope_Loxo_oscillator___closed__0, &lp_loxoRelVsRope_Loxo_oscillator___closed__0_once, _init_lp_loxoRelVsRope_Loxo_oscillator___closed__0);
v___x_611_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v___x_610_, v_g_596_);
lean_inc(v_snd_600_);
v___x_612_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v___x_611_, v_snd_600_);
v___x_613_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v___x_612_);
v___x_614_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v___x_609_, v___x_613_);
if (v_isShared_603_ == 0)
{
lean_ctor_set(v___x_602_, 1, v___x_614_);
lean_ctor_set(v___x_602_, 0, v_snd_600_);
v___x_616_ = v___x_602_;
goto v_reusejp_615_;
}
else
{
lean_object* v_reuseFailAlloc_617_; 
v_reuseFailAlloc_617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_617_, 0, v_snd_600_);
lean_ctor_set(v_reuseFailAlloc_617_, 1, v___x_614_);
v___x_616_ = v_reuseFailAlloc_617_;
goto v_reusejp_615_;
}
v_reusejp_615_:
{
return v___x_616_;
}
}
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_abs___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__1(lean_object* v_a_619_){
_start:
{
lean_object* v___x_620_; uint8_t v___x_621_; 
lean_inc_ref_n(v_a_619_, 2);
v___x_620_ = l_Rat_neg(v_a_619_);
lean_inc_ref(v___x_620_);
v___x_621_ = l_Rat_instDecidableLe(v_a_619_, v___x_620_);
if (v___x_621_ == 0)
{
lean_dec_ref(v___x_620_);
return v_a_619_;
}
else
{
lean_dec_ref(v_a_619_);
return v___x_620_;
}
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_CauSeq_const___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__5___redArg___lam__0(lean_object* v_x_622_, lean_object* v_x_623_){
_start:
{
lean_inc_ref(v_x_622_);
return v_x_622_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_CauSeq_const___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__5___redArg___lam__0___boxed(lean_object* v_x_624_, lean_object* v_x_625_){
_start:
{
lean_object* v_res_626_; 
v_res_626_ = lp_loxoRelVsRope_CauSeq_const___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__5___redArg___lam__0(v_x_624_, v_x_625_);
lean_dec(v_x_625_);
lean_dec_ref(v_x_624_);
return v_res_626_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_CauSeq_const___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_x_627_){
_start:
{
lean_object* v___f_628_; 
v___f_628_ = lean_alloc_closure((void*)(lp_loxoRelVsRope_CauSeq_const___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__5___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_628_, 0, v_x_627_);
return v___f_628_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_CauSeq_const___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__5(lean_object* v_inst_629_, lean_object* v_abv_630_, lean_object* v_inst_631_, lean_object* v_x_632_){
_start:
{
lean_object* v___f_633_; 
v___f_633_ = lean_alloc_closure((void*)(lp_loxoRelVsRope_CauSeq_const___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__5___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_633_, 0, v_x_632_);
return v___f_633_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_CauSeq_const___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__5___boxed(lean_object* v_inst_634_, lean_object* v_abv_635_, lean_object* v_inst_636_, lean_object* v_x_637_){
_start:
{
lean_object* v_res_638_; 
v_res_638_ = lp_loxoRelVsRope_CauSeq_const___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__5(v_inst_634_, v_abv_635_, v_inst_636_, v_x_637_);
lean_dec_ref(v_abv_635_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__4_spec__5(lean_object* v_a_639_){
_start:
{
lean_object* v___x_640_; 
v___x_640_ = lean_nat_to_int(v_a_639_);
return v___x_640_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Int_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Loxo_oscillator_spec__1_spec__2_spec__3_spec__4_spec__6(lean_object* v_a_641_){
_start:
{
lean_object* v___x_642_; 
v___x_642_ = l_Rat_ofInt(v_a_641_);
return v___x_642_;
}
}
LEAN_EXPORT lean_object* lp_loxoRelVsRope_Loxo_spiral(lean_object* v_g_643_, lean_object* v_w_644_, lean_object* v_x_645_){
_start:
{
lean_object* v_fst_646_; lean_object* v_snd_647_; lean_object* v___x_649_; uint8_t v_isShared_650_; uint8_t v_isSharedCheck_663_; 
v_fst_646_ = lean_ctor_get(v_x_645_, 0);
v_snd_647_ = lean_ctor_get(v_x_645_, 1);
v_isSharedCheck_663_ = !lean_is_exclusive(v_x_645_);
if (v_isSharedCheck_663_ == 0)
{
v___x_649_ = v_x_645_;
v_isShared_650_ = v_isSharedCheck_663_;
goto v_resetjp_648_;
}
else
{
lean_inc(v_snd_647_);
lean_inc(v_fst_646_);
lean_dec(v_x_645_);
v___x_649_ = lean_box(0);
v_isShared_650_ = v_isSharedCheck_663_;
goto v_resetjp_648_;
}
v_resetjp_648_:
{
lean_object* v___x_651_; lean_object* v___x_652_; lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_661_; 
lean_inc(v_g_643_);
v___x_651_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v_g_643_);
lean_inc(v_fst_646_);
v___x_652_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v___x_651_, v_fst_646_);
lean_inc(v_snd_647_);
lean_inc(v_w_644_);
v___x_653_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_w_644_, v_snd_647_);
v___x_654_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v___x_653_);
v___x_655_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v___x_652_, v___x_654_);
v___x_656_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_w_644_, v_fst_646_);
v___x_657_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul(v_g_643_, v_snd_647_);
v___x_658_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg(v___x_657_);
v___x_659_ = lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add(v___x_656_, v___x_658_);
if (v_isShared_650_ == 0)
{
lean_ctor_set(v___x_649_, 1, v___x_659_);
lean_ctor_set(v___x_649_, 0, v___x_655_);
v___x_661_ = v___x_649_;
goto v_reusejp_660_;
}
else
{
lean_object* v_reuseFailAlloc_662_; 
v_reuseFailAlloc_662_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_662_, 0, v___x_655_);
lean_ctor_set(v_reuseFailAlloc_662_, 1, v___x_659_);
v___x_661_ = v_reuseFailAlloc_662_;
goto v_reusejp_660_;
}
v_reusejp_660_:
{
return v___x_661_;
}
}
}
}
lean_object* runtime_initialize_Init(uint8_t builtin);
lean_object* runtime_initialize_mathlib_Mathlib_Analysis_SpecialFunctions_Trigonometric_Basic(uint8_t builtin);
lean_object* runtime_initialize_mathlib_Mathlib_Analysis_SpecialFunctions_Log_Basic(uint8_t builtin);
lean_object* runtime_initialize_mathlib_Mathlib_Tactic_Linarith(uint8_t builtin);
lean_object* runtime_initialize_mathlib_Mathlib_Tactic_Ring(uint8_t builtin);
lean_object* runtime_initialize_mathlib_Mathlib_Tactic_FieldSimp(uint8_t builtin);
lean_object* runtime_initialize_mathlib_Mathlib_Tactic_Positivity(uint8_t builtin);
lean_object* runtime_initialize_mathlib_Mathlib_Tactic_NormNum(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_loxoRelVsRope_LoxoRelVsRope(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_mathlib_Mathlib_Analysis_SpecialFunctions_Trigonometric_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_mathlib_Mathlib_Analysis_SpecialFunctions_Log_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_mathlib_Mathlib_Tactic_Linarith(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_mathlib_Mathlib_Tactic_Ring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_mathlib_Mathlib_Tactic_FieldSimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_mathlib_Mathlib_Tactic_Positivity(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_mathlib_Mathlib_Tactic_NormNum(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_loxoRelVsRope_Loxo_one = _init_lp_loxoRelVsRope_Loxo_one();
lean_mark_persistent(lp_loxoRelVsRope_Loxo_one);
lp_loxoRelVsRope_Loxo_A = _init_lp_loxoRelVsRope_Loxo_A();
lean_mark_persistent(lp_loxoRelVsRope_Loxo_A);
lp_loxoRelVsRope_Loxo_B = _init_lp_loxoRelVsRope_Loxo_B();
lean_mark_persistent(lp_loxoRelVsRope_Loxo_B);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_loxoRelVsRope_LoxoRelVsRope(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Analysis_SpecialFunctions_Trigonometric_Basic(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Analysis_SpecialFunctions_Log_Basic(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Tactic_Linarith(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Tactic_Ring(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Tactic_FieldSimp(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Tactic_Positivity(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Tactic_NormNum(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_loxoRelVsRope_LoxoRelVsRope(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Analysis_SpecialFunctions_Trigonometric_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Analysis_SpecialFunctions_Log_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Tactic_Linarith(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Tactic_Ring(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Tactic_FieldSimp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Tactic_Positivity(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Tactic_NormNum(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_loxoRelVsRope_LoxoRelVsRope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_loxoRelVsRope_LoxoRelVsRope(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_loxoRelVsRope_LoxoRelVsRope(builtin);
}
#ifdef __cplusplus
}
#endif

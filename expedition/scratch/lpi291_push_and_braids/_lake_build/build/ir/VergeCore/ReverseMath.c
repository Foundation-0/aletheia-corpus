// Lean compiler output
// Module: VergeCore.ReverseMath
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_removeAx(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_removeAx___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_MemAx_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_MemAx_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_removeAx_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_removeAx_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_removeAx_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_removeAx_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_var_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_var_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_const_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_const_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_add_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_add_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_mul_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_mul_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_instDecidableEqEqTerm_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instDecidableEqEqTerm_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_instDecidableEqEqTerm(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instDecidableEqEqTerm___boxed(lean_object*, lean_object*);
static const lean_string_object lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "VergeCore.EqTerm.var"};
static const lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__0 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__0_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__0_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__1 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__1_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__1_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__2 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__2_value;
static lean_once_cell_t lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__3;
static lean_once_cell_t lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__4;
static const lean_string_object lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "VergeCore.EqTerm.const"};
static const lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__5 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__5_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__5_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__6 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__6_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__6_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__7 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__7_value;
static const lean_string_object lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "VergeCore.EqTerm.add"};
static const lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__8 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__8_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__8_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__9 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__9_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__9_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__10 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__10_value;
static const lean_string_object lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "VergeCore.EqTerm.mul"};
static const lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__11 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__11_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__11_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__12 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__12_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__12_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__13 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__13_value;
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object lp_VergeCore_VergeCore_instReprEqTerm___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_VergeCore_VergeCore_instReprEqTerm_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_VergeCore_VergeCore_instReprEqTerm___closed__0 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm___closed__0_value;
LEAN_EXPORT const lean_object* lp_VergeCore_VergeCore_instReprEqTerm = (const lean_object*)&lp_VergeCore_VergeCore_instReprEqTerm___closed__0_value;
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_instDecidableEqEquation_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instDecidableEqEquation_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_instDecidableEqEquation(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instDecidableEqEquation___boxed(lean_object*, lean_object*);
static const lean_string_object lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__0 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__0_value;
static const lean_string_object lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lhs"};
static const lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__1 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__1_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__1_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__2 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__2_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__2_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__3 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__3_value;
static const lean_string_object lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__4 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__4_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__4_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__5 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__5_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__3_value),((lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__5_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__6 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__6_value;
static lean_once_cell_t lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__7;
static const lean_string_object lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__8 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__8_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__8_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__9 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__9_value;
static const lean_string_object lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rhs"};
static const lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__10 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__10_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__10_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__11 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__11_value;
static const lean_string_object lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__12 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__12_value;
static lean_once_cell_t lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__13;
static lean_once_cell_t lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__14;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__0_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__15 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__15_value;
static const lean_ctor_object lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__12_value)}};
static const lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__16 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__16_value;
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEquation_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object lp_VergeCore_VergeCore_instReprEquation___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_VergeCore_VergeCore_instReprEquation_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_VergeCore_VergeCore_instReprEquation___closed__0 = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation___closed__0_value;
LEAN_EXPORT const lean_object* lp_VergeCore_VergeCore_instReprEquation = (const lean_object*)&lp_VergeCore_VergeCore_instReprEquation___closed__0_value;
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_substEqTerm(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_evalEqTerm___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_evalEqTerm(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_instReprEqTerm_repr_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_instReprEqTerm_repr_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_removeAx(lean_object* v_target_1_, lean_object* v_x_2_){
_start:
{
if (lean_obj_tag(v_x_2_) == 0)
{
return v_x_2_;
}
else
{
lean_object* v_head_3_; lean_object* v_tail_4_; lean_object* v___x_6_; uint8_t v_isShared_7_; uint8_t v_isSharedCheck_14_; 
v_head_3_ = lean_ctor_get(v_x_2_, 0);
v_tail_4_ = lean_ctor_get(v_x_2_, 1);
v_isSharedCheck_14_ = !lean_is_exclusive(v_x_2_);
if (v_isSharedCheck_14_ == 0)
{
v___x_6_ = v_x_2_;
v_isShared_7_ = v_isSharedCheck_14_;
goto v_resetjp_5_;
}
else
{
lean_inc(v_tail_4_);
lean_inc(v_head_3_);
lean_dec(v_x_2_);
v___x_6_ = lean_box(0);
v_isShared_7_ = v_isSharedCheck_14_;
goto v_resetjp_5_;
}
v_resetjp_5_:
{
uint8_t v___x_8_; 
v___x_8_ = lean_nat_dec_eq(v_head_3_, v_target_1_);
if (v___x_8_ == 0)
{
lean_object* v___x_9_; lean_object* v___x_11_; 
v___x_9_ = lp_VergeCore_VergeCore_removeAx(v_target_1_, v_tail_4_);
if (v_isShared_7_ == 0)
{
lean_ctor_set(v___x_6_, 1, v___x_9_);
v___x_11_ = v___x_6_;
goto v_reusejp_10_;
}
else
{
lean_object* v_reuseFailAlloc_12_; 
v_reuseFailAlloc_12_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_12_, 0, v_head_3_);
lean_ctor_set(v_reuseFailAlloc_12_, 1, v___x_9_);
v___x_11_ = v_reuseFailAlloc_12_;
goto v_reusejp_10_;
}
v_reusejp_10_:
{
return v___x_11_;
}
}
else
{
lean_del_object(v___x_6_);
lean_dec(v_head_3_);
v_x_2_ = v_tail_4_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_removeAx___boxed(lean_object* v_target_15_, lean_object* v_x_16_){
_start:
{
lean_object* v_res_17_; 
v_res_17_ = lp_VergeCore_VergeCore_removeAx(v_target_15_, v_x_16_);
lean_dec(v_target_15_);
return v_res_17_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_MemAx_match__1_splitter___redArg(lean_object* v_x_18_, lean_object* v_h__1_19_, lean_object* v_h__2_20_){
_start:
{
if (lean_obj_tag(v_x_18_) == 0)
{
lean_object* v___x_21_; lean_object* v___x_22_; 
lean_dec(v_h__2_20_);
v___x_21_ = lean_box(0);
v___x_22_ = lean_apply_1(v_h__1_19_, v___x_21_);
return v___x_22_;
}
else
{
lean_object* v_head_23_; lean_object* v_tail_24_; lean_object* v___x_25_; 
lean_dec(v_h__1_19_);
v_head_23_ = lean_ctor_get(v_x_18_, 0);
lean_inc(v_head_23_);
v_tail_24_ = lean_ctor_get(v_x_18_, 1);
lean_inc(v_tail_24_);
lean_dec_ref_known(v_x_18_, 2);
v___x_25_ = lean_apply_2(v_h__2_20_, v_head_23_, v_tail_24_);
return v___x_25_;
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_MemAx_match__1_splitter(lean_object* v_motive_26_, lean_object* v_x_27_, lean_object* v_h__1_28_, lean_object* v_h__2_29_){
_start:
{
if (lean_obj_tag(v_x_27_) == 0)
{
lean_object* v___x_30_; lean_object* v___x_31_; 
lean_dec(v_h__2_29_);
v___x_30_ = lean_box(0);
v___x_31_ = lean_apply_1(v_h__1_28_, v___x_30_);
return v___x_31_;
}
else
{
lean_object* v_head_32_; lean_object* v_tail_33_; lean_object* v___x_34_; 
lean_dec(v_h__1_28_);
v_head_32_ = lean_ctor_get(v_x_27_, 0);
lean_inc(v_head_32_);
v_tail_33_ = lean_ctor_get(v_x_27_, 1);
lean_inc(v_tail_33_);
lean_dec_ref_known(v_x_27_, 2);
v___x_34_ = lean_apply_2(v_h__2_29_, v_head_32_, v_tail_33_);
return v___x_34_;
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_removeAx_match__1_splitter___redArg(uint8_t v_x_35_, lean_object* v_h__1_36_, lean_object* v_h__2_37_){
_start:
{
if (v_x_35_ == 0)
{
lean_object* v___x_38_; lean_object* v___x_39_; 
lean_dec(v_h__1_36_);
v___x_38_ = lean_box(0);
v___x_39_ = lean_apply_1(v_h__2_37_, v___x_38_);
return v___x_39_;
}
else
{
lean_object* v___x_40_; lean_object* v___x_41_; 
lean_dec(v_h__2_37_);
v___x_40_ = lean_box(0);
v___x_41_ = lean_apply_1(v_h__1_36_, v___x_40_);
return v___x_41_;
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_removeAx_match__1_splitter___redArg___boxed(lean_object* v_x_42_, lean_object* v_h__1_43_, lean_object* v_h__2_44_){
_start:
{
uint8_t v_x_24__boxed_45_; lean_object* v_res_46_; 
v_x_24__boxed_45_ = lean_unbox(v_x_42_);
v_res_46_ = lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_removeAx_match__1_splitter___redArg(v_x_24__boxed_45_, v_h__1_43_, v_h__2_44_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_removeAx_match__1_splitter(lean_object* v_motive_47_, uint8_t v_x_48_, lean_object* v_h__1_49_, lean_object* v_h__2_50_){
_start:
{
if (v_x_48_ == 0)
{
lean_object* v___x_51_; lean_object* v___x_52_; 
lean_dec(v_h__1_49_);
v___x_51_ = lean_box(0);
v___x_52_ = lean_apply_1(v_h__2_50_, v___x_51_);
return v___x_52_;
}
else
{
lean_object* v___x_53_; lean_object* v___x_54_; 
lean_dec(v_h__2_50_);
v___x_53_ = lean_box(0);
v___x_54_ = lean_apply_1(v_h__1_49_, v___x_53_);
return v___x_54_;
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_removeAx_match__1_splitter___boxed(lean_object* v_motive_55_, lean_object* v_x_56_, lean_object* v_h__1_57_, lean_object* v_h__2_58_){
_start:
{
uint8_t v_x_35__boxed_59_; lean_object* v_res_60_; 
v_x_35__boxed_59_ = lean_unbox(v_x_56_);
v_res_60_ = lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_removeAx_match__1_splitter(v_motive_55_, v_x_35__boxed_59_, v_h__1_57_, v_h__2_58_);
return v_res_60_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_ctorIdx___impl(lean_object* v_x_61_){
_start:
{
lean_object* v___x_62_; 
v___x_62_ = lean_obj_tag_nat(v_x_61_);
return v___x_62_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_ctorIdx___impl___boxed(lean_object* v_x_63_){
_start:
{
lean_object* v_res_64_; 
v_res_64_ = lp_VergeCore_VergeCore_EqTerm_ctorIdx___impl(v_x_63_);
lean_dec_ref(v_x_63_);
return v_res_64_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_ctorElim___redArg(lean_object* v_t_65_, lean_object* v_k_66_){
_start:
{
switch(lean_obj_tag(v_t_65_))
{
case 2:
{
lean_object* v_a_67_; lean_object* v_a_68_; lean_object* v___x_69_; 
v_a_67_ = lean_ctor_get(v_t_65_, 0);
lean_inc_ref(v_a_67_);
v_a_68_ = lean_ctor_get(v_t_65_, 1);
lean_inc_ref(v_a_68_);
lean_dec_ref_known(v_t_65_, 2);
v___x_69_ = lean_apply_2(v_k_66_, v_a_67_, v_a_68_);
return v___x_69_;
}
case 3:
{
lean_object* v_a_70_; lean_object* v_a_71_; lean_object* v___x_72_; 
v_a_70_ = lean_ctor_get(v_t_65_, 0);
lean_inc_ref(v_a_70_);
v_a_71_ = lean_ctor_get(v_t_65_, 1);
lean_inc_ref(v_a_71_);
lean_dec_ref_known(v_t_65_, 2);
v___x_72_ = lean_apply_2(v_k_66_, v_a_70_, v_a_71_);
return v___x_72_;
}
default: 
{
lean_object* v_a_73_; lean_object* v___x_74_; 
v_a_73_ = lean_ctor_get(v_t_65_, 0);
lean_inc(v_a_73_);
lean_dec_ref(v_t_65_);
v___x_74_ = lean_apply_1(v_k_66_, v_a_73_);
return v___x_74_;
}
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_ctorElim(lean_object* v_motive_75_, lean_object* v_ctorIdx_76_, lean_object* v_t_77_, lean_object* v_h_78_, lean_object* v_k_79_){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = lp_VergeCore_VergeCore_EqTerm_ctorElim___redArg(v_t_77_, v_k_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_ctorElim___boxed(lean_object* v_motive_81_, lean_object* v_ctorIdx_82_, lean_object* v_t_83_, lean_object* v_h_84_, lean_object* v_k_85_){
_start:
{
lean_object* v_res_86_; 
v_res_86_ = lp_VergeCore_VergeCore_EqTerm_ctorElim(v_motive_81_, v_ctorIdx_82_, v_t_83_, v_h_84_, v_k_85_);
lean_dec(v_ctorIdx_82_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_var_elim___redArg(lean_object* v_t_87_, lean_object* v_var_88_){
_start:
{
lean_object* v___x_89_; 
v___x_89_ = lp_VergeCore_VergeCore_EqTerm_ctorElim___redArg(v_t_87_, v_var_88_);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_var_elim(lean_object* v_motive_90_, lean_object* v_t_91_, lean_object* v_h_92_, lean_object* v_var_93_){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = lp_VergeCore_VergeCore_EqTerm_ctorElim___redArg(v_t_91_, v_var_93_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_const_elim___redArg(lean_object* v_t_95_, lean_object* v_const_96_){
_start:
{
lean_object* v___x_97_; 
v___x_97_ = lp_VergeCore_VergeCore_EqTerm_ctorElim___redArg(v_t_95_, v_const_96_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_const_elim(lean_object* v_motive_98_, lean_object* v_t_99_, lean_object* v_h_100_, lean_object* v_const_101_){
_start:
{
lean_object* v___x_102_; 
v___x_102_ = lp_VergeCore_VergeCore_EqTerm_ctorElim___redArg(v_t_99_, v_const_101_);
return v___x_102_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_add_elim___redArg(lean_object* v_t_103_, lean_object* v_add_104_){
_start:
{
lean_object* v___x_105_; 
v___x_105_ = lp_VergeCore_VergeCore_EqTerm_ctorElim___redArg(v_t_103_, v_add_104_);
return v___x_105_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_add_elim(lean_object* v_motive_106_, lean_object* v_t_107_, lean_object* v_h_108_, lean_object* v_add_109_){
_start:
{
lean_object* v___x_110_; 
v___x_110_ = lp_VergeCore_VergeCore_EqTerm_ctorElim___redArg(v_t_107_, v_add_109_);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_mul_elim___redArg(lean_object* v_t_111_, lean_object* v_mul_112_){
_start:
{
lean_object* v___x_113_; 
v___x_113_ = lp_VergeCore_VergeCore_EqTerm_ctorElim___redArg(v_t_111_, v_mul_112_);
return v___x_113_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_EqTerm_mul_elim(lean_object* v_motive_114_, lean_object* v_t_115_, lean_object* v_h_116_, lean_object* v_mul_117_){
_start:
{
lean_object* v___x_118_; 
v___x_118_ = lp_VergeCore_VergeCore_EqTerm_ctorElim___redArg(v_t_115_, v_mul_117_);
return v___x_118_;
}
}
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_instDecidableEqEqTerm_decEq(lean_object* v_x_119_, lean_object* v_x_120_){
_start:
{
switch(lean_obj_tag(v_x_119_))
{
case 0:
{
if (lean_obj_tag(v_x_120_) == 0)
{
lean_object* v_a_121_; lean_object* v_a_122_; uint8_t v___x_123_; 
v_a_121_ = lean_ctor_get(v_x_119_, 0);
v_a_122_ = lean_ctor_get(v_x_120_, 0);
v___x_123_ = lean_nat_dec_eq(v_a_121_, v_a_122_);
return v___x_123_;
}
else
{
uint8_t v___x_124_; 
v___x_124_ = 0;
return v___x_124_;
}
}
case 1:
{
if (lean_obj_tag(v_x_120_) == 1)
{
lean_object* v_a_125_; lean_object* v_a_126_; uint8_t v___x_127_; 
v_a_125_ = lean_ctor_get(v_x_119_, 0);
v_a_126_ = lean_ctor_get(v_x_120_, 0);
v___x_127_ = lean_nat_dec_eq(v_a_125_, v_a_126_);
return v___x_127_;
}
else
{
uint8_t v___x_128_; 
v___x_128_ = 0;
return v___x_128_;
}
}
case 2:
{
if (lean_obj_tag(v_x_120_) == 2)
{
lean_object* v_a_129_; lean_object* v_a_130_; lean_object* v_a_131_; lean_object* v_a_132_; uint8_t v_inst_133_; 
v_a_129_ = lean_ctor_get(v_x_119_, 0);
v_a_130_ = lean_ctor_get(v_x_119_, 1);
v_a_131_ = lean_ctor_get(v_x_120_, 0);
v_a_132_ = lean_ctor_get(v_x_120_, 1);
v_inst_133_ = lp_VergeCore_VergeCore_instDecidableEqEqTerm_decEq(v_a_129_, v_a_131_);
if (v_inst_133_ == 0)
{
return v_inst_133_;
}
else
{
v_x_119_ = v_a_130_;
v_x_120_ = v_a_132_;
goto _start;
}
}
else
{
uint8_t v___x_135_; 
v___x_135_ = 0;
return v___x_135_;
}
}
default: 
{
if (lean_obj_tag(v_x_120_) == 3)
{
lean_object* v_a_136_; lean_object* v_a_137_; lean_object* v_a_138_; lean_object* v_a_139_; uint8_t v_inst_140_; 
v_a_136_ = lean_ctor_get(v_x_119_, 0);
v_a_137_ = lean_ctor_get(v_x_119_, 1);
v_a_138_ = lean_ctor_get(v_x_120_, 0);
v_a_139_ = lean_ctor_get(v_x_120_, 1);
v_inst_140_ = lp_VergeCore_VergeCore_instDecidableEqEqTerm_decEq(v_a_136_, v_a_138_);
if (v_inst_140_ == 0)
{
return v_inst_140_;
}
else
{
v_x_119_ = v_a_137_;
v_x_120_ = v_a_139_;
goto _start;
}
}
else
{
uint8_t v___x_142_; 
v___x_142_ = 0;
return v___x_142_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instDecidableEqEqTerm_decEq___boxed(lean_object* v_x_143_, lean_object* v_x_144_){
_start:
{
uint8_t v_res_145_; lean_object* v_r_146_; 
v_res_145_ = lp_VergeCore_VergeCore_instDecidableEqEqTerm_decEq(v_x_143_, v_x_144_);
lean_dec_ref(v_x_144_);
lean_dec_ref(v_x_143_);
v_r_146_ = lean_box(v_res_145_);
return v_r_146_;
}
}
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_instDecidableEqEqTerm(lean_object* v_x_147_, lean_object* v_x_148_){
_start:
{
uint8_t v___x_149_; 
v___x_149_ = lp_VergeCore_VergeCore_instDecidableEqEqTerm_decEq(v_x_147_, v_x_148_);
return v___x_149_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instDecidableEqEqTerm___boxed(lean_object* v_x_150_, lean_object* v_x_151_){
_start:
{
uint8_t v_res_152_; lean_object* v_r_153_; 
v_res_152_ = lp_VergeCore_VergeCore_instDecidableEqEqTerm(v_x_150_, v_x_151_);
lean_dec_ref(v_x_151_);
lean_dec_ref(v_x_150_);
v_r_153_ = lean_box(v_res_152_);
return v_r_153_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__3(void){
_start:
{
lean_object* v___x_160_; lean_object* v___x_161_; 
v___x_160_ = lean_unsigned_to_nat(2u);
v___x_161_ = lean_nat_to_int(v___x_160_);
return v___x_161_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__4(void){
_start:
{
lean_object* v___x_162_; lean_object* v___x_163_; 
v___x_162_ = lean_unsigned_to_nat(1u);
v___x_163_ = lean_nat_to_int(v___x_162_);
return v___x_163_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr(lean_object* v_x_182_, lean_object* v_prec_183_){
_start:
{
switch(lean_obj_tag(v_x_182_))
{
case 0:
{
lean_object* v_a_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_204_; 
v_a_184_ = lean_ctor_get(v_x_182_, 0);
v_isSharedCheck_204_ = !lean_is_exclusive(v_x_182_);
if (v_isSharedCheck_204_ == 0)
{
v___x_186_ = v_x_182_;
v_isShared_187_ = v_isSharedCheck_204_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_a_184_);
lean_dec(v_x_182_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_204_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v___y_189_; lean_object* v___x_200_; uint8_t v___x_201_; 
v___x_200_ = lean_unsigned_to_nat(1024u);
v___x_201_ = lean_nat_dec_le(v___x_200_, v_prec_183_);
if (v___x_201_ == 0)
{
lean_object* v___x_202_; 
v___x_202_ = lean_obj_once(&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__3, &lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__3_once, _init_lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__3);
v___y_189_ = v___x_202_;
goto v___jp_188_;
}
else
{
lean_object* v___x_203_; 
v___x_203_ = lean_obj_once(&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__4, &lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__4_once, _init_lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__4);
v___y_189_ = v___x_203_;
goto v___jp_188_;
}
v___jp_188_:
{
lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_193_; 
v___x_190_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__2));
v___x_191_ = l_Nat_reprFast(v_a_184_);
if (v_isShared_187_ == 0)
{
lean_ctor_set_tag(v___x_186_, 3);
lean_ctor_set(v___x_186_, 0, v___x_191_);
v___x_193_ = v___x_186_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v___x_191_);
v___x_193_ = v_reuseFailAlloc_199_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
lean_object* v___x_194_; lean_object* v___x_195_; uint8_t v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; 
v___x_194_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_194_, 0, v___x_190_);
lean_ctor_set(v___x_194_, 1, v___x_193_);
lean_inc(v___y_189_);
v___x_195_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_195_, 0, v___y_189_);
lean_ctor_set(v___x_195_, 1, v___x_194_);
v___x_196_ = 0;
v___x_197_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_197_, 0, v___x_195_);
lean_ctor_set_uint8(v___x_197_, sizeof(void*)*1, v___x_196_);
v___x_198_ = l_Repr_addAppParen(v___x_197_, v_prec_183_);
return v___x_198_;
}
}
}
}
case 1:
{
lean_object* v_a_205_; lean_object* v___x_207_; uint8_t v_isShared_208_; uint8_t v_isSharedCheck_225_; 
v_a_205_ = lean_ctor_get(v_x_182_, 0);
v_isSharedCheck_225_ = !lean_is_exclusive(v_x_182_);
if (v_isSharedCheck_225_ == 0)
{
v___x_207_ = v_x_182_;
v_isShared_208_ = v_isSharedCheck_225_;
goto v_resetjp_206_;
}
else
{
lean_inc(v_a_205_);
lean_dec(v_x_182_);
v___x_207_ = lean_box(0);
v_isShared_208_ = v_isSharedCheck_225_;
goto v_resetjp_206_;
}
v_resetjp_206_:
{
lean_object* v___y_210_; lean_object* v___x_221_; uint8_t v___x_222_; 
v___x_221_ = lean_unsigned_to_nat(1024u);
v___x_222_ = lean_nat_dec_le(v___x_221_, v_prec_183_);
if (v___x_222_ == 0)
{
lean_object* v___x_223_; 
v___x_223_ = lean_obj_once(&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__3, &lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__3_once, _init_lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__3);
v___y_210_ = v___x_223_;
goto v___jp_209_;
}
else
{
lean_object* v___x_224_; 
v___x_224_ = lean_obj_once(&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__4, &lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__4_once, _init_lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__4);
v___y_210_ = v___x_224_;
goto v___jp_209_;
}
v___jp_209_:
{
lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_214_; 
v___x_211_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__7));
v___x_212_ = l_Nat_reprFast(v_a_205_);
if (v_isShared_208_ == 0)
{
lean_ctor_set_tag(v___x_207_, 3);
lean_ctor_set(v___x_207_, 0, v___x_212_);
v___x_214_ = v___x_207_;
goto v_reusejp_213_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v___x_212_);
v___x_214_ = v_reuseFailAlloc_220_;
goto v_reusejp_213_;
}
v_reusejp_213_:
{
lean_object* v___x_215_; lean_object* v___x_216_; uint8_t v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_215_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_215_, 0, v___x_211_);
lean_ctor_set(v___x_215_, 1, v___x_214_);
lean_inc(v___y_210_);
v___x_216_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_216_, 0, v___y_210_);
lean_ctor_set(v___x_216_, 1, v___x_215_);
v___x_217_ = 0;
v___x_218_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_218_, 0, v___x_216_);
lean_ctor_set_uint8(v___x_218_, sizeof(void*)*1, v___x_217_);
v___x_219_ = l_Repr_addAppParen(v___x_218_, v_prec_183_);
return v___x_219_;
}
}
}
}
case 2:
{
lean_object* v_a_226_; lean_object* v_a_227_; lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_250_; 
v_a_226_ = lean_ctor_get(v_x_182_, 0);
v_a_227_ = lean_ctor_get(v_x_182_, 1);
v_isSharedCheck_250_ = !lean_is_exclusive(v_x_182_);
if (v_isSharedCheck_250_ == 0)
{
v___x_229_ = v_x_182_;
v_isShared_230_ = v_isSharedCheck_250_;
goto v_resetjp_228_;
}
else
{
lean_inc(v_a_227_);
lean_inc(v_a_226_);
lean_dec(v_x_182_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_250_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v___x_231_; lean_object* v___y_233_; uint8_t v___x_247_; 
v___x_231_ = lean_unsigned_to_nat(1024u);
v___x_247_ = lean_nat_dec_le(v___x_231_, v_prec_183_);
if (v___x_247_ == 0)
{
lean_object* v___x_248_; 
v___x_248_ = lean_obj_once(&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__3, &lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__3_once, _init_lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__3);
v___y_233_ = v___x_248_;
goto v___jp_232_;
}
else
{
lean_object* v___x_249_; 
v___x_249_ = lean_obj_once(&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__4, &lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__4_once, _init_lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__4);
v___y_233_ = v___x_249_;
goto v___jp_232_;
}
v___jp_232_:
{
lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v___x_238_; 
v___x_234_ = lean_box(1);
v___x_235_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__10));
v___x_236_ = lp_VergeCore_VergeCore_instReprEqTerm_repr(v_a_226_, v___x_231_);
if (v_isShared_230_ == 0)
{
lean_ctor_set_tag(v___x_229_, 5);
lean_ctor_set(v___x_229_, 1, v___x_236_);
lean_ctor_set(v___x_229_, 0, v___x_235_);
v___x_238_ = v___x_229_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_246_; 
v_reuseFailAlloc_246_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_246_, 0, v___x_235_);
lean_ctor_set(v_reuseFailAlloc_246_, 1, v___x_236_);
v___x_238_ = v_reuseFailAlloc_246_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; uint8_t v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_239_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_239_, 0, v___x_238_);
lean_ctor_set(v___x_239_, 1, v___x_234_);
v___x_240_ = lp_VergeCore_VergeCore_instReprEqTerm_repr(v_a_227_, v___x_231_);
v___x_241_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_241_, 0, v___x_239_);
lean_ctor_set(v___x_241_, 1, v___x_240_);
lean_inc(v___y_233_);
v___x_242_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_242_, 0, v___y_233_);
lean_ctor_set(v___x_242_, 1, v___x_241_);
v___x_243_ = 0;
v___x_244_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_244_, 0, v___x_242_);
lean_ctor_set_uint8(v___x_244_, sizeof(void*)*1, v___x_243_);
v___x_245_ = l_Repr_addAppParen(v___x_244_, v_prec_183_);
return v___x_245_;
}
}
}
}
default: 
{
lean_object* v_a_251_; lean_object* v_a_252_; lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_275_; 
v_a_251_ = lean_ctor_get(v_x_182_, 0);
v_a_252_ = lean_ctor_get(v_x_182_, 1);
v_isSharedCheck_275_ = !lean_is_exclusive(v_x_182_);
if (v_isSharedCheck_275_ == 0)
{
v___x_254_ = v_x_182_;
v_isShared_255_ = v_isSharedCheck_275_;
goto v_resetjp_253_;
}
else
{
lean_inc(v_a_252_);
lean_inc(v_a_251_);
lean_dec(v_x_182_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_275_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
lean_object* v___x_256_; lean_object* v___y_258_; uint8_t v___x_272_; 
v___x_256_ = lean_unsigned_to_nat(1024u);
v___x_272_ = lean_nat_dec_le(v___x_256_, v_prec_183_);
if (v___x_272_ == 0)
{
lean_object* v___x_273_; 
v___x_273_ = lean_obj_once(&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__3, &lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__3_once, _init_lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__3);
v___y_258_ = v___x_273_;
goto v___jp_257_;
}
else
{
lean_object* v___x_274_; 
v___x_274_ = lean_obj_once(&lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__4, &lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__4_once, _init_lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__4);
v___y_258_ = v___x_274_;
goto v___jp_257_;
}
v___jp_257_:
{
lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_263_; 
v___x_259_ = lean_box(1);
v___x_260_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEqTerm_repr___closed__13));
v___x_261_ = lp_VergeCore_VergeCore_instReprEqTerm_repr(v_a_251_, v___x_256_);
if (v_isShared_255_ == 0)
{
lean_ctor_set_tag(v___x_254_, 5);
lean_ctor_set(v___x_254_, 1, v___x_261_);
lean_ctor_set(v___x_254_, 0, v___x_260_);
v___x_263_ = v___x_254_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v___x_260_);
lean_ctor_set(v_reuseFailAlloc_271_, 1, v___x_261_);
v___x_263_ = v_reuseFailAlloc_271_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; uint8_t v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; 
v___x_264_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_264_, 0, v___x_263_);
lean_ctor_set(v___x_264_, 1, v___x_259_);
v___x_265_ = lp_VergeCore_VergeCore_instReprEqTerm_repr(v_a_252_, v___x_256_);
v___x_266_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_266_, 0, v___x_264_);
lean_ctor_set(v___x_266_, 1, v___x_265_);
lean_inc(v___y_258_);
v___x_267_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_267_, 0, v___y_258_);
lean_ctor_set(v___x_267_, 1, v___x_266_);
v___x_268_ = 0;
v___x_269_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_269_, 0, v___x_267_);
lean_ctor_set_uint8(v___x_269_, sizeof(void*)*1, v___x_268_);
v___x_270_ = l_Repr_addAppParen(v___x_269_, v_prec_183_);
return v___x_270_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEqTerm_repr___boxed(lean_object* v_x_276_, lean_object* v_prec_277_){
_start:
{
lean_object* v_res_278_; 
v_res_278_ = lp_VergeCore_VergeCore_instReprEqTerm_repr(v_x_276_, v_prec_277_);
lean_dec(v_prec_277_);
return v_res_278_;
}
}
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_instDecidableEqEquation_decEq(lean_object* v_x_281_, lean_object* v_x_282_){
_start:
{
lean_object* v_lhs_283_; lean_object* v_rhs_284_; lean_object* v_lhs_285_; lean_object* v_rhs_286_; uint8_t v___x_287_; 
v_lhs_283_ = lean_ctor_get(v_x_281_, 0);
v_rhs_284_ = lean_ctor_get(v_x_281_, 1);
v_lhs_285_ = lean_ctor_get(v_x_282_, 0);
v_rhs_286_ = lean_ctor_get(v_x_282_, 1);
v___x_287_ = lp_VergeCore_VergeCore_instDecidableEqEqTerm_decEq(v_lhs_283_, v_lhs_285_);
if (v___x_287_ == 0)
{
return v___x_287_;
}
else
{
uint8_t v___x_288_; 
v___x_288_ = lp_VergeCore_VergeCore_instDecidableEqEqTerm_decEq(v_rhs_284_, v_rhs_286_);
return v___x_288_;
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instDecidableEqEquation_decEq___boxed(lean_object* v_x_289_, lean_object* v_x_290_){
_start:
{
uint8_t v_res_291_; lean_object* v_r_292_; 
v_res_291_ = lp_VergeCore_VergeCore_instDecidableEqEquation_decEq(v_x_289_, v_x_290_);
lean_dec_ref(v_x_290_);
lean_dec_ref(v_x_289_);
v_r_292_ = lean_box(v_res_291_);
return v_r_292_;
}
}
LEAN_EXPORT uint8_t lp_VergeCore_VergeCore_instDecidableEqEquation(lean_object* v_x_293_, lean_object* v_x_294_){
_start:
{
uint8_t v___x_295_; 
v___x_295_ = lp_VergeCore_VergeCore_instDecidableEqEquation_decEq(v_x_293_, v_x_294_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instDecidableEqEquation___boxed(lean_object* v_x_296_, lean_object* v_x_297_){
_start:
{
uint8_t v_res_298_; lean_object* v_r_299_; 
v_res_298_ = lp_VergeCore_VergeCore_instDecidableEqEquation(v_x_296_, v_x_297_);
lean_dec_ref(v_x_297_);
lean_dec_ref(v_x_296_);
v_r_299_ = lean_box(v_res_298_);
return v_r_299_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_313_; lean_object* v___x_314_; 
v___x_313_ = lean_unsigned_to_nat(7u);
v___x_314_ = lean_nat_to_int(v___x_313_);
return v___x_314_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__13(void){
_start:
{
lean_object* v___x_322_; lean_object* v___x_323_; 
v___x_322_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__0));
v___x_323_ = lean_string_length(v___x_322_);
return v___x_323_;
}
}
static lean_object* _init_lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__14(void){
_start:
{
lean_object* v___x_324_; lean_object* v___x_325_; 
v___x_324_ = lean_obj_once(&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__13, &lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__13_once, _init_lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__13);
v___x_325_ = lean_nat_to_int(v___x_324_);
return v___x_325_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___redArg(lean_object* v_x_330_){
_start:
{
lean_object* v_lhs_331_; lean_object* v_rhs_332_; lean_object* v___x_334_; uint8_t v_isShared_335_; uint8_t v_isSharedCheck_365_; 
v_lhs_331_ = lean_ctor_get(v_x_330_, 0);
v_rhs_332_ = lean_ctor_get(v_x_330_, 1);
v_isSharedCheck_365_ = !lean_is_exclusive(v_x_330_);
if (v_isSharedCheck_365_ == 0)
{
v___x_334_ = v_x_330_;
v_isShared_335_ = v_isSharedCheck_365_;
goto v_resetjp_333_;
}
else
{
lean_inc(v_rhs_332_);
lean_inc(v_lhs_331_);
lean_dec(v_x_330_);
v___x_334_ = lean_box(0);
v_isShared_335_ = v_isSharedCheck_365_;
goto v_resetjp_333_;
}
v_resetjp_333_:
{
lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_342_; 
v___x_336_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__5));
v___x_337_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__6));
v___x_338_ = lean_obj_once(&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__7, &lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__7_once, _init_lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__7);
v___x_339_ = lean_unsigned_to_nat(0u);
v___x_340_ = lp_VergeCore_VergeCore_instReprEqTerm_repr(v_lhs_331_, v___x_339_);
if (v_isShared_335_ == 0)
{
lean_ctor_set_tag(v___x_334_, 4);
lean_ctor_set(v___x_334_, 1, v___x_340_);
lean_ctor_set(v___x_334_, 0, v___x_338_);
v___x_342_ = v___x_334_;
goto v_reusejp_341_;
}
else
{
lean_object* v_reuseFailAlloc_364_; 
v_reuseFailAlloc_364_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_364_, 0, v___x_338_);
lean_ctor_set(v_reuseFailAlloc_364_, 1, v___x_340_);
v___x_342_ = v_reuseFailAlloc_364_;
goto v_reusejp_341_;
}
v_reusejp_341_:
{
uint8_t v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; 
v___x_343_ = 0;
v___x_344_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_344_, 0, v___x_342_);
lean_ctor_set_uint8(v___x_344_, sizeof(void*)*1, v___x_343_);
v___x_345_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_345_, 0, v___x_337_);
lean_ctor_set(v___x_345_, 1, v___x_344_);
v___x_346_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__9));
v___x_347_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_347_, 0, v___x_345_);
lean_ctor_set(v___x_347_, 1, v___x_346_);
v___x_348_ = lean_box(1);
v___x_349_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_349_, 0, v___x_347_);
lean_ctor_set(v___x_349_, 1, v___x_348_);
v___x_350_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__11));
v___x_351_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_351_, 0, v___x_349_);
lean_ctor_set(v___x_351_, 1, v___x_350_);
v___x_352_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_352_, 0, v___x_351_);
lean_ctor_set(v___x_352_, 1, v___x_336_);
v___x_353_ = lp_VergeCore_VergeCore_instReprEqTerm_repr(v_rhs_332_, v___x_339_);
v___x_354_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_354_, 0, v___x_338_);
lean_ctor_set(v___x_354_, 1, v___x_353_);
v___x_355_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_355_, 0, v___x_354_);
lean_ctor_set_uint8(v___x_355_, sizeof(void*)*1, v___x_343_);
v___x_356_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_356_, 0, v___x_352_);
lean_ctor_set(v___x_356_, 1, v___x_355_);
v___x_357_ = lean_obj_once(&lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__14, &lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__14_once, _init_lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__14);
v___x_358_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__15));
v___x_359_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_359_, 0, v___x_358_);
lean_ctor_set(v___x_359_, 1, v___x_356_);
v___x_360_ = ((lean_object*)(lp_VergeCore_VergeCore_instReprEquation_repr___redArg___closed__16));
v___x_361_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_361_, 0, v___x_359_);
lean_ctor_set(v___x_361_, 1, v___x_360_);
v___x_362_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_362_, 0, v___x_357_);
lean_ctor_set(v___x_362_, 1, v___x_361_);
v___x_363_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_363_, 0, v___x_362_);
lean_ctor_set_uint8(v___x_363_, sizeof(void*)*1, v___x_343_);
return v___x_363_;
}
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEquation_repr(lean_object* v_x_366_, lean_object* v_prec_367_){
_start:
{
lean_object* v___x_368_; 
v___x_368_ = lp_VergeCore_VergeCore_instReprEquation_repr___redArg(v_x_366_);
return v___x_368_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_instReprEquation_repr___boxed(lean_object* v_x_369_, lean_object* v_prec_370_){
_start:
{
lean_object* v_res_371_; 
v_res_371_ = lp_VergeCore_VergeCore_instReprEquation_repr(v_x_369_, v_prec_370_);
lean_dec(v_prec_370_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_substEqTerm(lean_object* v_00_u03c3_374_, lean_object* v_x_375_){
_start:
{
switch(lean_obj_tag(v_x_375_))
{
case 0:
{
lean_object* v_a_376_; lean_object* v___x_377_; 
v_a_376_ = lean_ctor_get(v_x_375_, 0);
lean_inc(v_a_376_);
lean_dec_ref_known(v_x_375_, 1);
v___x_377_ = lean_apply_1(v_00_u03c3_374_, v_a_376_);
return v___x_377_;
}
case 1:
{
lean_dec_ref(v_00_u03c3_374_);
return v_x_375_;
}
case 2:
{
lean_object* v_a_378_; lean_object* v_a_379_; lean_object* v___x_381_; uint8_t v_isShared_382_; uint8_t v_isSharedCheck_388_; 
v_a_378_ = lean_ctor_get(v_x_375_, 0);
v_a_379_ = lean_ctor_get(v_x_375_, 1);
v_isSharedCheck_388_ = !lean_is_exclusive(v_x_375_);
if (v_isSharedCheck_388_ == 0)
{
v___x_381_ = v_x_375_;
v_isShared_382_ = v_isSharedCheck_388_;
goto v_resetjp_380_;
}
else
{
lean_inc(v_a_379_);
lean_inc(v_a_378_);
lean_dec(v_x_375_);
v___x_381_ = lean_box(0);
v_isShared_382_ = v_isSharedCheck_388_;
goto v_resetjp_380_;
}
v_resetjp_380_:
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_386_; 
lean_inc_ref(v_00_u03c3_374_);
v___x_383_ = lp_VergeCore_VergeCore_substEqTerm(v_00_u03c3_374_, v_a_378_);
v___x_384_ = lp_VergeCore_VergeCore_substEqTerm(v_00_u03c3_374_, v_a_379_);
if (v_isShared_382_ == 0)
{
lean_ctor_set(v___x_381_, 1, v___x_384_);
lean_ctor_set(v___x_381_, 0, v___x_383_);
v___x_386_ = v___x_381_;
goto v_reusejp_385_;
}
else
{
lean_object* v_reuseFailAlloc_387_; 
v_reuseFailAlloc_387_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_387_, 0, v___x_383_);
lean_ctor_set(v_reuseFailAlloc_387_, 1, v___x_384_);
v___x_386_ = v_reuseFailAlloc_387_;
goto v_reusejp_385_;
}
v_reusejp_385_:
{
return v___x_386_;
}
}
}
default: 
{
lean_object* v_a_389_; lean_object* v_a_390_; lean_object* v___x_392_; uint8_t v_isShared_393_; uint8_t v_isSharedCheck_399_; 
v_a_389_ = lean_ctor_get(v_x_375_, 0);
v_a_390_ = lean_ctor_get(v_x_375_, 1);
v_isSharedCheck_399_ = !lean_is_exclusive(v_x_375_);
if (v_isSharedCheck_399_ == 0)
{
v___x_392_ = v_x_375_;
v_isShared_393_ = v_isSharedCheck_399_;
goto v_resetjp_391_;
}
else
{
lean_inc(v_a_390_);
lean_inc(v_a_389_);
lean_dec(v_x_375_);
v___x_392_ = lean_box(0);
v_isShared_393_ = v_isSharedCheck_399_;
goto v_resetjp_391_;
}
v_resetjp_391_:
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_397_; 
lean_inc_ref(v_00_u03c3_374_);
v___x_394_ = lp_VergeCore_VergeCore_substEqTerm(v_00_u03c3_374_, v_a_389_);
v___x_395_ = lp_VergeCore_VergeCore_substEqTerm(v_00_u03c3_374_, v_a_390_);
if (v_isShared_393_ == 0)
{
lean_ctor_set(v___x_392_, 1, v___x_395_);
lean_ctor_set(v___x_392_, 0, v___x_394_);
v___x_397_ = v___x_392_;
goto v_reusejp_396_;
}
else
{
lean_object* v_reuseFailAlloc_398_; 
v_reuseFailAlloc_398_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_398_, 0, v___x_394_);
lean_ctor_set(v_reuseFailAlloc_398_, 1, v___x_395_);
v___x_397_ = v_reuseFailAlloc_398_;
goto v_reusejp_396_;
}
v_reusejp_396_:
{
return v___x_397_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_evalEqTerm___redArg(lean_object* v_M_400_, lean_object* v_env_401_, lean_object* v_x_402_){
_start:
{
switch(lean_obj_tag(v_x_402_))
{
case 0:
{
lean_object* v_a_403_; lean_object* v___x_404_; 
lean_dec_ref(v_M_400_);
v_a_403_ = lean_ctor_get(v_x_402_, 0);
lean_inc(v_a_403_);
lean_dec_ref_known(v_x_402_, 1);
v___x_404_ = lean_apply_1(v_env_401_, v_a_403_);
return v___x_404_;
}
case 1:
{
lean_object* v_a_405_; lean_object* v_constVal_406_; lean_object* v___x_407_; 
lean_dec(v_env_401_);
v_a_405_ = lean_ctor_get(v_x_402_, 0);
lean_inc(v_a_405_);
lean_dec_ref_known(v_x_402_, 1);
v_constVal_406_ = lean_ctor_get(v_M_400_, 0);
lean_inc(v_constVal_406_);
lean_dec_ref(v_M_400_);
v___x_407_ = lean_apply_1(v_constVal_406_, v_a_405_);
return v___x_407_;
}
case 2:
{
lean_object* v_a_408_; lean_object* v_a_409_; lean_object* v_addOp_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; 
v_a_408_ = lean_ctor_get(v_x_402_, 0);
lean_inc_ref(v_a_408_);
v_a_409_ = lean_ctor_get(v_x_402_, 1);
lean_inc_ref(v_a_409_);
lean_dec_ref_known(v_x_402_, 2);
v_addOp_410_ = lean_ctor_get(v_M_400_, 1);
lean_inc(v_addOp_410_);
lean_inc(v_env_401_);
lean_inc_ref(v_M_400_);
v___x_411_ = lp_VergeCore_VergeCore_evalEqTerm___redArg(v_M_400_, v_env_401_, v_a_408_);
v___x_412_ = lp_VergeCore_VergeCore_evalEqTerm___redArg(v_M_400_, v_env_401_, v_a_409_);
v___x_413_ = lean_apply_2(v_addOp_410_, v___x_411_, v___x_412_);
return v___x_413_;
}
default: 
{
lean_object* v_a_414_; lean_object* v_a_415_; lean_object* v_mulOp_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
v_a_414_ = lean_ctor_get(v_x_402_, 0);
lean_inc_ref(v_a_414_);
v_a_415_ = lean_ctor_get(v_x_402_, 1);
lean_inc_ref(v_a_415_);
lean_dec_ref_known(v_x_402_, 2);
v_mulOp_416_ = lean_ctor_get(v_M_400_, 2);
lean_inc(v_mulOp_416_);
lean_inc(v_env_401_);
lean_inc_ref(v_M_400_);
v___x_417_ = lp_VergeCore_VergeCore_evalEqTerm___redArg(v_M_400_, v_env_401_, v_a_414_);
v___x_418_ = lp_VergeCore_VergeCore_evalEqTerm___redArg(v_M_400_, v_env_401_, v_a_415_);
v___x_419_ = lean_apply_2(v_mulOp_416_, v___x_417_, v___x_418_);
return v___x_419_;
}
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore_VergeCore_evalEqTerm(lean_object* v_00_u03b1_420_, lean_object* v_M_421_, lean_object* v_env_422_, lean_object* v_x_423_){
_start:
{
lean_object* v___x_424_; 
v___x_424_ = lp_VergeCore_VergeCore_evalEqTerm___redArg(v_M_421_, v_env_422_, v_x_423_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_instReprEqTerm_repr_match__1_splitter___redArg(lean_object* v_x_425_, lean_object* v_h__1_426_, lean_object* v_h__2_427_, lean_object* v_h__3_428_, lean_object* v_h__4_429_){
_start:
{
switch(lean_obj_tag(v_x_425_))
{
case 0:
{
lean_object* v_a_430_; lean_object* v___x_431_; 
lean_dec(v_h__4_429_);
lean_dec(v_h__3_428_);
lean_dec(v_h__2_427_);
v_a_430_ = lean_ctor_get(v_x_425_, 0);
lean_inc(v_a_430_);
lean_dec_ref_known(v_x_425_, 1);
v___x_431_ = lean_apply_1(v_h__1_426_, v_a_430_);
return v___x_431_;
}
case 1:
{
lean_object* v_a_432_; lean_object* v___x_433_; 
lean_dec(v_h__4_429_);
lean_dec(v_h__3_428_);
lean_dec(v_h__1_426_);
v_a_432_ = lean_ctor_get(v_x_425_, 0);
lean_inc(v_a_432_);
lean_dec_ref_known(v_x_425_, 1);
v___x_433_ = lean_apply_1(v_h__2_427_, v_a_432_);
return v___x_433_;
}
case 2:
{
lean_object* v_a_434_; lean_object* v_a_435_; lean_object* v___x_436_; 
lean_dec(v_h__4_429_);
lean_dec(v_h__2_427_);
lean_dec(v_h__1_426_);
v_a_434_ = lean_ctor_get(v_x_425_, 0);
lean_inc_ref(v_a_434_);
v_a_435_ = lean_ctor_get(v_x_425_, 1);
lean_inc_ref(v_a_435_);
lean_dec_ref_known(v_x_425_, 2);
v___x_436_ = lean_apply_2(v_h__3_428_, v_a_434_, v_a_435_);
return v___x_436_;
}
default: 
{
lean_object* v_a_437_; lean_object* v_a_438_; lean_object* v___x_439_; 
lean_dec(v_h__3_428_);
lean_dec(v_h__2_427_);
lean_dec(v_h__1_426_);
v_a_437_ = lean_ctor_get(v_x_425_, 0);
lean_inc_ref(v_a_437_);
v_a_438_ = lean_ctor_get(v_x_425_, 1);
lean_inc_ref(v_a_438_);
lean_dec_ref_known(v_x_425_, 2);
v___x_439_ = lean_apply_2(v_h__4_429_, v_a_437_, v_a_438_);
return v___x_439_;
}
}
}
}
LEAN_EXPORT lean_object* lp_VergeCore___private_VergeCore_ReverseMath_0__VergeCore_instReprEqTerm_repr_match__1_splitter(lean_object* v_motive_440_, lean_object* v_x_441_, lean_object* v_h__1_442_, lean_object* v_h__2_443_, lean_object* v_h__3_444_, lean_object* v_h__4_445_){
_start:
{
switch(lean_obj_tag(v_x_441_))
{
case 0:
{
lean_object* v_a_446_; lean_object* v___x_447_; 
lean_dec(v_h__4_445_);
lean_dec(v_h__3_444_);
lean_dec(v_h__2_443_);
v_a_446_ = lean_ctor_get(v_x_441_, 0);
lean_inc(v_a_446_);
lean_dec_ref_known(v_x_441_, 1);
v___x_447_ = lean_apply_1(v_h__1_442_, v_a_446_);
return v___x_447_;
}
case 1:
{
lean_object* v_a_448_; lean_object* v___x_449_; 
lean_dec(v_h__4_445_);
lean_dec(v_h__3_444_);
lean_dec(v_h__1_442_);
v_a_448_ = lean_ctor_get(v_x_441_, 0);
lean_inc(v_a_448_);
lean_dec_ref_known(v_x_441_, 1);
v___x_449_ = lean_apply_1(v_h__2_443_, v_a_448_);
return v___x_449_;
}
case 2:
{
lean_object* v_a_450_; lean_object* v_a_451_; lean_object* v___x_452_; 
lean_dec(v_h__4_445_);
lean_dec(v_h__2_443_);
lean_dec(v_h__1_442_);
v_a_450_ = lean_ctor_get(v_x_441_, 0);
lean_inc_ref(v_a_450_);
v_a_451_ = lean_ctor_get(v_x_441_, 1);
lean_inc_ref(v_a_451_);
lean_dec_ref_known(v_x_441_, 2);
v___x_452_ = lean_apply_2(v_h__3_444_, v_a_450_, v_a_451_);
return v___x_452_;
}
default: 
{
lean_object* v_a_453_; lean_object* v_a_454_; lean_object* v___x_455_; 
lean_dec(v_h__3_444_);
lean_dec(v_h__2_443_);
lean_dec(v_h__1_442_);
v_a_453_ = lean_ctor_get(v_x_441_, 0);
lean_inc_ref(v_a_453_);
v_a_454_ = lean_ctor_get(v_x_441_, 1);
lean_inc_ref(v_a_454_);
lean_dec_ref_known(v_x_441_, 2);
v___x_455_ = lean_apply_2(v_h__4_445_, v_a_453_, v_a_454_);
return v___x_455_;
}
}
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_VergeCore_VergeCore_ReverseMath(uint8_t builtin) {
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

// Lean compiler output
// Module: LaplacianPrecession.Precession
// Imports: public import Init public meta import Init public import Mathlib.LinearAlgebra.CrossProduct public import Mathlib.Analysis.Calculus.Deriv.Prod public import Mathlib.Analysis.Calculus.Deriv.Add public import Mathlib.Analysis.Calculus.Deriv.Mul public import Mathlib.Analysis.Calculus.Deriv.Pow public import Mathlib.Tactic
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
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0(lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_Fin_cases___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_mkArray0___redArg();
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1___redArg(lean_object*);
static const lean_closure_object lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___closed__0 = (const lean_object*)&lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___closed__0_value;
static const lean_closure_object lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__3___boxed, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___closed__0_value)} };
static const lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___closed__1 = (const lean_object*)&lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___closed__1_value;
static const lean_closure_object lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2___redArg___lam__0, .m_arity = 4, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___closed__1_value)} };
static const lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___closed__2 = (const lean_object*)&lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___closed__2_value;
LEAN_EXPORT const lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0 = (const lean_object*)&lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___closed__2_value;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_llg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_llg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "LaplacianPrecession"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__0 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__0_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "tacticCoords"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__1 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__1_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 15, 130, 143, 206, 130, 151, 161)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__2_value_aux_0),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__1_value),LEAN_SCALAR_PTR_LITERAL(221, 108, 155, 127, 56, 117, 151, 137)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__2 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__2_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "coords"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__3 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__3_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 6}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__3_value),LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__4 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__4_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 3}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__2_value),((lean_object*)(((size_t)(1024) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__4_value)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__5 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__5_value;
LEAN_EXPORT const lean_object* lp_LaplacianPrecession_LaplacianPrecession_tacticCoords = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__5_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__0 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__0_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__1 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__1_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__2 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__2_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "simp"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__3 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__3_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__4_value_aux_0),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__4_value_aux_1),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__4_value_aux_2),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__3_value),LEAN_SCALAR_PTR_LITERAL(50, 13, 241, 145, 67, 153, 105, 177)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__4 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__4_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "optConfig"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__5 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__5_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__6_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__6_value_aux_0),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__6_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__6_value_aux_1),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__6_value_aux_2),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__5_value),LEAN_SCALAR_PTR_LITERAL(137, 208, 10, 74, 108, 50, 106, 48)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__6 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__6_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__7 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__7_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__7_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__8 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__8_value;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__9;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "only"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__10 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__10_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__11 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__11_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "simpLemma"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__12 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__12_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__13_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__13_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__13_value_aux_0),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__13_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__13_value_aux_1),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__13_value_aux_2),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__12_value),LEAN_SCALAR_PTR_LITERAL(38, 215, 101, 250, 181, 108, 118, 102)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__13 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__13_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "llg"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__14 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__14_value;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__15;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(15, 113, 117, 90, 26, 217, 235, 235)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__16 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__16_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 15, 130, 143, 206, 130, 151, 161)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__17_value_aux_0),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__14_value),LEAN_SCALAR_PTR_LITERAL(54, 109, 9, 240, 161, 105, 25, 91)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__17 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__17_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__17_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__18 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__18_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__18_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__19 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__19_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__20 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__20_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "dot3"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__21 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__21_value;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__22;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__21_value),LEAN_SCALAR_PTR_LITERAL(164, 161, 199, 138, 51, 82, 22, 152)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__23 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__23_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__24_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 15, 130, 143, 206, 130, 151, 161)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__24_value_aux_0),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__21_value),LEAN_SCALAR_PTR_LITERAL(77, 78, 67, 172, 71, 171, 199, 45)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__24 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__24_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__25_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__24_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__25 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__25_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__25_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__26 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__26_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__27_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "cross0"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__27 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__27_value;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__28;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__27_value),LEAN_SCALAR_PTR_LITERAL(95, 151, 183, 4, 52, 50, 203, 199)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__29 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__29_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__30_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 15, 130, 143, 206, 130, 151, 161)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__30_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__30_value_aux_0),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__27_value),LEAN_SCALAR_PTR_LITERAL(134, 189, 114, 182, 222, 68, 56, 86)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__30 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__30_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__31_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__30_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__31 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__31_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__32_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__31_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__32 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__32_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__33_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "cross1"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__33 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__33_value;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__34_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__34;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__35_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__33_value),LEAN_SCALAR_PTR_LITERAL(158, 26, 21, 179, 155, 26, 200, 166)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__35 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__35_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__36_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 15, 130, 143, 206, 130, 151, 161)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__36_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__36_value_aux_0),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__33_value),LEAN_SCALAR_PTR_LITERAL(71, 130, 148, 180, 157, 20, 184, 208)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__36 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__36_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__37_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__36_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__37 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__37_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__38_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__37_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__38 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__38_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__39_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "cross2"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__39 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__39_value;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__40_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__40;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__41_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__39_value),LEAN_SCALAR_PTR_LITERAL(128, 168, 35, 34, 131, 138, 218, 87)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__41 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__41_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__42_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__0_value),LEAN_SCALAR_PTR_LITERAL(118, 15, 130, 143, 206, 130, 151, 161)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__42_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__42_value_aux_0),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__39_value),LEAN_SCALAR_PTR_LITERAL(209, 92, 222, 152, 119, 227, 76, 93)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__42 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__42_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__43_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__42_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__43 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__43_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__44_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__43_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__44 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__44_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__45_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Pi.add_apply"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__45 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__45_value;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__46_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__46;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__47_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Pi"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__47 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__47_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__48_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "add_apply"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__48 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__48_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__49_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__47_value),LEAN_SCALAR_PTR_LITERAL(236, 177, 129, 149, 110, 155, 170, 220)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__49_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__49_value_aux_0),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__48_value),LEAN_SCALAR_PTR_LITERAL(164, 125, 200, 45, 148, 25, 142, 120)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__49 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__49_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__50_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__49_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__50 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__50_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__51_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__50_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__51 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__51_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__52_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Pi.sub_apply"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__52 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__52_value;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__53_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__53;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__54_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "sub_apply"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__54 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__54_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__55_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__47_value),LEAN_SCALAR_PTR_LITERAL(236, 177, 129, 149, 110, 155, 170, 220)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__55_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__55_value_aux_0),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__54_value),LEAN_SCALAR_PTR_LITERAL(249, 67, 187, 251, 113, 187, 199, 249)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__55 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__55_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__56_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__55_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__56 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__56_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__57_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__56_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__57 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__57_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__58_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Pi.neg_apply"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__58 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__58_value;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__59_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__59;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__60_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "neg_apply"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__60 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__60_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__61_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__47_value),LEAN_SCALAR_PTR_LITERAL(236, 177, 129, 149, 110, 155, 170, 220)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__61_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__61_value_aux_0),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__60_value),LEAN_SCALAR_PTR_LITERAL(240, 54, 10, 82, 118, 238, 229, 223)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__61 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__61_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__62_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__61_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__62 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__62_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__63_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__62_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__63 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__63_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__64_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Pi.smul_apply"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__64 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__64_value;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__65_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__65;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__66_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "smul_apply"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__66 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__66_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__67_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__47_value),LEAN_SCALAR_PTR_LITERAL(236, 177, 129, 149, 110, 155, 170, 220)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__67_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__67_value_aux_0),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__66_value),LEAN_SCALAR_PTR_LITERAL(93, 30, 117, 123, 106, 195, 224, 254)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__67 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__67_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__68_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__67_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__68 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__68_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__69_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__68_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__69 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__69_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__70_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Pi.zero_apply"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__70 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__70_value;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__71_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__71;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__72_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "zero_apply"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__72 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__72_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__73_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__47_value),LEAN_SCALAR_PTR_LITERAL(236, 177, 129, 149, 110, 155, 170, 220)}};
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__73_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__73_value_aux_0),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__72_value),LEAN_SCALAR_PTR_LITERAL(181, 148, 27, 58, 133, 73, 53, 76)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__73 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__73_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__74_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__73_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__74 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__74_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__75_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__74_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__75 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__75_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__76_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "smul_eq_mul"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__76 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__76_value;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__77_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__77;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__78_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__76_value),LEAN_SCALAR_PTR_LITERAL(217, 0, 11, 60, 61, 161, 141, 203)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__78 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__78_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__79_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__78_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__79 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__79_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__80_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__79_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__80 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__80_value;
static const lean_string_object lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__81_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__81 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__81_value;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_llgLin___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_llgLin(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__1(lean_object* v___f_1_, lean_object* v___f_2_, lean_object* v___y_3_){
_start:
{
lean_object* v___x_4_; 
v___x_4_ = l_Fin_cases___redArg(v___f_1_, v___f_2_, v___y_3_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__1___boxed(lean_object* v___f_5_, lean_object* v___f_6_, lean_object* v___y_7_){
_start:
{
lean_object* v_res_8_; 
v_res_8_ = lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__1(v___f_5_, v___f_6_, v___y_7_);
lean_dec(v___y_7_);
lean_dec_ref(v___f_5_);
return v_res_8_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__3(lean_object* v___f_9_, lean_object* v_a_10_, lean_object* v_b_11_, lean_object* v___y_12_){
_start:
{
lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___f_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___f_20_; lean_object* v___f_21_; lean_object* v___f_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___f_25_; lean_object* v___x_26_; lean_object* v___f_27_; lean_object* v___f_28_; lean_object* v___f_29_; lean_object* v___f_30_; lean_object* v___f_31_; lean_object* v___f_32_; lean_object* v___f_33_; lean_object* v___f_34_; lean_object* v___f_35_; lean_object* v___x_36_; 
v___x_13_ = lean_unsigned_to_nat(1u);
lean_inc_n(v_a_10_, 2);
v___x_14_ = lean_apply_1(v_a_10_, v___x_13_);
v___x_15_ = lean_unsigned_to_nat(2u);
lean_inc_n(v_b_11_, 2);
v___x_16_ = lean_apply_1(v_b_11_, v___x_15_);
lean_inc(v___x_16_);
lean_inc(v___x_14_);
v___f_17_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_17_, 0, v___x_14_);
lean_closure_set(v___f_17_, 1, v___x_16_);
v___x_18_ = lean_apply_1(v_a_10_, v___x_15_);
v___x_19_ = lean_apply_1(v_b_11_, v___x_13_);
lean_inc(v___x_19_);
lean_inc(v___x_18_);
v___f_20_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_20_, 0, v___x_18_);
lean_closure_set(v___f_20_, 1, v___x_19_);
v___f_21_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_21_, 0, v___f_20_);
v___f_22_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_22_, 0, v___f_17_);
lean_closure_set(v___f_22_, 1, v___f_21_);
v___x_23_ = lean_unsigned_to_nat(0u);
v___x_24_ = lean_apply_1(v_b_11_, v___x_23_);
lean_inc(v___x_24_);
v___f_25_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_25_, 0, v___x_18_);
lean_closure_set(v___f_25_, 1, v___x_24_);
v___x_26_ = lean_apply_1(v_a_10_, v___x_23_);
lean_inc(v___x_26_);
v___f_27_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_27_, 0, v___x_26_);
lean_closure_set(v___f_27_, 1, v___x_16_);
v___f_28_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_28_, 0, v___f_27_);
v___f_29_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_29_, 0, v___f_25_);
lean_closure_set(v___f_29_, 1, v___f_28_);
v___f_30_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_30_, 0, v___x_26_);
lean_closure_set(v___f_30_, 1, v___x_19_);
v___f_31_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_31_, 0, v___x_14_);
lean_closure_set(v___f_31_, 1, v___x_24_);
v___f_32_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_32_, 0, v___f_31_);
v___f_33_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_33_, 0, v___f_30_);
lean_closure_set(v___f_33_, 1, v___f_32_);
v___f_34_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__1___boxed), 3, 2);
lean_closure_set(v___f_34_, 0, v___f_33_);
lean_closure_set(v___f_34_, 1, v___f_9_);
v___f_35_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__1___boxed), 3, 2);
lean_closure_set(v___f_35_, 0, v___f_29_);
lean_closure_set(v___f_35_, 1, v___f_34_);
v___x_36_ = l_Fin_cases___redArg(v___f_22_, v___f_35_, v___y_12_);
lean_dec_ref(v___f_22_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__3___boxed(lean_object* v___f_37_, lean_object* v_a_38_, lean_object* v_b_39_, lean_object* v___y_40_){
_start:
{
lean_object* v_res_41_; 
v_res_41_ = lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__3(v___f_37_, v_a_38_, v_b_39_, v___y_40_);
lean_dec(v___y_40_);
return v_res_41_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__0(lean_object* v___y_42_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__0___boxed(lean_object* v___y_43_){
_start:
{
lean_object* v_res_44_; 
v_res_44_ = lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0___lam__0(v___y_43_);
lean_dec(v___y_43_);
return v_res_44_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2___redArg___lam__0(lean_object* v_f_45_, lean_object* v_m_46_, lean_object* v___y_47_, lean_object* v___y_48_){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = lean_apply_3(v_f_45_, v_m_46_, v___y_47_, v___y_48_);
return v___x_49_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_f_50_){
_start:
{
lean_object* v___f_51_; 
v___f_51_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2___redArg___lam__0), 4, 1);
lean_closure_set(v___f_51_, 0, v_f_50_);
return v___f_51_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1___redArg(lean_object* v_f_52_){
_start:
{
lean_object* v___f_53_; 
v___f_53_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2___redArg___lam__0), 4, 1);
lean_closure_set(v___f_53_, 0, v_f_52_);
return v___f_53_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_llg___lam__0(lean_object* v_s_60_, lean_object* v_H_61_, lean_object* v___y_62_){
_start:
{
lean_object* v___x_547__overap_63_; lean_object* v___x_64_; 
v___x_547__overap_63_ = ((lean_object*)(lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0));
v___x_64_ = lean_apply_3(v___x_547__overap_63_, v_s_60_, v_H_61_, v___y_62_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_llg(lean_object* v_00_u03b3_65_, lean_object* v_00_u03b1_66_, lean_object* v_s_67_, lean_object* v_H_68_, lean_object* v_a_69_){
_start:
{
lean_object* v___f_70_; lean_object* v___x_499__overap_71_; lean_object* v___x_72_; lean_object* v___f_73_; lean_object* v___f_74_; lean_object* v___x_502__overap_75_; lean_object* v___x_76_; lean_object* v___f_77_; lean_object* v___f_78_; lean_object* v___f_79_; 
lean_inc(v_H_68_);
lean_inc_n(v_s_67_, 2);
v___f_70_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LaplacianPrecession_llg___lam__0), 3, 2);
lean_closure_set(v___f_70_, 0, v_s_67_);
lean_closure_set(v___f_70_, 1, v_H_68_);
v___x_499__overap_71_ = ((lean_object*)(lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0));
lean_inc(v_a_69_);
v___x_72_ = lean_apply_3(v___x_499__overap_71_, v_s_67_, v_H_68_, v_a_69_);
v___f_73_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_73_, 0, v_00_u03b3_65_);
lean_closure_set(v___f_73_, 1, v___x_72_);
v___f_74_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_74_, 0, v___f_73_);
v___x_502__overap_75_ = ((lean_object*)(lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0));
v___x_76_ = lean_apply_3(v___x_502__overap_75_, v_s_67_, v___f_70_, v_a_69_);
v___f_77_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_77_, 0, v_00_u03b1_66_);
lean_closure_set(v___f_77_, 1, v___x_76_);
v___f_78_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_78_, 0, v___f_77_);
v___f_79_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_79_, 0, v___f_74_);
lean_closure_set(v___f_79_, 1, v___f_78_);
return v___f_79_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0___redArg(lean_object* v_f_80_){
_start:
{
lean_object* v___f_81_; 
v___f_81_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2___redArg___lam__0), 4, 1);
lean_closure_set(v___f_81_, 0, v_f_80_);
return v___f_81_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0(lean_object* v_f_82_, lean_object* v_H1_83_, lean_object* v_H2_84_, lean_object* v_H3_85_, lean_object* v_H4_86_){
_start:
{
lean_object* v___f_87_; 
v___f_87_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2___redArg___lam__0), 4, 1);
lean_closure_set(v___f_87_, 0, v_f_82_);
return v___f_87_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2(lean_object* v_inst_88_, lean_object* v_00_u03c1_u2081_u2082_89_, lean_object* v_00_u03c3_u2081_u2082_90_, lean_object* v_f_91_, lean_object* v_H1_92_, lean_object* v_H2_93_, lean_object* v_H3_94_, lean_object* v_H4_95_){
_start:
{
lean_object* v___f_96_; 
v___f_96_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2___redArg___lam__0), 4, 1);
lean_closure_set(v___f_96_, 0, v_f_91_);
return v___f_96_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_inst_97_, lean_object* v_00_u03c1_u2081_u2082_98_, lean_object* v_00_u03c3_u2081_u2082_99_, lean_object* v_f_100_, lean_object* v_H1_101_, lean_object* v_H2_102_, lean_object* v_H3_103_, lean_object* v_H4_104_){
_start:
{
lean_object* v_res_105_; 
v_res_105_ = lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2(v_inst_97_, v_00_u03c1_u2081_u2082_98_, v_00_u03c3_u2081_u2082_99_, v_f_100_, v_H1_101_, v_H2_102_, v_H3_103_, v_H4_104_);
lean_dec(v_00_u03c3_u2081_u2082_99_);
lean_dec(v_00_u03c1_u2081_u2082_98_);
return v_res_105_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1(lean_object* v_inst_106_, lean_object* v_f_107_, lean_object* v_H1_108_, lean_object* v_H2_109_, lean_object* v_H3_110_, lean_object* v_H4_111_){
_start:
{
lean_object* v___f_112_; 
v___f_112_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LinearMap_mk_u2082_x27_u209b_u2097___at___00LinearMap_mk_u2082_x27___at___00LinearMap_mk_u2082___at___00crossProduct___at___00LaplacianPrecession_llg_spec__0_spec__0_spec__1_spec__2___redArg___lam__0), 4, 1);
lean_closure_set(v___f_112_, 0, v_f_107_);
return v___f_112_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__9(void){
_start:
{
lean_object* v___x_145_; 
v___x_145_ = l_Array_mkArray0___redArg();
return v___x_145_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__15(void){
_start:
{
lean_object* v___x_155_; lean_object* v___x_156_; 
v___x_155_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__14));
v___x_156_ = l_String_toRawSubstring_x27(v___x_155_);
return v___x_156_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__22(void){
_start:
{
lean_object* v___x_170_; lean_object* v___x_171_; 
v___x_170_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__21));
v___x_171_ = l_String_toRawSubstring_x27(v___x_170_);
return v___x_171_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__28(void){
_start:
{
lean_object* v___x_184_; lean_object* v___x_185_; 
v___x_184_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__27));
v___x_185_ = l_String_toRawSubstring_x27(v___x_184_);
return v___x_185_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__34(void){
_start:
{
lean_object* v___x_198_; lean_object* v___x_199_; 
v___x_198_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__33));
v___x_199_ = l_String_toRawSubstring_x27(v___x_198_);
return v___x_199_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__40(void){
_start:
{
lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_212_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__39));
v___x_213_ = l_String_toRawSubstring_x27(v___x_212_);
return v___x_213_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__46(void){
_start:
{
lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_226_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__45));
v___x_227_ = l_String_toRawSubstring_x27(v___x_226_);
return v___x_227_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__53(void){
_start:
{
lean_object* v___x_240_; lean_object* v___x_241_; 
v___x_240_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__52));
v___x_241_ = l_String_toRawSubstring_x27(v___x_240_);
return v___x_241_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__59(void){
_start:
{
lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_253_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__58));
v___x_254_ = l_String_toRawSubstring_x27(v___x_253_);
return v___x_254_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__65(void){
_start:
{
lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_266_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__64));
v___x_267_ = l_String_toRawSubstring_x27(v___x_266_);
return v___x_267_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__71(void){
_start:
{
lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_279_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__70));
v___x_280_ = l_String_toRawSubstring_x27(v___x_279_);
return v___x_280_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__77(void){
_start:
{
lean_object* v___x_292_; lean_object* v___x_293_; 
v___x_292_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__76));
v___x_293_ = l_String_toRawSubstring_x27(v___x_292_);
return v___x_293_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1(lean_object* v_x_303_, lean_object* v_a_304_, lean_object* v_a_305_){
_start:
{
lean_object* v___x_306_; uint8_t v___x_307_; 
v___x_306_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession_tacticCoords___closed__2));
v___x_307_ = l_Lean_Syntax_isOfKind(v_x_303_, v___x_306_);
if (v___x_307_ == 0)
{
lean_object* v___x_308_; lean_object* v___x_309_; 
v___x_308_ = lean_box(1);
v___x_309_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_309_, 0, v___x_308_);
lean_ctor_set(v___x_309_, 1, v_a_305_);
return v___x_309_;
}
else
{
lean_object* v_quotContext_310_; lean_object* v_currMacroScope_311_; lean_object* v_ref_312_; uint8_t v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
v_quotContext_310_ = lean_ctor_get(v_a_304_, 1);
v_currMacroScope_311_ = lean_ctor_get(v_a_304_, 2);
v_ref_312_ = lean_ctor_get(v_a_304_, 5);
v___x_313_ = 0;
v___x_314_ = l_Lean_SourceInfo_fromRef(v_ref_312_, v___x_313_);
v___x_315_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__3));
v___x_316_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__4));
lean_inc_n(v___x_314_, 32);
v___x_317_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_317_, 0, v___x_314_);
lean_ctor_set(v___x_317_, 1, v___x_315_);
v___x_318_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__6));
v___x_319_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__8));
v___x_320_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__9, &lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__9_once, _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__9);
v___x_321_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_321_, 0, v___x_314_);
lean_ctor_set(v___x_321_, 1, v___x_319_);
lean_ctor_set(v___x_321_, 2, v___x_320_);
lean_inc_ref_n(v___x_321_, 24);
v___x_322_ = l_Lean_Syntax_node1(v___x_314_, v___x_318_, v___x_321_);
v___x_323_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__10));
v___x_324_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_324_, 0, v___x_314_);
lean_ctor_set(v___x_324_, 1, v___x_323_);
v___x_325_ = l_Lean_Syntax_node1(v___x_314_, v___x_319_, v___x_324_);
v___x_326_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__11));
v___x_327_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_327_, 0, v___x_314_);
lean_ctor_set(v___x_327_, 1, v___x_326_);
v___x_328_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__13));
v___x_329_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__15, &lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__15_once, _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__15);
v___x_330_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__16));
lean_inc_n(v_currMacroScope_311_, 11);
lean_inc_n(v_quotContext_310_, 11);
v___x_331_ = l_Lean_addMacroScope(v_quotContext_310_, v___x_330_, v_currMacroScope_311_);
v___x_332_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__19));
v___x_333_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_333_, 0, v___x_314_);
lean_ctor_set(v___x_333_, 1, v___x_329_);
lean_ctor_set(v___x_333_, 2, v___x_331_);
lean_ctor_set(v___x_333_, 3, v___x_332_);
v___x_334_ = l_Lean_Syntax_node3(v___x_314_, v___x_328_, v___x_321_, v___x_321_, v___x_333_);
v___x_335_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__20));
v___x_336_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_336_, 0, v___x_314_);
lean_ctor_set(v___x_336_, 1, v___x_335_);
v___x_337_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__22, &lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__22_once, _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__22);
v___x_338_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__23));
v___x_339_ = l_Lean_addMacroScope(v_quotContext_310_, v___x_338_, v_currMacroScope_311_);
v___x_340_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__26));
v___x_341_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_341_, 0, v___x_314_);
lean_ctor_set(v___x_341_, 1, v___x_337_);
lean_ctor_set(v___x_341_, 2, v___x_339_);
lean_ctor_set(v___x_341_, 3, v___x_340_);
v___x_342_ = l_Lean_Syntax_node3(v___x_314_, v___x_328_, v___x_321_, v___x_321_, v___x_341_);
v___x_343_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__28, &lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__28_once, _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__28);
v___x_344_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__29));
v___x_345_ = l_Lean_addMacroScope(v_quotContext_310_, v___x_344_, v_currMacroScope_311_);
v___x_346_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__32));
v___x_347_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_347_, 0, v___x_314_);
lean_ctor_set(v___x_347_, 1, v___x_343_);
lean_ctor_set(v___x_347_, 2, v___x_345_);
lean_ctor_set(v___x_347_, 3, v___x_346_);
v___x_348_ = l_Lean_Syntax_node3(v___x_314_, v___x_328_, v___x_321_, v___x_321_, v___x_347_);
v___x_349_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__34, &lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__34_once, _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__34);
v___x_350_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__35));
v___x_351_ = l_Lean_addMacroScope(v_quotContext_310_, v___x_350_, v_currMacroScope_311_);
v___x_352_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__38));
v___x_353_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_353_, 0, v___x_314_);
lean_ctor_set(v___x_353_, 1, v___x_349_);
lean_ctor_set(v___x_353_, 2, v___x_351_);
lean_ctor_set(v___x_353_, 3, v___x_352_);
v___x_354_ = l_Lean_Syntax_node3(v___x_314_, v___x_328_, v___x_321_, v___x_321_, v___x_353_);
v___x_355_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__40, &lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__40_once, _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__40);
v___x_356_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__41));
v___x_357_ = l_Lean_addMacroScope(v_quotContext_310_, v___x_356_, v_currMacroScope_311_);
v___x_358_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__44));
v___x_359_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_359_, 0, v___x_314_);
lean_ctor_set(v___x_359_, 1, v___x_355_);
lean_ctor_set(v___x_359_, 2, v___x_357_);
lean_ctor_set(v___x_359_, 3, v___x_358_);
v___x_360_ = l_Lean_Syntax_node3(v___x_314_, v___x_328_, v___x_321_, v___x_321_, v___x_359_);
v___x_361_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__46, &lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__46_once, _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__46);
v___x_362_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__49));
v___x_363_ = l_Lean_addMacroScope(v_quotContext_310_, v___x_362_, v_currMacroScope_311_);
v___x_364_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__51));
v___x_365_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_365_, 0, v___x_314_);
lean_ctor_set(v___x_365_, 1, v___x_361_);
lean_ctor_set(v___x_365_, 2, v___x_363_);
lean_ctor_set(v___x_365_, 3, v___x_364_);
v___x_366_ = l_Lean_Syntax_node3(v___x_314_, v___x_328_, v___x_321_, v___x_321_, v___x_365_);
v___x_367_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__53, &lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__53_once, _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__53);
v___x_368_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__55));
v___x_369_ = l_Lean_addMacroScope(v_quotContext_310_, v___x_368_, v_currMacroScope_311_);
v___x_370_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__57));
v___x_371_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_371_, 0, v___x_314_);
lean_ctor_set(v___x_371_, 1, v___x_367_);
lean_ctor_set(v___x_371_, 2, v___x_369_);
lean_ctor_set(v___x_371_, 3, v___x_370_);
v___x_372_ = l_Lean_Syntax_node3(v___x_314_, v___x_328_, v___x_321_, v___x_321_, v___x_371_);
v___x_373_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__59, &lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__59_once, _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__59);
v___x_374_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__61));
v___x_375_ = l_Lean_addMacroScope(v_quotContext_310_, v___x_374_, v_currMacroScope_311_);
v___x_376_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__63));
v___x_377_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_377_, 0, v___x_314_);
lean_ctor_set(v___x_377_, 1, v___x_373_);
lean_ctor_set(v___x_377_, 2, v___x_375_);
lean_ctor_set(v___x_377_, 3, v___x_376_);
v___x_378_ = l_Lean_Syntax_node3(v___x_314_, v___x_328_, v___x_321_, v___x_321_, v___x_377_);
v___x_379_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__65, &lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__65_once, _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__65);
v___x_380_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__67));
v___x_381_ = l_Lean_addMacroScope(v_quotContext_310_, v___x_380_, v_currMacroScope_311_);
v___x_382_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__69));
v___x_383_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_383_, 0, v___x_314_);
lean_ctor_set(v___x_383_, 1, v___x_379_);
lean_ctor_set(v___x_383_, 2, v___x_381_);
lean_ctor_set(v___x_383_, 3, v___x_382_);
v___x_384_ = l_Lean_Syntax_node3(v___x_314_, v___x_328_, v___x_321_, v___x_321_, v___x_383_);
v___x_385_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__71, &lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__71_once, _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__71);
v___x_386_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__73));
v___x_387_ = l_Lean_addMacroScope(v_quotContext_310_, v___x_386_, v_currMacroScope_311_);
v___x_388_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__75));
v___x_389_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_389_, 0, v___x_314_);
lean_ctor_set(v___x_389_, 1, v___x_385_);
lean_ctor_set(v___x_389_, 2, v___x_387_);
lean_ctor_set(v___x_389_, 3, v___x_388_);
v___x_390_ = l_Lean_Syntax_node3(v___x_314_, v___x_328_, v___x_321_, v___x_321_, v___x_389_);
v___x_391_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__77, &lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__77_once, _init_lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__77);
v___x_392_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__78));
v___x_393_ = l_Lean_addMacroScope(v_quotContext_310_, v___x_392_, v_currMacroScope_311_);
v___x_394_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__80));
v___x_395_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_395_, 0, v___x_314_);
lean_ctor_set(v___x_395_, 1, v___x_391_);
lean_ctor_set(v___x_395_, 2, v___x_393_);
lean_ctor_set(v___x_395_, 3, v___x_394_);
v___x_396_ = l_Lean_Syntax_node3(v___x_314_, v___x_328_, v___x_321_, v___x_321_, v___x_395_);
v___x_397_ = lean_unsigned_to_nat(21u);
v___x_398_ = lean_mk_empty_array_with_capacity(v___x_397_);
v___x_399_ = lean_array_push(v___x_398_, v___x_334_);
lean_inc_ref_n(v___x_336_, 9);
v___x_400_ = lean_array_push(v___x_399_, v___x_336_);
v___x_401_ = lean_array_push(v___x_400_, v___x_342_);
v___x_402_ = lean_array_push(v___x_401_, v___x_336_);
v___x_403_ = lean_array_push(v___x_402_, v___x_348_);
v___x_404_ = lean_array_push(v___x_403_, v___x_336_);
v___x_405_ = lean_array_push(v___x_404_, v___x_354_);
v___x_406_ = lean_array_push(v___x_405_, v___x_336_);
v___x_407_ = lean_array_push(v___x_406_, v___x_360_);
v___x_408_ = lean_array_push(v___x_407_, v___x_336_);
v___x_409_ = lean_array_push(v___x_408_, v___x_366_);
v___x_410_ = lean_array_push(v___x_409_, v___x_336_);
v___x_411_ = lean_array_push(v___x_410_, v___x_372_);
v___x_412_ = lean_array_push(v___x_411_, v___x_336_);
v___x_413_ = lean_array_push(v___x_412_, v___x_378_);
v___x_414_ = lean_array_push(v___x_413_, v___x_336_);
v___x_415_ = lean_array_push(v___x_414_, v___x_384_);
v___x_416_ = lean_array_push(v___x_415_, v___x_336_);
v___x_417_ = lean_array_push(v___x_416_, v___x_390_);
v___x_418_ = lean_array_push(v___x_417_, v___x_336_);
v___x_419_ = lean_array_push(v___x_418_, v___x_396_);
v___x_420_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_420_, 0, v___x_314_);
lean_ctor_set(v___x_420_, 1, v___x_319_);
lean_ctor_set(v___x_420_, 2, v___x_419_);
v___x_421_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___closed__81));
v___x_422_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_422_, 0, v___x_314_);
lean_ctor_set(v___x_422_, 1, v___x_421_);
v___x_423_ = l_Lean_Syntax_node3(v___x_314_, v___x_319_, v___x_327_, v___x_420_, v___x_422_);
v___x_424_ = l_Lean_Syntax_node6(v___x_314_, v___x_316_, v___x_317_, v___x_322_, v___x_321_, v___x_325_, v___x_423_, v___x_321_);
v___x_425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_425_, 0, v___x_424_);
lean_ctor_set(v___x_425_, 1, v_a_305_);
return v___x_425_;
}
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1___boxed(lean_object* v_x_426_, lean_object* v_a_427_, lean_object* v_a_428_){
_start:
{
lean_object* v_res_429_; 
v_res_429_ = lp_LaplacianPrecession_LaplacianPrecession___aux__LaplacianPrecession__Precession______macroRules__LaplacianPrecession__tacticCoords__1(v_x_426_, v_a_427_, v_a_428_);
lean_dec_ref(v_a_427_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_llgLin___lam__0(lean_object* v_w_430_, lean_object* v_H_431_, lean_object* v___y_432_){
_start:
{
lean_object* v___x_189__overap_433_; lean_object* v___x_434_; 
v___x_189__overap_433_ = ((lean_object*)(lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0));
v___x_434_ = lean_apply_3(v___x_189__overap_433_, v_w_430_, v_H_431_, v___y_432_);
return v___x_434_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_llgLin(lean_object* v_00_u03b3_435_, lean_object* v_00_u03b1_436_, lean_object* v_s_437_, lean_object* v_H_438_, lean_object* v_w_439_, lean_object* v_a_440_){
_start:
{
lean_object* v___f_441_; lean_object* v___f_442_; lean_object* v___x_177__overap_443_; lean_object* v___x_444_; lean_object* v___f_445_; lean_object* v___f_446_; lean_object* v___x_181__overap_447_; lean_object* v___x_448_; lean_object* v___x_183__overap_449_; lean_object* v___x_450_; lean_object* v___f_451_; lean_object* v___f_452_; lean_object* v___f_453_; lean_object* v___f_454_; 
lean_inc_n(v_H_438_, 2);
lean_inc_n(v_w_439_, 2);
v___f_441_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LaplacianPrecession_llgLin___lam__0), 3, 2);
lean_closure_set(v___f_441_, 0, v_w_439_);
lean_closure_set(v___f_441_, 1, v_H_438_);
lean_inc(v_s_437_);
v___f_442_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LaplacianPrecession_llg___lam__0), 3, 2);
lean_closure_set(v___f_442_, 0, v_s_437_);
lean_closure_set(v___f_442_, 1, v_H_438_);
v___x_177__overap_443_ = ((lean_object*)(lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0));
lean_inc_n(v_a_440_, 2);
v___x_444_ = lean_apply_3(v___x_177__overap_443_, v_w_439_, v_H_438_, v_a_440_);
v___f_445_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_445_, 0, v_00_u03b3_435_);
lean_closure_set(v___f_445_, 1, v___x_444_);
v___f_446_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_446_, 0, v___f_445_);
v___x_181__overap_447_ = ((lean_object*)(lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0));
v___x_448_ = lean_apply_3(v___x_181__overap_447_, v_w_439_, v___f_442_, v_a_440_);
v___x_183__overap_449_ = ((lean_object*)(lp_LaplacianPrecession_crossProduct___at___00LaplacianPrecession_llg_spec__0));
v___x_450_ = lean_apply_3(v___x_183__overap_449_, v_s_437_, v___f_441_, v_a_440_);
v___f_451_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_451_, 0, v___x_448_);
lean_closure_set(v___f_451_, 1, v___x_450_);
v___f_452_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_452_, 0, v_00_u03b1_436_);
lean_closure_set(v___f_452_, 1, v___f_451_);
v___f_453_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_453_, 0, v___f_452_);
v___f_454_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_454_, 0, v___f_446_);
lean_closure_set(v___f_454_, 1, v___f_453_);
return v___f_454_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_LinearAlgebra_CrossProduct(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Analysis_Calculus_Deriv_Prod(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Analysis_Calculus_Deriv_Add(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Analysis_Calculus_Deriv_Mul(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Analysis_Calculus_Deriv_Pow(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Tactic(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LaplacianPrecession_LaplacianPrecession_Precession(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_LinearAlgebra_CrossProduct(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Analysis_Calculus_Deriv_Prod(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Analysis_Calculus_Deriv_Add(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Analysis_Calculus_Deriv_Mul(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Analysis_Calculus_Deriv_Pow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

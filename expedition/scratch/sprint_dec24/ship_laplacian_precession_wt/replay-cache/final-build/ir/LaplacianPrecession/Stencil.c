// Lean compiler output
// Module: LaplacianPrecession.Stencil
// Imports: public import Init public meta import Init public import Mathlib.GroupTheory.SpecificGroups.Dihedral public import Mathlib.Basic.Real.Basic public import Mathlib.Data.ZMod.Basic public import Mathlib.LinearAlgebra.Dimension.Constructions public import Mathlib.LinearAlgebra.FiniteDimensional.Defs public import Mathlib.Tactic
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
lean_object* lp_mathlib_Ring_toAddCommGroup___redArg(lean_object*);
lean_object* lp_mathlib_SubNegZeroMonoid_toNegZeroClass___redArg(lean_object*);
lean_object* l_instDecidableEqFin___boxed(lean_object*, lean_object*, lean_object*);
uint8_t l_instDecidableEqProd___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Fin_cases___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_finRange(lean_object*);
lean_object* lp_mathlib_Multiset_product___redArg(lean_object*, lean_object*);
lean_object* lp_mathlib_instDistribOfSemiring___redArg(lean_object*);
lean_object* lp_mathlib_Ring_toAddGroupWithOne___redArg(lean_object*);
lean_object* lp_mathlib_AddGroupWithOne_toAddGroup___redArg(lean_object*);
lean_object* lp_mathlib_Finset_sum___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_ZMod_val(lean_object*, lean_object*);
lean_object* lp_mathlib_Nat_iterate___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00NNReal_instSemiring_spec__2_spec__3_spec__4_spec__5(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lp_mathlib_Nat_iterate(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib_Equiv_symm___redArg(lean_object*);
lean_object* lp_mathlib_Equiv_trans___redArg(lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0(lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPos___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPos___lam__1(lean_object*);
static const lean_closure_object lp_LaplacianPrecession_LaplacianPrecession_rotPos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_LaplacianPrecession_LaplacianPrecession_rotPos___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPos___closed__0 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_rotPos___closed__0_value;
static const lean_closure_object lp_LaplacianPrecession_LaplacianPrecession_rotPos___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_LaplacianPrecession_LaplacianPrecession_rotPos___lam__1, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPos___closed__1 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_rotPos___closed__1_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession_rotPos___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_rotPos___closed__0_value),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_rotPos___closed__1_value)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPos___closed__2 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_rotPos___closed__2_value;
LEAN_EXPORT const lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPos = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_rotPos___closed__2_value;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_reflPos___lam__0(lean_object*);
static const lean_closure_object lp_LaplacianPrecession_LaplacianPrecession_reflPos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_LaplacianPrecession_LaplacianPrecession_reflPos___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_reflPos___closed__0 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_reflPos___closed__0_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession_reflPos___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_reflPos___closed__0_value),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_reflPos___closed__0_value)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_reflPos___closed__1 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_reflPos___closed__1_value;
LEAN_EXPORT const lean_object* lp_LaplacianPrecession_LaplacianPrecession_reflPos = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_reflPos___closed__1_value;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__1(lean_object*, lean_object*);
static const lean_closure_object lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__0, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_rotPos___closed__2_value)} };
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__0 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__0_value;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__1;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__2;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___boxed(lean_object*, lean_object*);
static const lean_closure_object lp_LaplacianPrecession_LaplacianPrecession_d4Pos___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___boxed, .m_arity = 2, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(4) << 1) | 1))} };
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pos___closed__0 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4Pos___closed__0_value;
LEAN_EXPORT const lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pos = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4Pos___closed__0_value;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_offset___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_offset(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPt___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_reflPt___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_reflPt___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_reflPt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_reflPt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pt___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pt___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pt(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___closed__0;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___closed__1;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencilOp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencilOp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object lp_LaplacianPrecession_LaplacianPrecession_stencil___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instDecidableEqFin___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)(((size_t)(3) << 1) | 1))} };
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencil___closed__0 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_stencil___closed__0_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession_stencil___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencil___closed__1 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_stencil___closed__1_value;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencil(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencil___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Invariants;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__0(lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3___closed__0 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3___closed__0_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3___closed__1 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3___closed__1_value;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__2(lean_object*, lean_object*);
static const lean_closure_object lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__0 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__0_value;
static const lean_closure_object lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__0_value)} };
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__1 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__1_value;
static const lean_closure_object lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__2, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__2 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__2_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__2_value),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__1_value)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__3 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__3_value;
LEAN_EXPORT const lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__3_value;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00LaplacianPrecession_lap_spec__0(lean_object*);
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession_lap___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession_lap___closed__0;
static lean_once_cell_t lp_LaplacianPrecession_LaplacianPrecession_lap___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_LaplacianPrecession_LaplacianPrecession_lap___closed__1;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_lap(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1_spec__3___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSum;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___lam__0(lean_object*, lean_object*);
static const lean_closure_object lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___lam__2___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___closed__0_value)} };
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___closed__0 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___closed__0_value;
static const lean_closure_object lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___closed__1 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___closed__1_value;
static const lean_ctor_object lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___closed__1_value),((lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___closed__0_value)}};
static const lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___closed__2 = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___closed__2_value;
LEAN_EXPORT const lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv = (const lean_object*)&lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___closed__2_value;
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPos___lam__0(lean_object* v_d_1_){
_start:
{
lean_object* v_fst_2_; lean_object* v_snd_3_; lean_object* v___x_5_; uint8_t v_isShared_6_; uint8_t v_isSharedCheck_14_; 
v_fst_2_ = lean_ctor_get(v_d_1_, 0);
v_snd_3_ = lean_ctor_get(v_d_1_, 1);
v_isSharedCheck_14_ = !lean_is_exclusive(v_d_1_);
if (v_isSharedCheck_14_ == 0)
{
v___x_5_ = v_d_1_;
v_isShared_6_ = v_isSharedCheck_14_;
goto v_resetjp_4_;
}
else
{
lean_inc(v_snd_3_);
lean_inc(v_fst_2_);
lean_dec(v_d_1_);
v___x_5_ = lean_box(0);
v_isShared_6_ = v_isSharedCheck_14_;
goto v_resetjp_4_;
}
v_resetjp_4_:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_12_; 
v___x_7_ = lean_unsigned_to_nat(3u);
v___x_8_ = lean_unsigned_to_nat(1u);
v___x_9_ = lean_nat_add(v_snd_3_, v___x_8_);
lean_dec(v_snd_3_);
v___x_10_ = lean_nat_sub(v___x_7_, v___x_9_);
lean_dec(v___x_9_);
if (v_isShared_6_ == 0)
{
lean_ctor_set(v___x_5_, 1, v_fst_2_);
lean_ctor_set(v___x_5_, 0, v___x_10_);
v___x_12_ = v___x_5_;
goto v_reusejp_11_;
}
else
{
lean_object* v_reuseFailAlloc_13_; 
v_reuseFailAlloc_13_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_13_, 0, v___x_10_);
lean_ctor_set(v_reuseFailAlloc_13_, 1, v_fst_2_);
v___x_12_ = v_reuseFailAlloc_13_;
goto v_reusejp_11_;
}
v_reusejp_11_:
{
return v___x_12_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPos___lam__1(lean_object* v_d_15_){
_start:
{
lean_object* v_fst_16_; lean_object* v_snd_17_; lean_object* v___x_19_; uint8_t v_isShared_20_; uint8_t v_isSharedCheck_28_; 
v_fst_16_ = lean_ctor_get(v_d_15_, 0);
v_snd_17_ = lean_ctor_get(v_d_15_, 1);
v_isSharedCheck_28_ = !lean_is_exclusive(v_d_15_);
if (v_isSharedCheck_28_ == 0)
{
v___x_19_ = v_d_15_;
v_isShared_20_ = v_isSharedCheck_28_;
goto v_resetjp_18_;
}
else
{
lean_inc(v_snd_17_);
lean_inc(v_fst_16_);
lean_dec(v_d_15_);
v___x_19_ = lean_box(0);
v_isShared_20_ = v_isSharedCheck_28_;
goto v_resetjp_18_;
}
v_resetjp_18_:
{
lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_26_; 
v___x_21_ = lean_unsigned_to_nat(3u);
v___x_22_ = lean_unsigned_to_nat(1u);
v___x_23_ = lean_nat_add(v_fst_16_, v___x_22_);
lean_dec(v_fst_16_);
v___x_24_ = lean_nat_sub(v___x_21_, v___x_23_);
lean_dec(v___x_23_);
if (v_isShared_20_ == 0)
{
lean_ctor_set(v___x_19_, 1, v___x_24_);
lean_ctor_set(v___x_19_, 0, v_snd_17_);
v___x_26_ = v___x_19_;
goto v_reusejp_25_;
}
else
{
lean_object* v_reuseFailAlloc_27_; 
v_reuseFailAlloc_27_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_27_, 0, v_snd_17_);
lean_ctor_set(v_reuseFailAlloc_27_, 1, v___x_24_);
v___x_26_ = v_reuseFailAlloc_27_;
goto v_reusejp_25_;
}
v_reusejp_25_:
{
return v___x_26_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_reflPos___lam__0(lean_object* v_d_35_){
_start:
{
lean_object* v_fst_36_; lean_object* v_snd_37_; lean_object* v___x_39_; uint8_t v_isShared_40_; uint8_t v_isSharedCheck_48_; 
v_fst_36_ = lean_ctor_get(v_d_35_, 0);
v_snd_37_ = lean_ctor_get(v_d_35_, 1);
v_isSharedCheck_48_ = !lean_is_exclusive(v_d_35_);
if (v_isSharedCheck_48_ == 0)
{
v___x_39_ = v_d_35_;
v_isShared_40_ = v_isSharedCheck_48_;
goto v_resetjp_38_;
}
else
{
lean_inc(v_snd_37_);
lean_inc(v_fst_36_);
lean_dec(v_d_35_);
v___x_39_ = lean_box(0);
v_isShared_40_ = v_isSharedCheck_48_;
goto v_resetjp_38_;
}
v_resetjp_38_:
{
lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_46_; 
v___x_41_ = lean_unsigned_to_nat(3u);
v___x_42_ = lean_unsigned_to_nat(1u);
v___x_43_ = lean_nat_add(v_fst_36_, v___x_42_);
lean_dec(v_fst_36_);
v___x_44_ = lean_nat_sub(v___x_41_, v___x_43_);
lean_dec(v___x_43_);
if (v_isShared_40_ == 0)
{
lean_ctor_set(v___x_39_, 0, v___x_44_);
v___x_46_ = v___x_39_;
goto v_reusejp_45_;
}
else
{
lean_object* v_reuseFailAlloc_47_; 
v_reuseFailAlloc_47_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_47_, 0, v___x_44_);
lean_ctor_set(v_reuseFailAlloc_47_, 1, v_snd_37_);
v___x_46_ = v_reuseFailAlloc_47_;
goto v_reusejp_45_;
}
v_reusejp_45_:
{
return v___x_46_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__0(lean_object* v___x_53_, lean_object* v___y_54_){
_start:
{
lean_object* v_toFun_55_; lean_object* v___x_56_; 
v_toFun_55_ = lean_ctor_get(v___x_53_, 0);
lean_inc(v_toFun_55_);
lean_dec_ref(v___x_53_);
v___x_56_ = lean_apply_1(v_toFun_55_, v___y_54_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__1(lean_object* v___x_57_, lean_object* v___y_58_){
_start:
{
lean_object* v_toFun_59_; lean_object* v___x_60_; 
v_toFun_59_ = lean_ctor_get(v___x_57_, 0);
lean_inc(v_toFun_59_);
lean_dec_ref(v___x_57_);
v___x_60_ = lean_apply_1(v_toFun_59_, v___y_58_);
return v___x_60_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__1(void){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_63_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession_rotPos));
v___x_64_ = lp_mathlib_Equiv_symm___redArg(v___x_63_);
return v___x_64_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__2(void){
_start:
{
lean_object* v___x_65_; lean_object* v___f_66_; 
v___x_65_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__1, &lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__1_once, _init_lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__1);
v___f_66_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__1), 2, 1);
lean_closure_set(v___f_66_, 0, v___x_65_);
return v___f_66_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4(lean_object* v___x_67_, lean_object* v_x_68_){
_start:
{
if (lean_obj_tag(v_x_68_) == 0)
{
lean_object* v_a_69_; lean_object* v___f_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___f_73_; lean_object* v___x_74_; lean_object* v___x_75_; 
v_a_69_ = lean_ctor_get(v_x_68_, 0);
v___f_70_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__0));
v___x_71_ = lp_mathlib_ZMod_val(v___x_67_, v_a_69_);
lean_inc(v___x_71_);
v___x_72_ = lean_alloc_closure((void*)(lp_mathlib_Nat_iterate), 4, 3);
lean_closure_set(v___x_72_, 0, lean_box(0));
lean_closure_set(v___x_72_, 1, v___f_70_);
lean_closure_set(v___x_72_, 2, v___x_71_);
v___f_73_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__2, &lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__2_once, _init_lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__2);
v___x_74_ = lean_alloc_closure((void*)(lp_mathlib_Nat_iterate), 4, 3);
lean_closure_set(v___x_74_, 0, lean_box(0));
lean_closure_set(v___x_74_, 1, v___f_73_);
lean_closure_set(v___x_74_, 2, v___x_71_);
v___x_75_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_75_, 0, v___x_72_);
lean_ctor_set(v___x_75_, 1, v___x_74_);
return v___x_75_;
}
else
{
lean_object* v_a_76_; lean_object* v___x_77_; lean_object* v___f_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___f_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v_a_76_ = lean_ctor_get(v_x_68_, 0);
v___x_77_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession_reflPos));
v___f_78_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__0));
v___x_79_ = lp_mathlib_ZMod_val(v___x_67_, v_a_76_);
lean_inc(v___x_79_);
v___x_80_ = lean_alloc_closure((void*)(lp_mathlib_Nat_iterate), 4, 3);
lean_closure_set(v___x_80_, 0, lean_box(0));
lean_closure_set(v___x_80_, 1, v___f_78_);
lean_closure_set(v___x_80_, 2, v___x_79_);
v___f_81_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__2, &lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__2_once, _init_lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___closed__2);
v___x_82_ = lean_alloc_closure((void*)(lp_mathlib_Nat_iterate), 4, 3);
lean_closure_set(v___x_82_, 0, lean_box(0));
lean_closure_set(v___x_82_, 1, v___f_81_);
lean_closure_set(v___x_82_, 2, v___x_79_);
v___x_83_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_83_, 0, v___x_80_);
lean_ctor_set(v___x_83_, 1, v___x_82_);
v___x_84_ = lp_mathlib_Equiv_trans___redArg(v___x_83_, v___x_77_);
return v___x_84_;
}
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4___boxed(lean_object* v___x_85_, lean_object* v_x_86_){
_start:
{
lean_object* v_res_87_; 
v_res_87_ = lp_LaplacianPrecession_LaplacianPrecession_d4Pos___lam__4(v___x_85_, v_x_86_);
lean_dec_ref(v_x_86_);
lean_dec(v___x_85_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_offset___redArg(lean_object* v_inst_91_, lean_object* v_d_92_){
_start:
{
lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v_toAddMonoidWithOne_95_; lean_object* v_toSub_96_; lean_object* v_toNatCast_97_; lean_object* v_toOne_98_; lean_object* v_fst_99_; lean_object* v_snd_100_; lean_object* v___x_102_; uint8_t v_isShared_103_; uint8_t v_isSharedCheck_111_; 
v___x_93_ = lp_mathlib_Ring_toAddGroupWithOne___redArg(v_inst_91_);
v___x_94_ = lp_mathlib_AddGroupWithOne_toAddGroup___redArg(v___x_93_);
v_toAddMonoidWithOne_95_ = lean_ctor_get(v___x_93_, 1);
lean_inc_ref(v_toAddMonoidWithOne_95_);
lean_dec_ref(v___x_93_);
v_toSub_96_ = lean_ctor_get(v___x_94_, 2);
lean_inc(v_toSub_96_);
lean_dec_ref(v___x_94_);
v_toNatCast_97_ = lean_ctor_get(v_toAddMonoidWithOne_95_, 0);
lean_inc(v_toNatCast_97_);
v_toOne_98_ = lean_ctor_get(v_toAddMonoidWithOne_95_, 2);
lean_inc(v_toOne_98_);
lean_dec_ref(v_toAddMonoidWithOne_95_);
v_fst_99_ = lean_ctor_get(v_d_92_, 0);
v_snd_100_ = lean_ctor_get(v_d_92_, 1);
v_isSharedCheck_111_ = !lean_is_exclusive(v_d_92_);
if (v_isSharedCheck_111_ == 0)
{
v___x_102_ = v_d_92_;
v_isShared_103_ = v_isSharedCheck_111_;
goto v_resetjp_101_;
}
else
{
lean_inc(v_snd_100_);
lean_inc(v_fst_99_);
lean_dec(v_d_92_);
v___x_102_ = lean_box(0);
v_isShared_103_ = v_isSharedCheck_111_;
goto v_resetjp_101_;
}
v_resetjp_101_:
{
lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_109_; 
lean_inc(v_toNatCast_97_);
v___x_104_ = lean_apply_1(v_toNatCast_97_, v_fst_99_);
lean_inc(v_toSub_96_);
lean_inc(v_toOne_98_);
v___x_105_ = lean_apply_2(v_toSub_96_, v___x_104_, v_toOne_98_);
v___x_106_ = lean_apply_1(v_toNatCast_97_, v_snd_100_);
v___x_107_ = lean_apply_2(v_toSub_96_, v___x_106_, v_toOne_98_);
if (v_isShared_103_ == 0)
{
lean_ctor_set(v___x_102_, 1, v___x_107_);
lean_ctor_set(v___x_102_, 0, v___x_105_);
v___x_109_ = v___x_102_;
goto v_reusejp_108_;
}
else
{
lean_object* v_reuseFailAlloc_110_; 
v_reuseFailAlloc_110_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_110_, 0, v___x_105_);
lean_ctor_set(v_reuseFailAlloc_110_, 1, v___x_107_);
v___x_109_ = v_reuseFailAlloc_110_;
goto v_reusejp_108_;
}
v_reusejp_108_:
{
return v___x_109_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_offset(lean_object* v_R_112_, lean_object* v_inst_113_, lean_object* v_d_114_){
_start:
{
lean_object* v___x_115_; 
v___x_115_ = lp_LaplacianPrecession_LaplacianPrecession_offset___redArg(v_inst_113_, v_d_114_);
return v___x_115_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPt___redArg(lean_object* v_inst_116_, lean_object* v_p_117_){
_start:
{
lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v_toNeg_120_; lean_object* v_fst_121_; lean_object* v_snd_122_; lean_object* v___x_124_; uint8_t v_isShared_125_; uint8_t v_isSharedCheck_130_; 
v___x_118_ = lp_mathlib_Ring_toAddCommGroup___redArg(v_inst_116_);
v___x_119_ = lp_mathlib_SubNegZeroMonoid_toNegZeroClass___redArg(v___x_118_);
lean_dec_ref(v___x_118_);
v_toNeg_120_ = lean_ctor_get(v___x_119_, 1);
lean_inc(v_toNeg_120_);
lean_dec_ref(v___x_119_);
v_fst_121_ = lean_ctor_get(v_p_117_, 0);
v_snd_122_ = lean_ctor_get(v_p_117_, 1);
v_isSharedCheck_130_ = !lean_is_exclusive(v_p_117_);
if (v_isSharedCheck_130_ == 0)
{
v___x_124_ = v_p_117_;
v_isShared_125_ = v_isSharedCheck_130_;
goto v_resetjp_123_;
}
else
{
lean_inc(v_snd_122_);
lean_inc(v_fst_121_);
lean_dec(v_p_117_);
v___x_124_ = lean_box(0);
v_isShared_125_ = v_isSharedCheck_130_;
goto v_resetjp_123_;
}
v_resetjp_123_:
{
lean_object* v___x_126_; lean_object* v___x_128_; 
v___x_126_ = lean_apply_1(v_toNeg_120_, v_snd_122_);
if (v_isShared_125_ == 0)
{
lean_ctor_set(v___x_124_, 1, v_fst_121_);
lean_ctor_set(v___x_124_, 0, v___x_126_);
v___x_128_ = v___x_124_;
goto v_reusejp_127_;
}
else
{
lean_object* v_reuseFailAlloc_129_; 
v_reuseFailAlloc_129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_129_, 0, v___x_126_);
lean_ctor_set(v_reuseFailAlloc_129_, 1, v_fst_121_);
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
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPt___redArg___boxed(lean_object* v_inst_131_, lean_object* v_p_132_){
_start:
{
lean_object* v_res_133_; 
v_res_133_ = lp_LaplacianPrecession_LaplacianPrecession_rotPt___redArg(v_inst_131_, v_p_132_);
lean_dec_ref(v_inst_131_);
return v_res_133_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPt(lean_object* v_R_134_, lean_object* v_inst_135_, lean_object* v_p_136_){
_start:
{
lean_object* v___x_137_; 
v___x_137_ = lp_LaplacianPrecession_LaplacianPrecession_rotPt___redArg(v_inst_135_, v_p_136_);
return v___x_137_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_rotPt___boxed(lean_object* v_R_138_, lean_object* v_inst_139_, lean_object* v_p_140_){
_start:
{
lean_object* v_res_141_; 
v_res_141_ = lp_LaplacianPrecession_LaplacianPrecession_rotPt(v_R_138_, v_inst_139_, v_p_140_);
lean_dec_ref(v_inst_139_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_reflPt___redArg(lean_object* v_inst_142_, lean_object* v_p_143_){
_start:
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v_toNeg_146_; lean_object* v_fst_147_; lean_object* v_snd_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_156_; 
v___x_144_ = lp_mathlib_Ring_toAddCommGroup___redArg(v_inst_142_);
v___x_145_ = lp_mathlib_SubNegZeroMonoid_toNegZeroClass___redArg(v___x_144_);
lean_dec_ref(v___x_144_);
v_toNeg_146_ = lean_ctor_get(v___x_145_, 1);
lean_inc(v_toNeg_146_);
lean_dec_ref(v___x_145_);
v_fst_147_ = lean_ctor_get(v_p_143_, 0);
v_snd_148_ = lean_ctor_get(v_p_143_, 1);
v_isSharedCheck_156_ = !lean_is_exclusive(v_p_143_);
if (v_isSharedCheck_156_ == 0)
{
v___x_150_ = v_p_143_;
v_isShared_151_ = v_isSharedCheck_156_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_snd_148_);
lean_inc(v_fst_147_);
lean_dec(v_p_143_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_156_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v___x_152_; lean_object* v___x_154_; 
v___x_152_ = lean_apply_1(v_toNeg_146_, v_fst_147_);
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 0, v___x_152_);
v___x_154_ = v___x_150_;
goto v_reusejp_153_;
}
else
{
lean_object* v_reuseFailAlloc_155_; 
v_reuseFailAlloc_155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_155_, 0, v___x_152_);
lean_ctor_set(v_reuseFailAlloc_155_, 1, v_snd_148_);
v___x_154_ = v_reuseFailAlloc_155_;
goto v_reusejp_153_;
}
v_reusejp_153_:
{
return v___x_154_;
}
}
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_reflPt___redArg___boxed(lean_object* v_inst_157_, lean_object* v_p_158_){
_start:
{
lean_object* v_res_159_; 
v_res_159_ = lp_LaplacianPrecession_LaplacianPrecession_reflPt___redArg(v_inst_157_, v_p_158_);
lean_dec_ref(v_inst_157_);
return v_res_159_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_reflPt(lean_object* v_R_160_, lean_object* v_inst_161_, lean_object* v_p_162_){
_start:
{
lean_object* v___x_163_; 
v___x_163_ = lp_LaplacianPrecession_LaplacianPrecession_reflPt___redArg(v_inst_161_, v_p_162_);
return v___x_163_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_reflPt___boxed(lean_object* v_R_164_, lean_object* v_inst_165_, lean_object* v_p_166_){
_start:
{
lean_object* v_res_167_; 
v_res_167_ = lp_LaplacianPrecession_LaplacianPrecession_reflPt(v_R_164_, v_inst_165_, v_p_166_);
lean_dec_ref(v_inst_165_);
return v_res_167_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pt___redArg(lean_object* v_inst_168_, lean_object* v_x_169_, lean_object* v_a_170_){
_start:
{
if (lean_obj_tag(v_x_169_) == 0)
{
lean_object* v_a_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v_a_171_ = lean_ctor_get(v_x_169_, 0);
v___x_172_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LaplacianPrecession_rotPt___boxed), 3, 2);
lean_closure_set(v___x_172_, 0, lean_box(0));
lean_closure_set(v___x_172_, 1, v_inst_168_);
v___x_173_ = lean_unsigned_to_nat(4u);
v___x_174_ = lp_mathlib_ZMod_val(v___x_173_, v_a_171_);
v___x_175_ = lp_mathlib_Nat_iterate___redArg(v___x_172_, v___x_174_, v_a_170_);
return v___x_175_;
}
else
{
lean_object* v_a_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v_a_176_ = lean_ctor_get(v_x_169_, 0);
lean_inc_ref(v_inst_168_);
v___x_177_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LaplacianPrecession_rotPt___boxed), 3, 2);
lean_closure_set(v___x_177_, 0, lean_box(0));
lean_closure_set(v___x_177_, 1, v_inst_168_);
v___x_178_ = lean_unsigned_to_nat(4u);
v___x_179_ = lp_mathlib_ZMod_val(v___x_178_, v_a_176_);
v___x_180_ = lp_mathlib_Nat_iterate___redArg(v___x_177_, v___x_179_, v_a_170_);
v___x_181_ = lp_LaplacianPrecession_LaplacianPrecession_reflPt___redArg(v_inst_168_, v___x_180_);
lean_dec_ref(v_inst_168_);
return v___x_181_;
}
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pt___redArg___boxed(lean_object* v_inst_182_, lean_object* v_x_183_, lean_object* v_a_184_){
_start:
{
lean_object* v_res_185_; 
v_res_185_ = lp_LaplacianPrecession_LaplacianPrecession_d4Pt___redArg(v_inst_182_, v_x_183_, v_a_184_);
lean_dec_ref(v_x_183_);
return v_res_185_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pt(lean_object* v_R_186_, lean_object* v_inst_187_, lean_object* v_x_188_, lean_object* v_a_189_){
_start:
{
lean_object* v___x_190_; 
v___x_190_ = lp_LaplacianPrecession_LaplacianPrecession_d4Pt___redArg(v_inst_187_, v_x_188_, v_a_189_);
return v___x_190_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4Pt___boxed(lean_object* v_R_191_, lean_object* v_inst_192_, lean_object* v_x_193_, lean_object* v_a_194_){
_start:
{
lean_object* v_res_195_; 
v_res_195_ = lp_LaplacianPrecession_LaplacianPrecession_d4Pt(v_R_191_, v_inst_192_, v_x_193_, v_a_194_);
lean_dec_ref(v_x_193_);
return v_res_195_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___lam__0(lean_object* v_x_196_, lean_object* v_W_197_, lean_object* v_inst_198_, lean_object* v_toAdd_199_, lean_object* v_u_200_, lean_object* v_inst_201_, lean_object* v_d_202_){
_start:
{
lean_object* v_fst_203_; lean_object* v_snd_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v_fst_207_; lean_object* v_snd_208_; lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_219_; 
v_fst_203_ = lean_ctor_get(v_x_196_, 0);
lean_inc(v_fst_203_);
v_snd_204_ = lean_ctor_get(v_x_196_, 1);
lean_inc(v_snd_204_);
lean_dec_ref(v_x_196_);
lean_inc_ref(v_d_202_);
v___x_205_ = lean_apply_1(v_W_197_, v_d_202_);
v___x_206_ = lp_LaplacianPrecession_LaplacianPrecession_offset___redArg(v_inst_198_, v_d_202_);
v_fst_207_ = lean_ctor_get(v___x_206_, 0);
v_snd_208_ = lean_ctor_get(v___x_206_, 1);
v_isSharedCheck_219_ = !lean_is_exclusive(v___x_206_);
if (v_isSharedCheck_219_ == 0)
{
v___x_210_ = v___x_206_;
v_isShared_211_ = v_isSharedCheck_219_;
goto v_resetjp_209_;
}
else
{
lean_inc(v_snd_208_);
lean_inc(v_fst_207_);
lean_dec(v___x_206_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_219_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_215_; 
lean_inc(v_toAdd_199_);
v___x_212_ = lean_apply_2(v_toAdd_199_, v_fst_203_, v_fst_207_);
v___x_213_ = lean_apply_2(v_toAdd_199_, v_snd_204_, v_snd_208_);
if (v_isShared_211_ == 0)
{
lean_ctor_set(v___x_210_, 1, v___x_213_);
lean_ctor_set(v___x_210_, 0, v___x_212_);
v___x_215_ = v___x_210_;
goto v_reusejp_214_;
}
else
{
lean_object* v_reuseFailAlloc_218_; 
v_reuseFailAlloc_218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_218_, 0, v___x_212_);
lean_ctor_set(v_reuseFailAlloc_218_, 1, v___x_213_);
v___x_215_ = v_reuseFailAlloc_218_;
goto v_reusejp_214_;
}
v_reusejp_214_:
{
lean_object* v___x_216_; lean_object* v___x_217_; 
v___x_216_ = lean_apply_1(v_u_200_, v___x_215_);
v___x_217_ = lean_apply_2(v_inst_201_, v___x_205_, v___x_216_);
return v___x_217_;
}
}
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___closed__0(void){
_start:
{
lean_object* v___x_220_; lean_object* v___x_221_; 
v___x_220_ = lean_unsigned_to_nat(3u);
v___x_221_ = l_List_finRange(v___x_220_);
return v___x_221_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___closed__1(void){
_start:
{
lean_object* v___x_222_; lean_object* v___x_223_; 
v___x_222_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___closed__0, &lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___closed__0_once, _init_lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___closed__0);
v___x_223_ = lp_mathlib_Multiset_product___redArg(v___x_222_, v___x_222_);
return v___x_223_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg(lean_object* v_inst_224_, lean_object* v_inst_225_, lean_object* v_inst_226_, lean_object* v_W_227_, lean_object* v_u_228_, lean_object* v_x_229_){
_start:
{
lean_object* v___x_230_; lean_object* v_toSemiring_231_; lean_object* v___x_232_; lean_object* v_toAdd_233_; lean_object* v___f_234_; lean_object* v___x_235_; 
v___x_230_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___closed__1, &lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___closed__1_once, _init_lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___closed__1);
v_toSemiring_231_ = lean_ctor_get(v_inst_224_, 0);
lean_inc_ref(v_toSemiring_231_);
v___x_232_ = lp_mathlib_instDistribOfSemiring___redArg(v_toSemiring_231_);
v_toAdd_233_ = lean_ctor_get(v___x_232_, 1);
lean_inc(v_toAdd_233_);
lean_dec_ref(v___x_232_);
v___f_234_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___lam__0), 7, 6);
lean_closure_set(v___f_234_, 0, v_x_229_);
lean_closure_set(v___f_234_, 1, v_W_227_);
lean_closure_set(v___f_234_, 2, v_inst_224_);
lean_closure_set(v___f_234_, 3, v_toAdd_233_);
lean_closure_set(v___f_234_, 4, v_u_228_);
lean_closure_set(v___f_234_, 5, v_inst_226_);
v___x_235_ = lp_mathlib_Finset_sum___redArg(v_inst_225_, v___x_230_, v___f_234_);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg___boxed(lean_object* v_inst_236_, lean_object* v_inst_237_, lean_object* v_inst_238_, lean_object* v_W_239_, lean_object* v_u_240_, lean_object* v_x_241_){
_start:
{
lean_object* v_res_242_; 
v_res_242_ = lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg(v_inst_236_, v_inst_237_, v_inst_238_, v_W_239_, v_u_240_, v_x_241_);
lean_dec_ref(v_inst_237_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencilOp(lean_object* v_R_243_, lean_object* v_inst_244_, lean_object* v_A_245_, lean_object* v_inst_246_, lean_object* v_inst_247_, lean_object* v_W_248_, lean_object* v_u_249_, lean_object* v_x_250_){
_start:
{
lean_object* v___x_251_; 
v___x_251_ = lp_LaplacianPrecession_LaplacianPrecession_stencilOp___redArg(v_inst_244_, v_inst_246_, v_inst_247_, v_W_248_, v_u_249_, v_x_250_);
return v___x_251_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencilOp___boxed(lean_object* v_R_252_, lean_object* v_inst_253_, lean_object* v_A_254_, lean_object* v_inst_255_, lean_object* v_inst_256_, lean_object* v_W_257_, lean_object* v_u_258_, lean_object* v_x_259_){
_start:
{
lean_object* v_res_260_; 
v_res_260_ = lp_LaplacianPrecession_LaplacianPrecession_stencilOp(v_R_252_, v_inst_253_, v_A_254_, v_inst_255_, v_inst_256_, v_W_257_, v_u_258_, v_x_259_);
lean_dec_ref(v_inst_255_);
return v_res_260_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencil(lean_object* v_c_265_, lean_object* v_wo_266_, lean_object* v_wd_267_, lean_object* v_d_268_){
_start:
{
lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; uint8_t v___x_272_; 
v___x_269_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession_stencil___closed__0));
v___x_270_ = lean_unsigned_to_nat(1u);
v___x_271_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession_stencil___closed__1));
lean_inc_ref(v_d_268_);
v___x_272_ = l_instDecidableEqProd___redArg(v___x_269_, v___x_269_, v_d_268_, v___x_271_);
if (v___x_272_ == 0)
{
lean_object* v_fst_273_; lean_object* v_snd_274_; uint8_t v___x_275_; 
v_fst_273_ = lean_ctor_get(v_d_268_, 0);
lean_inc(v_fst_273_);
v_snd_274_ = lean_ctor_get(v_d_268_, 1);
lean_inc(v_snd_274_);
lean_dec_ref(v_d_268_);
v___x_275_ = lean_nat_dec_eq(v_fst_273_, v___x_270_);
lean_dec(v_fst_273_);
if (v___x_275_ == 0)
{
uint8_t v___x_276_; 
v___x_276_ = lean_nat_dec_eq(v_snd_274_, v___x_270_);
lean_dec(v_snd_274_);
if (v___x_276_ == 0)
{
lean_inc(v_wd_267_);
return v_wd_267_;
}
else
{
lean_inc(v_wo_266_);
return v_wo_266_;
}
}
else
{
lean_dec(v_snd_274_);
lean_inc(v_wo_266_);
return v_wo_266_;
}
}
else
{
lean_dec_ref(v_d_268_);
lean_inc(v_c_265_);
return v_c_265_;
}
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_stencil___boxed(lean_object* v_c_277_, lean_object* v_wo_278_, lean_object* v_wd_279_, lean_object* v_d_280_){
_start:
{
lean_object* v_res_281_; 
v_res_281_ = lp_LaplacianPrecession_LaplacianPrecession_stencil(v_c_277_, v_wo_278_, v_wd_279_, v_d_280_);
lean_dec(v_wd_279_);
lean_dec(v_wo_278_);
lean_dec(v_c_277_);
return v_res_281_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession_d4Invariants(void){
_start:
{
lean_object* v___x_282_; 
v___x_282_ = lean_box(0);
return v___x_282_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__0(lean_object* v___y_283_){
_start:
{
lean_internal_panic_unreachable();
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__0___boxed(lean_object* v___y_284_){
_start:
{
lean_object* v_res_285_; 
v_res_285_ = lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__0(v___y_284_);
lean_dec(v___y_284_);
return v_res_285_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__1(lean_object* v___x_286_, lean_object* v___f_287_, lean_object* v___y_288_){
_start:
{
lean_object* v___x_289_; 
v___x_289_ = l_Fin_cases___redArg(v___x_286_, v___f_287_, v___y_288_);
return v___x_289_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__1___boxed(lean_object* v___x_290_, lean_object* v___f_291_, lean_object* v___y_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__1(v___x_290_, v___f_291_, v___y_292_);
lean_dec(v___y_292_);
lean_dec(v___x_290_);
return v_res_293_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3(lean_object* v___f_299_, lean_object* v_W_300_, lean_object* v___y_301_){
_start:
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___f_308_; lean_object* v___f_309_; lean_object* v___x_310_; 
v___x_302_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession_stencil___closed__1));
lean_inc_n(v_W_300_, 2);
v___x_303_ = lean_apply_1(v_W_300_, v___x_302_);
v___x_304_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3___closed__0));
v___x_305_ = lean_apply_1(v_W_300_, v___x_304_);
v___x_306_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3___closed__1));
v___x_307_ = lean_apply_1(v_W_300_, v___x_306_);
v___f_308_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__1___boxed), 3, 2);
lean_closure_set(v___f_308_, 0, v___x_307_);
lean_closure_set(v___f_308_, 1, v___f_299_);
v___f_309_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__1___boxed), 3, 2);
lean_closure_set(v___f_309_, 0, v___x_305_);
lean_closure_set(v___f_309_, 1, v___f_308_);
v___x_310_ = l_Fin_cases___redArg(v___x_303_, v___f_309_, v___y_301_);
lean_dec(v___x_303_);
return v___x_310_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3___boxed(lean_object* v___f_311_, lean_object* v_W_312_, lean_object* v___y_313_){
_start:
{
lean_object* v_res_314_; 
v_res_314_ = lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3(v___f_311_, v_W_312_, v___y_313_);
lean_dec(v___y_313_);
return v_res_314_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__2(lean_object* v_p_315_, lean_object* v___y_316_){
_start:
{
lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; 
v___x_317_ = lean_unsigned_to_nat(0u);
lean_inc_n(v_p_315_, 2);
v___x_318_ = lean_apply_1(v_p_315_, v___x_317_);
v___x_319_ = lean_unsigned_to_nat(1u);
v___x_320_ = lean_apply_1(v_p_315_, v___x_319_);
v___x_321_ = lean_unsigned_to_nat(2u);
v___x_322_ = lean_apply_1(v_p_315_, v___x_321_);
v___x_323_ = lp_LaplacianPrecession_LaplacianPrecession_stencil(v___x_318_, v___x_320_, v___x_322_, v___y_316_);
lean_dec(v___x_322_);
lean_dec(v___x_320_);
lean_dec(v___x_318_);
return v___x_323_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1___lam__0(lean_object* v___x_332_, lean_object* v_x_333_){
_start:
{
lean_inc_ref(v___x_332_);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1___lam__0___boxed(lean_object* v___x_334_, lean_object* v_x_335_){
_start:
{
lean_object* v_res_336_; 
v_res_336_ = lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1___lam__0(v___x_334_, v_x_335_);
lean_dec(v_x_335_);
lean_dec_ref(v___x_334_);
return v_res_336_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1(lean_object* v_a_337_){
_start:
{
lean_object* v___x_338_; lean_object* v___f_339_; 
v___x_338_ = lp_mathlib_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00NNReal_instSemiring_spec__2_spec__3_spec__4_spec__5(v_a_337_);
v___f_339_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_339_, 0, v___x_338_);
return v___f_339_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0(lean_object* v_a_340_){
_start:
{
lean_object* v___x_341_; 
v___x_341_ = lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1(v_a_340_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_Nat_cast___at___00LaplacianPrecession_lap_spec__0(lean_object* v_a_342_){
_start:
{
lean_object* v___x_343_; 
v___x_343_ = lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1(v_a_342_);
return v___x_343_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession_lap___closed__0(void){
_start:
{
lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_344_ = lean_unsigned_to_nat(4u);
v___x_345_ = lp_LaplacianPrecession_Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1(v___x_344_);
return v___x_345_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession_lap___closed__1(void){
_start:
{
lean_object* v___x_346_; lean_object* v___f_347_; 
v___x_346_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession_lap___closed__0, &lp_LaplacianPrecession_LaplacianPrecession_lap___closed__0_once, _init_lp_LaplacianPrecession_LaplacianPrecession_lap___closed__0);
v___f_347_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_347_, 0, v___x_346_);
return v___f_347_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_lap(lean_object* v_wo_348_, lean_object* v_wd_349_, lean_object* v_a_350_){
_start:
{
lean_object* v___x_351_; lean_object* v___f_352_; lean_object* v___f_353_; lean_object* v___f_354_; lean_object* v___f_355_; lean_object* v___f_356_; lean_object* v___x_357_; 
v___x_351_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession_lap___closed__0, &lp_LaplacianPrecession_LaplacianPrecession_lap___closed__0_once, _init_lp_LaplacianPrecession_LaplacianPrecession_lap___closed__0);
v___f_352_ = lean_obj_once(&lp_LaplacianPrecession_LaplacianPrecession_lap___closed__1, &lp_LaplacianPrecession_LaplacianPrecession_lap___closed__1_once, _init_lp_LaplacianPrecession_LaplacianPrecession_lap___closed__1);
lean_inc(v_wo_348_);
v___f_353_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_353_, 0, v___f_352_);
lean_closure_set(v___f_353_, 1, v_wo_348_);
lean_inc(v_wd_349_);
v___f_354_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_mul___lam__0), 3, 2);
lean_closure_set(v___f_354_, 0, v___x_351_);
lean_closure_set(v___f_354_, 1, v_wd_349_);
v___f_355_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_neg___lam__0), 2, 1);
lean_closure_set(v___f_355_, 0, v___f_354_);
v___f_356_ = lean_alloc_closure((void*)(lp_mathlib___private_Mathlib_Basic_Real_Basic_0__Real_add___lam__0), 3, 2);
lean_closure_set(v___f_356_, 0, v___f_353_);
lean_closure_set(v___f_356_, 1, v___f_355_);
v___x_357_ = lp_LaplacianPrecession_LaplacianPrecession_stencil(v___f_356_, v_wo_348_, v_wd_349_, v_a_350_);
lean_dec(v_wd_349_);
lean_dec(v_wo_348_);
lean_dec_ref(v___f_356_);
return v___x_357_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1_spec__3___redArg___lam__0(lean_object* v_x_358_, lean_object* v_x_359_){
_start:
{
lean_inc_ref(v_x_358_);
return v_x_358_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1_spec__3___redArg___lam__0___boxed(lean_object* v_x_360_, lean_object* v_x_361_){
_start:
{
lean_object* v_res_362_; 
v_res_362_ = lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1_spec__3___redArg___lam__0(v_x_360_, v_x_361_);
lean_dec(v_x_361_);
lean_dec_ref(v_x_360_);
return v_res_362_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_x_363_){
_start:
{
lean_object* v___f_364_; 
v___f_364_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1_spec__3___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_364_, 0, v_x_363_);
return v___f_364_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1_spec__3(lean_object* v_inst_365_, lean_object* v_inst_366_, lean_object* v_x_367_){
_start:
{
lean_object* v___f_368_; 
v___f_368_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_CauSeq_const___at___00CauSeq_Completion_ofRat___at___00Rat_cast___at___00Rat_cast___at___00Inclusion_IntervalDyadicReal_Dyadic_toReal_spec__0_spec__1_spec__3_spec__4___at___00Nat_cast___at___00Nat_cast___at___00Nat_cast___at___00LaplacianPrecession_lap_spec__0_spec__0_spec__1_spec__3___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_368_, 0, v_x_367_);
return v___f_368_;
}
}
static lean_object* _init_lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSum(void){
_start:
{
lean_object* v___x_369_; 
v___x_369_ = lean_box(0);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___lam__2(lean_object* v___f_370_, lean_object* v_W_371_, lean_object* v___y_372_){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___f_377_; lean_object* v___x_378_; 
v___x_373_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3___closed__0));
lean_inc(v_W_371_);
v___x_374_ = lean_apply_1(v_W_371_, v___x_373_);
v___x_375_ = ((lean_object*)(lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__3___closed__1));
v___x_376_ = lean_apply_1(v_W_371_, v___x_375_);
v___f_377_ = lean_alloc_closure((void*)(lp_LaplacianPrecession_LaplacianPrecession_d4InvariantsEquiv___lam__1___boxed), 3, 2);
lean_closure_set(v___f_377_, 0, v___x_376_);
lean_closure_set(v___f_377_, 1, v___f_370_);
v___x_378_ = l_Fin_cases___redArg(v___x_374_, v___f_377_, v___y_372_);
lean_dec(v___x_374_);
return v___x_378_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___lam__2___boxed(lean_object* v___f_379_, lean_object* v_W_380_, lean_object* v___y_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___lam__2(v___f_379_, v_W_380_, v___y_381_);
lean_dec(v___y_381_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSumEquiv___lam__0(lean_object* v_p_383_, lean_object* v___y_384_){
_start:
{
lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_385_ = lean_unsigned_to_nat(0u);
lean_inc(v_p_383_);
v___x_386_ = lean_apply_1(v_p_383_, v___x_385_);
v___x_387_ = lean_unsigned_to_nat(1u);
v___x_388_ = lean_apply_1(v_p_383_, v___x_387_);
v___x_389_ = lp_LaplacianPrecession_LaplacianPrecession_lap(v___x_386_, v___x_388_, v___y_384_);
return v___x_389_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_GroupTheory_SpecificGroups_Dihedral(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Basic_Real_Basic(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Data_ZMod_Basic(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_LinearAlgebra_Dimension_Constructions(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_LinearAlgebra_FiniteDimensional_Defs(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Tactic(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LaplacianPrecession_LaplacianPrecession_Stencil(uint8_t builtin) {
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
res = initialize_mathlib_Mathlib_GroupTheory_SpecificGroups_Dihedral(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Basic_Real_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Data_ZMod_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_LinearAlgebra_Dimension_Constructions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_LinearAlgebra_FiniteDimensional_Defs(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Tactic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_LaplacianPrecession_LaplacianPrecession_d4Invariants = _init_lp_LaplacianPrecession_LaplacianPrecession_d4Invariants();
lean_mark_persistent(lp_LaplacianPrecession_LaplacianPrecession_d4Invariants);
lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSum = _init_lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSum();
lean_mark_persistent(lp_LaplacianPrecession_LaplacianPrecession_d4ZeroSum);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

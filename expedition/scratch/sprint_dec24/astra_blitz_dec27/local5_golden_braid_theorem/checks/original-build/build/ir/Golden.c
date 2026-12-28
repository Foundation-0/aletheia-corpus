// Lean compiler output
// Module: Golden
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
lean_object* lean_string_length(lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* l_Int_pow(lean_object*, lean_object*);
lean_object* l_Int_gcd(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_golden_Golden_instDecidableEqMat_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_instDecidableEqMat_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_golden_Golden_instDecidableEqMat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_instDecidableEqMat___boxed(lean_object*, lean_object*);
static const lean_string_object lp_golden_Golden_instReprMat_repr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "{ "};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__0 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__0_value;
static const lean_string_object lp_golden_Golden_instReprMat_repr___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__1 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__1_value;
static const lean_ctor_object lp_golden_Golden_instReprMat_repr___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__1_value)}};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__2 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__2_value;
static const lean_ctor_object lp_golden_Golden_instReprMat_repr___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__2_value)}};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__3 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__3_value;
static const lean_string_object lp_golden_Golden_instReprMat_repr___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " := "};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__4 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__4_value;
static const lean_ctor_object lp_golden_Golden_instReprMat_repr___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__4_value)}};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__5 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__5_value;
static const lean_ctor_object lp_golden_Golden_instReprMat_repr___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__3_value),((lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__5_value)}};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__6 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__6_value;
static lean_once_cell_t lp_golden_Golden_instReprMat_repr___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__7;
static const lean_string_object lp_golden_Golden_instReprMat_repr___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " }"};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__8 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__8_value;
static lean_once_cell_t lp_golden_Golden_instReprMat_repr___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__9;
static lean_once_cell_t lp_golden_Golden_instReprMat_repr___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__10;
static const lean_ctor_object lp_golden_Golden_instReprMat_repr___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__0_value)}};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__11 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__11_value;
static const lean_ctor_object lp_golden_Golden_instReprMat_repr___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__8_value)}};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__12 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__12_value;
static const lean_string_object lp_golden_Golden_instReprMat_repr___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "d"};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__13 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__13_value;
static const lean_ctor_object lp_golden_Golden_instReprMat_repr___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__13_value)}};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__14 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__14_value;
static lean_once_cell_t lp_golden_Golden_instReprMat_repr___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__15;
static const lean_string_object lp_golden_Golden_instReprMat_repr___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "c"};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__16 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__16_value;
static const lean_ctor_object lp_golden_Golden_instReprMat_repr___redArg___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__16_value)}};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__17 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__17_value;
static const lean_string_object lp_golden_Golden_instReprMat_repr___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ","};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__18 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__18_value;
static const lean_ctor_object lp_golden_Golden_instReprMat_repr___redArg___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__18_value)}};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__19 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__19_value;
static const lean_string_object lp_golden_Golden_instReprMat_repr___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "b"};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__20 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__20_value;
static const lean_ctor_object lp_golden_Golden_instReprMat_repr___redArg___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__20_value)}};
static const lean_object* lp_golden_Golden_instReprMat_repr___redArg___closed__21 = (const lean_object*)&lp_golden_Golden_instReprMat_repr___redArg___closed__21_value;
LEAN_EXPORT lean_object* lp_golden_Golden_instReprMat_repr___redArg(lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_instReprMat_repr___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_instReprMat_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_instReprMat_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object lp_golden_Golden_instReprMat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_golden_Golden_instReprMat_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_golden_Golden_instReprMat___closed__0 = (const lean_object*)&lp_golden_Golden_instReprMat___closed__0_value;
LEAN_EXPORT const lean_object* lp_golden_Golden_instReprMat = (const lean_object*)&lp_golden_Golden_instReprMat___closed__0_value;
static lean_once_cell_t lp_golden_Golden_id2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_golden_Golden_id2___closed__0;
static lean_once_cell_t lp_golden_Golden_id2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_golden_Golden_id2___closed__1;
LEAN_EXPORT lean_object* lp_golden_Golden_id2;
LEAN_EXPORT lean_object* lp_golden_Golden_diag(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_mul___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_det(lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_det___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_adj(lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_subI(lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_mpow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_mpow___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden___private_Golden_0__Golden_mpow_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden___private_Golden_0__Golden_mpow_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden___private_Golden_0__Golden_mpow_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden___private_Golden_0__Golden_mpow_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_M(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_M___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_alg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_alg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_norm(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_norm___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_golden_Golden_seq___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_golden_Golden_seq___closed__0;
LEAN_EXPORT lean_object* lp_golden_Golden_seq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_seq___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_C(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_C___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_U(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_U___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_golden_Golden_V___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_golden_Golden_V___closed__0;
LEAN_EXPORT lean_object* lp_golden_Golden_V(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_V___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_B(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_B___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_grid(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_grid___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_d2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_d2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_act___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_act(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_sm___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_sm(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_frac___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_frac(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_frac___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_obs___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_obs(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_read___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_read(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_ray___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_ray(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_D(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_D___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_t(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_t___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_loss(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_loss___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_golden_Golden_bronze___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_golden_Golden_bronze___closed__0;
static lean_once_cell_t lp_golden_Golden_bronze___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_golden_Golden_bronze___closed__1;
static lean_once_cell_t lp_golden_Golden_bronze___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_golden_Golden_bronze___closed__2;
static lean_once_cell_t lp_golden_Golden_bronze___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_golden_Golden_bronze___closed__3;
static lean_once_cell_t lp_golden_Golden_bronze___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_golden_Golden_bronze___closed__4;
static lean_once_cell_t lp_golden_Golden_bronze___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_golden_Golden_bronze___closed__5;
LEAN_EXPORT lean_object* lp_golden_Golden_bronze;
LEAN_EXPORT lean_object* lp_golden_Golden_Q(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Q___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_sq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_sq___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Carry_weight(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Carry_weight___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Carry_alt(lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_Carry_alt___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_undo(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_undo___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_signed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_golden_Golden_signed___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_golden_Golden_instDecidableEqMat_decEq(lean_object* v_x_1_, lean_object* v_x_2_){
_start:
{
lean_object* v_a_3_; lean_object* v_b_4_; lean_object* v_c_5_; lean_object* v_d_6_; lean_object* v_a_7_; lean_object* v_b_8_; lean_object* v_c_9_; lean_object* v_d_10_; uint8_t v___x_11_; 
v_a_3_ = lean_ctor_get(v_x_1_, 0);
v_b_4_ = lean_ctor_get(v_x_1_, 1);
v_c_5_ = lean_ctor_get(v_x_1_, 2);
v_d_6_ = lean_ctor_get(v_x_1_, 3);
v_a_7_ = lean_ctor_get(v_x_2_, 0);
v_b_8_ = lean_ctor_get(v_x_2_, 1);
v_c_9_ = lean_ctor_get(v_x_2_, 2);
v_d_10_ = lean_ctor_get(v_x_2_, 3);
v___x_11_ = lean_int_dec_eq(v_a_3_, v_a_7_);
if (v___x_11_ == 0)
{
return v___x_11_;
}
else
{
uint8_t v___x_12_; 
v___x_12_ = lean_int_dec_eq(v_b_4_, v_b_8_);
if (v___x_12_ == 0)
{
return v___x_12_;
}
else
{
uint8_t v___x_13_; 
v___x_13_ = lean_int_dec_eq(v_c_5_, v_c_9_);
if (v___x_13_ == 0)
{
return v___x_13_;
}
else
{
uint8_t v___x_14_; 
v___x_14_ = lean_int_dec_eq(v_d_6_, v_d_10_);
return v___x_14_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_instDecidableEqMat_decEq___boxed(lean_object* v_x_15_, lean_object* v_x_16_){
_start:
{
uint8_t v_res_17_; lean_object* v_r_18_; 
v_res_17_ = lp_golden_Golden_instDecidableEqMat_decEq(v_x_15_, v_x_16_);
lean_dec_ref(v_x_16_);
lean_dec_ref(v_x_15_);
v_r_18_ = lean_box(v_res_17_);
return v_r_18_;
}
}
LEAN_EXPORT uint8_t lp_golden_Golden_instDecidableEqMat(lean_object* v_x_19_, lean_object* v_x_20_){
_start:
{
uint8_t v___x_21_; 
v___x_21_ = lp_golden_Golden_instDecidableEqMat_decEq(v_x_19_, v_x_20_);
return v___x_21_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_instDecidableEqMat___boxed(lean_object* v_x_22_, lean_object* v_x_23_){
_start:
{
uint8_t v_res_24_; lean_object* v_r_25_; 
v_res_24_ = lp_golden_Golden_instDecidableEqMat(v_x_22_, v_x_23_);
lean_dec_ref(v_x_23_);
lean_dec_ref(v_x_22_);
v_r_25_ = lean_box(v_res_24_);
return v_r_25_;
}
}
static lean_object* _init_lp_golden_Golden_instReprMat_repr___redArg___closed__7(void){
_start:
{
lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_39_ = lean_unsigned_to_nat(5u);
v___x_40_ = lean_nat_to_int(v___x_39_);
return v___x_40_;
}
}
static lean_object* _init_lp_golden_Golden_instReprMat_repr___redArg___closed__9(void){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_42_ = ((lean_object*)(lp_golden_Golden_instReprMat_repr___redArg___closed__0));
v___x_43_ = lean_string_length(v___x_42_);
return v___x_43_;
}
}
static lean_object* _init_lp_golden_Golden_instReprMat_repr___redArg___closed__10(void){
_start:
{
lean_object* v___x_44_; lean_object* v___x_45_; 
v___x_44_ = lean_obj_once(&lp_golden_Golden_instReprMat_repr___redArg___closed__9, &lp_golden_Golden_instReprMat_repr___redArg___closed__9_once, _init_lp_golden_Golden_instReprMat_repr___redArg___closed__9);
v___x_45_ = lean_nat_to_int(v___x_44_);
return v___x_45_;
}
}
static lean_object* _init_lp_golden_Golden_instReprMat_repr___redArg___closed__15(void){
_start:
{
lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_53_ = lean_unsigned_to_nat(0u);
v___x_54_ = lean_nat_to_int(v___x_53_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_instReprMat_repr___redArg(lean_object* v_x_64_){
_start:
{
lean_object* v_a_65_; lean_object* v_b_66_; lean_object* v_c_67_; lean_object* v_d_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; uint8_t v___y_73_; lean_object* v___y_74_; lean_object* v___y_75_; uint8_t v___y_87_; lean_object* v___y_88_; lean_object* v___y_89_; lean_object* v___y_90_; lean_object* v___y_91_; uint8_t v___y_109_; lean_object* v___y_110_; lean_object* v___y_111_; lean_object* v___y_112_; lean_object* v___y_113_; lean_object* v___y_131_; lean_object* v___x_151_; lean_object* v___x_152_; uint8_t v___x_153_; 
v_a_65_ = lean_ctor_get(v_x_64_, 0);
v_b_66_ = lean_ctor_get(v_x_64_, 1);
v_c_67_ = lean_ctor_get(v_x_64_, 2);
v_d_68_ = lean_ctor_get(v_x_64_, 3);
v___x_69_ = ((lean_object*)(lp_golden_Golden_instReprMat_repr___redArg___closed__5));
v___x_70_ = ((lean_object*)(lp_golden_Golden_instReprMat_repr___redArg___closed__6));
v___x_71_ = lean_obj_once(&lp_golden_Golden_instReprMat_repr___redArg___closed__7, &lp_golden_Golden_instReprMat_repr___redArg___closed__7_once, _init_lp_golden_Golden_instReprMat_repr___redArg___closed__7);
v___x_151_ = lean_unsigned_to_nat(0u);
v___x_152_ = lean_obj_once(&lp_golden_Golden_instReprMat_repr___redArg___closed__15, &lp_golden_Golden_instReprMat_repr___redArg___closed__15_once, _init_lp_golden_Golden_instReprMat_repr___redArg___closed__15);
v___x_153_ = lean_int_dec_lt(v_a_65_, v___x_152_);
if (v___x_153_ == 0)
{
lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_154_ = l_Int_repr(v_a_65_);
v___x_155_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_155_, 0, v___x_154_);
v___y_131_ = v___x_155_;
goto v___jp_130_;
}
else
{
lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_156_ = l_Int_repr(v_a_65_);
v___x_157_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_157_, 0, v___x_156_);
v___x_158_ = l_Repr_addAppParen(v___x_157_, v___x_151_);
v___y_131_ = v___x_158_;
goto v___jp_130_;
}
v___jp_72_:
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; lean_object* v___x_85_; 
v___x_76_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_76_, 0, v___x_71_);
lean_ctor_set(v___x_76_, 1, v___y_75_);
v___x_77_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_77_, 0, v___x_76_);
lean_ctor_set_uint8(v___x_77_, sizeof(void*)*1, v___y_73_);
v___x_78_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_78_, 0, v___y_74_);
lean_ctor_set(v___x_78_, 1, v___x_77_);
v___x_79_ = lean_obj_once(&lp_golden_Golden_instReprMat_repr___redArg___closed__10, &lp_golden_Golden_instReprMat_repr___redArg___closed__10_once, _init_lp_golden_Golden_instReprMat_repr___redArg___closed__10);
v___x_80_ = ((lean_object*)(lp_golden_Golden_instReprMat_repr___redArg___closed__11));
v___x_81_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_81_, 0, v___x_80_);
lean_ctor_set(v___x_81_, 1, v___x_78_);
v___x_82_ = ((lean_object*)(lp_golden_Golden_instReprMat_repr___redArg___closed__12));
v___x_83_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_83_, 0, v___x_81_);
lean_ctor_set(v___x_83_, 1, v___x_82_);
v___x_84_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_84_, 0, v___x_79_);
lean_ctor_set(v___x_84_, 1, v___x_83_);
v___x_85_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_85_, 0, v___x_84_);
lean_ctor_set_uint8(v___x_85_, sizeof(void*)*1, v___y_73_);
return v___x_85_;
}
v___jp_86_:
{
lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_92_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_92_, 0, v___x_71_);
lean_ctor_set(v___x_92_, 1, v___y_91_);
v___x_93_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_93_, 0, v___x_92_);
lean_ctor_set_uint8(v___x_93_, sizeof(void*)*1, v___y_87_);
v___x_94_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_94_, 0, v___y_88_);
lean_ctor_set(v___x_94_, 1, v___x_93_);
lean_inc(v___y_89_);
v___x_95_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_95_, 0, v___x_94_);
lean_ctor_set(v___x_95_, 1, v___y_89_);
lean_inc(v___y_90_);
v___x_96_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_96_, 0, v___x_95_);
lean_ctor_set(v___x_96_, 1, v___y_90_);
v___x_97_ = ((lean_object*)(lp_golden_Golden_instReprMat_repr___redArg___closed__14));
v___x_98_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_98_, 0, v___x_96_);
lean_ctor_set(v___x_98_, 1, v___x_97_);
v___x_99_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_99_, 0, v___x_98_);
lean_ctor_set(v___x_99_, 1, v___x_69_);
v___x_100_ = lean_unsigned_to_nat(0u);
v___x_101_ = lean_obj_once(&lp_golden_Golden_instReprMat_repr___redArg___closed__15, &lp_golden_Golden_instReprMat_repr___redArg___closed__15_once, _init_lp_golden_Golden_instReprMat_repr___redArg___closed__15);
v___x_102_ = lean_int_dec_lt(v_d_68_, v___x_101_);
if (v___x_102_ == 0)
{
lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_103_ = l_Int_repr(v_d_68_);
v___x_104_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_104_, 0, v___x_103_);
v___y_73_ = v___y_87_;
v___y_74_ = v___x_99_;
v___y_75_ = v___x_104_;
goto v___jp_72_;
}
else
{
lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; 
v___x_105_ = l_Int_repr(v_d_68_);
v___x_106_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_106_, 0, v___x_105_);
v___x_107_ = l_Repr_addAppParen(v___x_106_, v___x_100_);
v___y_73_ = v___y_87_;
v___y_74_ = v___x_99_;
v___y_75_ = v___x_107_;
goto v___jp_72_;
}
}
v___jp_108_:
{
lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; uint8_t v___x_124_; 
v___x_114_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_114_, 0, v___x_71_);
lean_ctor_set(v___x_114_, 1, v___y_113_);
v___x_115_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_115_, 0, v___x_114_);
lean_ctor_set_uint8(v___x_115_, sizeof(void*)*1, v___y_109_);
v___x_116_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_116_, 0, v___y_110_);
lean_ctor_set(v___x_116_, 1, v___x_115_);
lean_inc(v___y_111_);
v___x_117_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_117_, 0, v___x_116_);
lean_ctor_set(v___x_117_, 1, v___y_111_);
lean_inc(v___y_112_);
v___x_118_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_118_, 0, v___x_117_);
lean_ctor_set(v___x_118_, 1, v___y_112_);
v___x_119_ = ((lean_object*)(lp_golden_Golden_instReprMat_repr___redArg___closed__17));
v___x_120_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_120_, 0, v___x_118_);
lean_ctor_set(v___x_120_, 1, v___x_119_);
v___x_121_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_121_, 0, v___x_120_);
lean_ctor_set(v___x_121_, 1, v___x_69_);
v___x_122_ = lean_unsigned_to_nat(0u);
v___x_123_ = lean_obj_once(&lp_golden_Golden_instReprMat_repr___redArg___closed__15, &lp_golden_Golden_instReprMat_repr___redArg___closed__15_once, _init_lp_golden_Golden_instReprMat_repr___redArg___closed__15);
v___x_124_ = lean_int_dec_lt(v_c_67_, v___x_123_);
if (v___x_124_ == 0)
{
lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_125_ = l_Int_repr(v_c_67_);
v___x_126_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_126_, 0, v___x_125_);
v___y_87_ = v___y_109_;
v___y_88_ = v___x_121_;
v___y_89_ = v___y_111_;
v___y_90_ = v___y_112_;
v___y_91_ = v___x_126_;
goto v___jp_86_;
}
else
{
lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_127_ = l_Int_repr(v_c_67_);
v___x_128_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_128_, 0, v___x_127_);
v___x_129_ = l_Repr_addAppParen(v___x_128_, v___x_122_);
v___y_87_ = v___y_109_;
v___y_88_ = v___x_121_;
v___y_89_ = v___y_111_;
v___y_90_ = v___y_112_;
v___y_91_ = v___x_129_;
goto v___jp_86_;
}
}
v___jp_130_:
{
lean_object* v___x_132_; uint8_t v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; uint8_t v___x_145_; 
v___x_132_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_132_, 0, v___x_71_);
lean_ctor_set(v___x_132_, 1, v___y_131_);
v___x_133_ = 0;
v___x_134_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_134_, 0, v___x_132_);
lean_ctor_set_uint8(v___x_134_, sizeof(void*)*1, v___x_133_);
v___x_135_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_135_, 0, v___x_70_);
lean_ctor_set(v___x_135_, 1, v___x_134_);
v___x_136_ = ((lean_object*)(lp_golden_Golden_instReprMat_repr___redArg___closed__19));
v___x_137_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_137_, 0, v___x_135_);
lean_ctor_set(v___x_137_, 1, v___x_136_);
v___x_138_ = lean_box(1);
v___x_139_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_139_, 0, v___x_137_);
lean_ctor_set(v___x_139_, 1, v___x_138_);
v___x_140_ = ((lean_object*)(lp_golden_Golden_instReprMat_repr___redArg___closed__21));
v___x_141_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_141_, 0, v___x_139_);
lean_ctor_set(v___x_141_, 1, v___x_140_);
v___x_142_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_142_, 0, v___x_141_);
lean_ctor_set(v___x_142_, 1, v___x_69_);
v___x_143_ = lean_unsigned_to_nat(0u);
v___x_144_ = lean_obj_once(&lp_golden_Golden_instReprMat_repr___redArg___closed__15, &lp_golden_Golden_instReprMat_repr___redArg___closed__15_once, _init_lp_golden_Golden_instReprMat_repr___redArg___closed__15);
v___x_145_ = lean_int_dec_lt(v_b_66_, v___x_144_);
if (v___x_145_ == 0)
{
lean_object* v___x_146_; lean_object* v___x_147_; 
v___x_146_ = l_Int_repr(v_b_66_);
v___x_147_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_147_, 0, v___x_146_);
v___y_109_ = v___x_133_;
v___y_110_ = v___x_142_;
v___y_111_ = v___x_136_;
v___y_112_ = v___x_138_;
v___y_113_ = v___x_147_;
goto v___jp_108_;
}
else
{
lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_148_ = l_Int_repr(v_b_66_);
v___x_149_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_149_, 0, v___x_148_);
v___x_150_ = l_Repr_addAppParen(v___x_149_, v___x_143_);
v___y_109_ = v___x_133_;
v___y_110_ = v___x_142_;
v___y_111_ = v___x_136_;
v___y_112_ = v___x_138_;
v___y_113_ = v___x_150_;
goto v___jp_108_;
}
}
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_instReprMat_repr___redArg___boxed(lean_object* v_x_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = lp_golden_Golden_instReprMat_repr___redArg(v_x_159_);
lean_dec_ref(v_x_159_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_instReprMat_repr(lean_object* v_x_161_, lean_object* v_prec_162_){
_start:
{
lean_object* v___x_163_; 
v___x_163_ = lp_golden_Golden_instReprMat_repr___redArg(v_x_161_);
return v___x_163_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_instReprMat_repr___boxed(lean_object* v_x_164_, lean_object* v_prec_165_){
_start:
{
lean_object* v_res_166_; 
v_res_166_ = lp_golden_Golden_instReprMat_repr(v_x_164_, v_prec_165_);
lean_dec(v_prec_165_);
lean_dec_ref(v_x_164_);
return v_res_166_;
}
}
static lean_object* _init_lp_golden_Golden_id2___closed__0(void){
_start:
{
lean_object* v___x_169_; lean_object* v___x_170_; 
v___x_169_ = lean_unsigned_to_nat(1u);
v___x_170_ = lean_nat_to_int(v___x_169_);
return v___x_170_;
}
}
static lean_object* _init_lp_golden_Golden_id2___closed__1(void){
_start:
{
lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; 
v___x_171_ = lean_obj_once(&lp_golden_Golden_instReprMat_repr___redArg___closed__15, &lp_golden_Golden_instReprMat_repr___redArg___closed__15_once, _init_lp_golden_Golden_instReprMat_repr___redArg___closed__15);
v___x_172_ = lean_obj_once(&lp_golden_Golden_id2___closed__0, &lp_golden_Golden_id2___closed__0_once, _init_lp_golden_Golden_id2___closed__0);
v___x_173_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_173_, 0, v___x_172_);
lean_ctor_set(v___x_173_, 1, v___x_171_);
lean_ctor_set(v___x_173_, 2, v___x_171_);
lean_ctor_set(v___x_173_, 3, v___x_172_);
return v___x_173_;
}
}
static lean_object* _init_lp_golden_Golden_id2(void){
_start:
{
lean_object* v___x_174_; 
v___x_174_ = lean_obj_once(&lp_golden_Golden_id2___closed__1, &lp_golden_Golden_id2___closed__1_once, _init_lp_golden_Golden_id2___closed__1);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_diag(lean_object* v_x_175_, lean_object* v_y_176_){
_start:
{
lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_177_ = lean_obj_once(&lp_golden_Golden_instReprMat_repr___redArg___closed__15, &lp_golden_Golden_instReprMat_repr___redArg___closed__15_once, _init_lp_golden_Golden_instReprMat_repr___redArg___closed__15);
v___x_178_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_178_, 0, v_x_175_);
lean_ctor_set(v___x_178_, 1, v___x_177_);
lean_ctor_set(v___x_178_, 2, v___x_177_);
lean_ctor_set(v___x_178_, 3, v_y_176_);
return v___x_178_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_mul(lean_object* v_A_179_, lean_object* v_B_180_){
_start:
{
lean_object* v_a_181_; lean_object* v_b_182_; lean_object* v_c_183_; lean_object* v_d_184_; lean_object* v_a_185_; lean_object* v_b_186_; lean_object* v_c_187_; lean_object* v_d_188_; lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_207_; 
v_a_181_ = lean_ctor_get(v_A_179_, 0);
v_b_182_ = lean_ctor_get(v_A_179_, 1);
v_c_183_ = lean_ctor_get(v_A_179_, 2);
v_d_184_ = lean_ctor_get(v_A_179_, 3);
v_a_185_ = lean_ctor_get(v_B_180_, 0);
v_b_186_ = lean_ctor_get(v_B_180_, 1);
v_c_187_ = lean_ctor_get(v_B_180_, 2);
v_d_188_ = lean_ctor_get(v_B_180_, 3);
v_isSharedCheck_207_ = !lean_is_exclusive(v_B_180_);
if (v_isSharedCheck_207_ == 0)
{
v___x_190_ = v_B_180_;
v_isShared_191_ = v_isSharedCheck_207_;
goto v_resetjp_189_;
}
else
{
lean_inc(v_d_188_);
lean_inc(v_c_187_);
lean_inc(v_b_186_);
lean_inc(v_a_185_);
lean_dec(v_B_180_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_207_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; lean_object* v___x_203_; lean_object* v___x_205_; 
v___x_192_ = lean_int_mul(v_a_181_, v_a_185_);
v___x_193_ = lean_int_mul(v_b_182_, v_c_187_);
v___x_194_ = lean_int_add(v___x_192_, v___x_193_);
lean_dec(v___x_193_);
lean_dec(v___x_192_);
v___x_195_ = lean_int_mul(v_a_181_, v_b_186_);
v___x_196_ = lean_int_mul(v_b_182_, v_d_188_);
v___x_197_ = lean_int_add(v___x_195_, v___x_196_);
lean_dec(v___x_196_);
lean_dec(v___x_195_);
v___x_198_ = lean_int_mul(v_c_183_, v_a_185_);
lean_dec(v_a_185_);
v___x_199_ = lean_int_mul(v_d_184_, v_c_187_);
lean_dec(v_c_187_);
v___x_200_ = lean_int_add(v___x_198_, v___x_199_);
lean_dec(v___x_199_);
lean_dec(v___x_198_);
v___x_201_ = lean_int_mul(v_c_183_, v_b_186_);
lean_dec(v_b_186_);
v___x_202_ = lean_int_mul(v_d_184_, v_d_188_);
lean_dec(v_d_188_);
v___x_203_ = lean_int_add(v___x_201_, v___x_202_);
lean_dec(v___x_202_);
lean_dec(v___x_201_);
if (v_isShared_191_ == 0)
{
lean_ctor_set(v___x_190_, 3, v___x_203_);
lean_ctor_set(v___x_190_, 2, v___x_200_);
lean_ctor_set(v___x_190_, 1, v___x_197_);
lean_ctor_set(v___x_190_, 0, v___x_194_);
v___x_205_ = v___x_190_;
goto v_reusejp_204_;
}
else
{
lean_object* v_reuseFailAlloc_206_; 
v_reuseFailAlloc_206_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_206_, 0, v___x_194_);
lean_ctor_set(v_reuseFailAlloc_206_, 1, v___x_197_);
lean_ctor_set(v_reuseFailAlloc_206_, 2, v___x_200_);
lean_ctor_set(v_reuseFailAlloc_206_, 3, v___x_203_);
v___x_205_ = v_reuseFailAlloc_206_;
goto v_reusejp_204_;
}
v_reusejp_204_:
{
return v___x_205_;
}
}
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_mul___boxed(lean_object* v_A_208_, lean_object* v_B_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = lp_golden_Golden_mul(v_A_208_, v_B_209_);
lean_dec_ref(v_A_208_);
return v_res_210_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_det(lean_object* v_A_211_){
_start:
{
lean_object* v_a_212_; lean_object* v_b_213_; lean_object* v_c_214_; lean_object* v_d_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; 
v_a_212_ = lean_ctor_get(v_A_211_, 0);
v_b_213_ = lean_ctor_get(v_A_211_, 1);
v_c_214_ = lean_ctor_get(v_A_211_, 2);
v_d_215_ = lean_ctor_get(v_A_211_, 3);
v___x_216_ = lean_int_mul(v_a_212_, v_d_215_);
v___x_217_ = lean_int_mul(v_b_213_, v_c_214_);
v___x_218_ = lean_int_sub(v___x_216_, v___x_217_);
lean_dec(v___x_217_);
lean_dec(v___x_216_);
return v___x_218_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_det___boxed(lean_object* v_A_219_){
_start:
{
lean_object* v_res_220_; 
v_res_220_ = lp_golden_Golden_det(v_A_219_);
lean_dec_ref(v_A_219_);
return v_res_220_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_adj(lean_object* v_A_221_){
_start:
{
lean_object* v_a_222_; lean_object* v_b_223_; lean_object* v_c_224_; lean_object* v_d_225_; lean_object* v___x_227_; uint8_t v_isShared_228_; uint8_t v_isSharedCheck_234_; 
v_a_222_ = lean_ctor_get(v_A_221_, 0);
v_b_223_ = lean_ctor_get(v_A_221_, 1);
v_c_224_ = lean_ctor_get(v_A_221_, 2);
v_d_225_ = lean_ctor_get(v_A_221_, 3);
v_isSharedCheck_234_ = !lean_is_exclusive(v_A_221_);
if (v_isSharedCheck_234_ == 0)
{
v___x_227_ = v_A_221_;
v_isShared_228_ = v_isSharedCheck_234_;
goto v_resetjp_226_;
}
else
{
lean_inc(v_d_225_);
lean_inc(v_c_224_);
lean_inc(v_b_223_);
lean_inc(v_a_222_);
lean_dec(v_A_221_);
v___x_227_ = lean_box(0);
v_isShared_228_ = v_isSharedCheck_234_;
goto v_resetjp_226_;
}
v_resetjp_226_:
{
lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_232_; 
v___x_229_ = lean_int_neg(v_b_223_);
lean_dec(v_b_223_);
v___x_230_ = lean_int_neg(v_c_224_);
lean_dec(v_c_224_);
if (v_isShared_228_ == 0)
{
lean_ctor_set(v___x_227_, 3, v_a_222_);
lean_ctor_set(v___x_227_, 2, v___x_230_);
lean_ctor_set(v___x_227_, 1, v___x_229_);
lean_ctor_set(v___x_227_, 0, v_d_225_);
v___x_232_ = v___x_227_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v_d_225_);
lean_ctor_set(v_reuseFailAlloc_233_, 1, v___x_229_);
lean_ctor_set(v_reuseFailAlloc_233_, 2, v___x_230_);
lean_ctor_set(v_reuseFailAlloc_233_, 3, v_a_222_);
v___x_232_ = v_reuseFailAlloc_233_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
return v___x_232_;
}
}
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_subI(lean_object* v_A_235_){
_start:
{
lean_object* v_a_236_; lean_object* v_b_237_; lean_object* v_c_238_; lean_object* v_d_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_249_; 
v_a_236_ = lean_ctor_get(v_A_235_, 0);
v_b_237_ = lean_ctor_get(v_A_235_, 1);
v_c_238_ = lean_ctor_get(v_A_235_, 2);
v_d_239_ = lean_ctor_get(v_A_235_, 3);
v_isSharedCheck_249_ = !lean_is_exclusive(v_A_235_);
if (v_isSharedCheck_249_ == 0)
{
v___x_241_ = v_A_235_;
v_isShared_242_ = v_isSharedCheck_249_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_d_239_);
lean_inc(v_c_238_);
lean_inc(v_b_237_);
lean_inc(v_a_236_);
lean_dec(v_A_235_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_249_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_247_; 
v___x_243_ = lean_obj_once(&lp_golden_Golden_id2___closed__0, &lp_golden_Golden_id2___closed__0_once, _init_lp_golden_Golden_id2___closed__0);
v___x_244_ = lean_int_sub(v_a_236_, v___x_243_);
lean_dec(v_a_236_);
v___x_245_ = lean_int_sub(v_d_239_, v___x_243_);
lean_dec(v_d_239_);
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 3, v___x_245_);
lean_ctor_set(v___x_241_, 0, v___x_244_);
v___x_247_ = v___x_241_;
goto v_reusejp_246_;
}
else
{
lean_object* v_reuseFailAlloc_248_; 
v_reuseFailAlloc_248_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_248_, 0, v___x_244_);
lean_ctor_set(v_reuseFailAlloc_248_, 1, v_b_237_);
lean_ctor_set(v_reuseFailAlloc_248_, 2, v_c_238_);
lean_ctor_set(v_reuseFailAlloc_248_, 3, v___x_245_);
v___x_247_ = v_reuseFailAlloc_248_;
goto v_reusejp_246_;
}
v_reusejp_246_:
{
return v___x_247_;
}
}
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_mpow(lean_object* v_M_250_, lean_object* v_x_251_){
_start:
{
lean_object* v_zero_252_; uint8_t v_isZero_253_; 
v_zero_252_ = lean_unsigned_to_nat(0u);
v_isZero_253_ = lean_nat_dec_eq(v_x_251_, v_zero_252_);
if (v_isZero_253_ == 1)
{
lean_object* v___x_254_; 
v___x_254_ = lp_golden_Golden_id2;
return v___x_254_;
}
else
{
lean_object* v_one_255_; lean_object* v_n_256_; lean_object* v___x_257_; lean_object* v___x_258_; 
v_one_255_ = lean_unsigned_to_nat(1u);
v_n_256_ = lean_nat_sub(v_x_251_, v_one_255_);
v___x_257_ = lp_golden_Golden_mpow(v_M_250_, v_n_256_);
lean_dec(v_n_256_);
v___x_258_ = lp_golden_Golden_mul(v_M_250_, v___x_257_);
return v___x_258_;
}
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_mpow___boxed(lean_object* v_M_259_, lean_object* v_x_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = lp_golden_Golden_mpow(v_M_259_, v_x_260_);
lean_dec(v_x_260_);
lean_dec_ref(v_M_259_);
return v_res_261_;
}
}
LEAN_EXPORT lean_object* lp_golden___private_Golden_0__Golden_mpow_match__1_splitter___redArg(lean_object* v_x_262_, lean_object* v_h__1_263_, lean_object* v_h__2_264_){
_start:
{
lean_object* v_zero_265_; uint8_t v_isZero_266_; 
v_zero_265_ = lean_unsigned_to_nat(0u);
v_isZero_266_ = lean_nat_dec_eq(v_x_262_, v_zero_265_);
if (v_isZero_266_ == 1)
{
lean_object* v___x_267_; lean_object* v___x_268_; 
lean_dec(v_h__2_264_);
v___x_267_ = lean_box(0);
v___x_268_ = lean_apply_1(v_h__1_263_, v___x_267_);
return v___x_268_;
}
else
{
lean_object* v_one_269_; lean_object* v_n_270_; lean_object* v___x_271_; 
lean_dec(v_h__1_263_);
v_one_269_ = lean_unsigned_to_nat(1u);
v_n_270_ = lean_nat_sub(v_x_262_, v_one_269_);
v___x_271_ = lean_apply_1(v_h__2_264_, v_n_270_);
return v___x_271_;
}
}
}
LEAN_EXPORT lean_object* lp_golden___private_Golden_0__Golden_mpow_match__1_splitter___redArg___boxed(lean_object* v_x_272_, lean_object* v_h__1_273_, lean_object* v_h__2_274_){
_start:
{
lean_object* v_res_275_; 
v_res_275_ = lp_golden___private_Golden_0__Golden_mpow_match__1_splitter___redArg(v_x_272_, v_h__1_273_, v_h__2_274_);
lean_dec(v_x_272_);
return v_res_275_;
}
}
LEAN_EXPORT lean_object* lp_golden___private_Golden_0__Golden_mpow_match__1_splitter(lean_object* v_motive_276_, lean_object* v_x_277_, lean_object* v_h__1_278_, lean_object* v_h__2_279_){
_start:
{
lean_object* v_zero_280_; uint8_t v_isZero_281_; 
v_zero_280_ = lean_unsigned_to_nat(0u);
v_isZero_281_ = lean_nat_dec_eq(v_x_277_, v_zero_280_);
if (v_isZero_281_ == 1)
{
lean_object* v___x_282_; lean_object* v___x_283_; 
lean_dec(v_h__2_279_);
v___x_282_ = lean_box(0);
v___x_283_ = lean_apply_1(v_h__1_278_, v___x_282_);
return v___x_283_;
}
else
{
lean_object* v_one_284_; lean_object* v_n_285_; lean_object* v___x_286_; 
lean_dec(v_h__1_278_);
v_one_284_ = lean_unsigned_to_nat(1u);
v_n_285_ = lean_nat_sub(v_x_277_, v_one_284_);
v___x_286_ = lean_apply_1(v_h__2_279_, v_n_285_);
return v___x_286_;
}
}
}
LEAN_EXPORT lean_object* lp_golden___private_Golden_0__Golden_mpow_match__1_splitter___boxed(lean_object* v_motive_287_, lean_object* v_x_288_, lean_object* v_h__1_289_, lean_object* v_h__2_290_){
_start:
{
lean_object* v_res_291_; 
v_res_291_ = lp_golden___private_Golden_0__Golden_mpow_match__1_splitter(v_motive_287_, v_x_288_, v_h__1_289_, v_h__2_290_);
lean_dec(v_x_288_);
return v_res_291_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_M(lean_object* v_m_292_, lean_object* v_e_293_){
_start:
{
lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_294_ = lean_int_neg(v_e_293_);
v___x_295_ = lean_obj_once(&lp_golden_Golden_id2___closed__0, &lp_golden_Golden_id2___closed__0_once, _init_lp_golden_Golden_id2___closed__0);
v___x_296_ = lean_obj_once(&lp_golden_Golden_instReprMat_repr___redArg___closed__15, &lp_golden_Golden_instReprMat_repr___redArg___closed__15_once, _init_lp_golden_Golden_instReprMat_repr___redArg___closed__15);
v___x_297_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_297_, 0, v_m_292_);
lean_ctor_set(v___x_297_, 1, v___x_294_);
lean_ctor_set(v___x_297_, 2, v___x_295_);
lean_ctor_set(v___x_297_, 3, v___x_296_);
return v___x_297_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_M___boxed(lean_object* v_m_298_, lean_object* v_e_299_){
_start:
{
lean_object* v_res_300_; 
v_res_300_ = lp_golden_Golden_M(v_m_298_, v_e_299_);
lean_dec(v_e_299_);
return v_res_300_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_alg(lean_object* v_m_301_, lean_object* v_e_302_, lean_object* v_c_303_, lean_object* v_u_304_){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; 
v___x_305_ = lean_int_mul(v_m_301_, v_u_304_);
v___x_306_ = lean_int_add(v_c_303_, v___x_305_);
lean_dec(v___x_305_);
v___x_307_ = lean_int_neg(v_e_302_);
v___x_308_ = lean_int_mul(v___x_307_, v_u_304_);
lean_dec(v___x_307_);
v___x_309_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_309_, 0, v___x_306_);
lean_ctor_set(v___x_309_, 1, v___x_308_);
lean_ctor_set(v___x_309_, 2, v_u_304_);
lean_ctor_set(v___x_309_, 3, v_c_303_);
return v___x_309_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_alg___boxed(lean_object* v_m_310_, lean_object* v_e_311_, lean_object* v_c_312_, lean_object* v_u_313_){
_start:
{
lean_object* v_res_314_; 
v_res_314_ = lp_golden_Golden_alg(v_m_310_, v_e_311_, v_c_312_, v_u_313_);
lean_dec(v_e_311_);
lean_dec(v_m_310_);
return v_res_314_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_norm(lean_object* v_m_315_, lean_object* v_e_316_, lean_object* v_c_317_, lean_object* v_u_318_){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; 
v___x_319_ = lean_int_mul(v_c_317_, v_c_317_);
v___x_320_ = lean_int_mul(v_m_315_, v_c_317_);
v___x_321_ = lean_int_mul(v___x_320_, v_u_318_);
lean_dec(v___x_320_);
v___x_322_ = lean_int_add(v___x_319_, v___x_321_);
lean_dec(v___x_321_);
lean_dec(v___x_319_);
v___x_323_ = lean_int_mul(v_e_316_, v_u_318_);
v___x_324_ = lean_int_mul(v___x_323_, v_u_318_);
lean_dec(v___x_323_);
v___x_325_ = lean_int_add(v___x_322_, v___x_324_);
lean_dec(v___x_324_);
lean_dec(v___x_322_);
return v___x_325_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_norm___boxed(lean_object* v_m_326_, lean_object* v_e_327_, lean_object* v_c_328_, lean_object* v_u_329_){
_start:
{
lean_object* v_res_330_; 
v_res_330_ = lp_golden_Golden_norm(v_m_326_, v_e_327_, v_c_328_, v_u_329_);
lean_dec(v_u_329_);
lean_dec(v_c_328_);
lean_dec(v_e_327_);
lean_dec(v_m_326_);
return v_res_330_;
}
}
static lean_object* _init_lp_golden_Golden_seq___closed__0(void){
_start:
{
lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_331_ = lean_obj_once(&lp_golden_Golden_instReprMat_repr___redArg___closed__15, &lp_golden_Golden_instReprMat_repr___redArg___closed__15_once, _init_lp_golden_Golden_instReprMat_repr___redArg___closed__15);
v___x_332_ = lean_obj_once(&lp_golden_Golden_id2___closed__0, &lp_golden_Golden_id2___closed__0_once, _init_lp_golden_Golden_id2___closed__0);
v___x_333_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_333_, 0, v___x_332_);
lean_ctor_set(v___x_333_, 1, v___x_331_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_seq(lean_object* v_m_334_, lean_object* v_e_335_, lean_object* v_x_336_){
_start:
{
lean_object* v_zero_337_; uint8_t v_isZero_338_; 
v_zero_337_ = lean_unsigned_to_nat(0u);
v_isZero_338_ = lean_nat_dec_eq(v_x_336_, v_zero_337_);
if (v_isZero_338_ == 1)
{
lean_object* v___x_339_; 
v___x_339_ = lean_obj_once(&lp_golden_Golden_seq___closed__0, &lp_golden_Golden_seq___closed__0_once, _init_lp_golden_Golden_seq___closed__0);
return v___x_339_;
}
else
{
lean_object* v_one_340_; lean_object* v_n_341_; lean_object* v_z_342_; lean_object* v_fst_343_; lean_object* v_snd_344_; lean_object* v___x_346_; uint8_t v_isShared_347_; uint8_t v_isSharedCheck_355_; 
v_one_340_ = lean_unsigned_to_nat(1u);
v_n_341_ = lean_nat_sub(v_x_336_, v_one_340_);
v_z_342_ = lp_golden_Golden_seq(v_m_334_, v_e_335_, v_n_341_);
lean_dec(v_n_341_);
v_fst_343_ = lean_ctor_get(v_z_342_, 0);
v_snd_344_ = lean_ctor_get(v_z_342_, 1);
v_isSharedCheck_355_ = !lean_is_exclusive(v_z_342_);
if (v_isSharedCheck_355_ == 0)
{
v___x_346_ = v_z_342_;
v_isShared_347_ = v_isSharedCheck_355_;
goto v_resetjp_345_;
}
else
{
lean_inc(v_snd_344_);
lean_inc(v_fst_343_);
lean_dec(v_z_342_);
v___x_346_ = lean_box(0);
v_isShared_347_ = v_isSharedCheck_355_;
goto v_resetjp_345_;
}
v_resetjp_345_:
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_353_; 
v___x_348_ = lean_int_neg(v_e_335_);
v___x_349_ = lean_int_mul(v___x_348_, v_snd_344_);
lean_dec(v___x_348_);
v___x_350_ = lean_int_mul(v_m_334_, v_snd_344_);
lean_dec(v_snd_344_);
v___x_351_ = lean_int_add(v_fst_343_, v___x_350_);
lean_dec(v___x_350_);
lean_dec(v_fst_343_);
if (v_isShared_347_ == 0)
{
lean_ctor_set(v___x_346_, 1, v___x_351_);
lean_ctor_set(v___x_346_, 0, v___x_349_);
v___x_353_ = v___x_346_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v___x_349_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v___x_351_);
v___x_353_ = v_reuseFailAlloc_354_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
return v___x_353_;
}
}
}
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_seq___boxed(lean_object* v_m_356_, lean_object* v_e_357_, lean_object* v_x_358_){
_start:
{
lean_object* v_res_359_; 
v_res_359_ = lp_golden_Golden_seq(v_m_356_, v_e_357_, v_x_358_);
lean_dec(v_x_358_);
lean_dec(v_e_357_);
lean_dec(v_m_356_);
return v_res_359_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_C(lean_object* v_m_360_, lean_object* v_e_361_, lean_object* v_n_362_){
_start:
{
lean_object* v___x_363_; lean_object* v_fst_364_; 
v___x_363_ = lp_golden_Golden_seq(v_m_360_, v_e_361_, v_n_362_);
v_fst_364_ = lean_ctor_get(v___x_363_, 0);
lean_inc(v_fst_364_);
lean_dec_ref(v___x_363_);
return v_fst_364_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_C___boxed(lean_object* v_m_365_, lean_object* v_e_366_, lean_object* v_n_367_){
_start:
{
lean_object* v_res_368_; 
v_res_368_ = lp_golden_Golden_C(v_m_365_, v_e_366_, v_n_367_);
lean_dec(v_n_367_);
lean_dec(v_e_366_);
lean_dec(v_m_365_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_U(lean_object* v_m_369_, lean_object* v_e_370_, lean_object* v_n_371_){
_start:
{
lean_object* v___x_372_; lean_object* v_snd_373_; 
v___x_372_ = lp_golden_Golden_seq(v_m_369_, v_e_370_, v_n_371_);
v_snd_373_ = lean_ctor_get(v___x_372_, 1);
lean_inc(v_snd_373_);
lean_dec_ref(v___x_372_);
return v_snd_373_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_U___boxed(lean_object* v_m_374_, lean_object* v_e_375_, lean_object* v_n_376_){
_start:
{
lean_object* v_res_377_; 
v_res_377_ = lp_golden_Golden_U(v_m_374_, v_e_375_, v_n_376_);
lean_dec(v_n_376_);
lean_dec(v_e_375_);
lean_dec(v_m_374_);
return v_res_377_;
}
}
static lean_object* _init_lp_golden_Golden_V___closed__0(void){
_start:
{
lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_378_ = lean_unsigned_to_nat(2u);
v___x_379_ = lean_nat_to_int(v___x_378_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_V(lean_object* v_m_380_, lean_object* v_e_381_, lean_object* v_n_382_){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_383_ = lean_obj_once(&lp_golden_Golden_V___closed__0, &lp_golden_Golden_V___closed__0_once, _init_lp_golden_Golden_V___closed__0);
v___x_384_ = lp_golden_Golden_C(v_m_380_, v_e_381_, v_n_382_);
v___x_385_ = lean_int_mul(v___x_383_, v___x_384_);
lean_dec(v___x_384_);
v___x_386_ = lp_golden_Golden_U(v_m_380_, v_e_381_, v_n_382_);
v___x_387_ = lean_int_mul(v_m_380_, v___x_386_);
lean_dec(v___x_386_);
v___x_388_ = lean_int_add(v___x_385_, v___x_387_);
lean_dec(v___x_387_);
lean_dec(v___x_385_);
return v___x_388_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_V___boxed(lean_object* v_m_389_, lean_object* v_e_390_, lean_object* v_n_391_){
_start:
{
lean_object* v_res_392_; 
v_res_392_ = lp_golden_Golden_V(v_m_389_, v_e_390_, v_n_391_);
lean_dec(v_n_391_);
lean_dec(v_e_390_);
lean_dec(v_m_389_);
return v_res_392_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_B(lean_object* v_m_393_, lean_object* v_e_394_, lean_object* v_n_395_){
_start:
{
lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; 
v___x_396_ = lp_golden_Golden_M(v_m_393_, v_e_394_);
v___x_397_ = lp_golden_Golden_mpow(v___x_396_, v_n_395_);
lean_dec_ref(v___x_396_);
v___x_398_ = lp_golden_Golden_subI(v___x_397_);
return v___x_398_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_B___boxed(lean_object* v_m_399_, lean_object* v_e_400_, lean_object* v_n_401_){
_start:
{
lean_object* v_res_402_; 
v_res_402_ = lp_golden_Golden_B(v_m_399_, v_e_400_, v_n_401_);
lean_dec(v_n_401_);
lean_dec(v_e_400_);
return v_res_402_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_grid(lean_object* v_m_403_, lean_object* v_e_404_, lean_object* v_n_405_){
_start:
{
lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; 
v___x_406_ = lp_golden_Golden_C(v_m_403_, v_e_404_, v_n_405_);
v___x_407_ = lean_obj_once(&lp_golden_Golden_id2___closed__0, &lp_golden_Golden_id2___closed__0_once, _init_lp_golden_Golden_id2___closed__0);
v___x_408_ = lean_int_sub(v___x_406_, v___x_407_);
lean_dec(v___x_406_);
v___x_409_ = lp_golden_Golden_U(v_m_403_, v_e_404_, v_n_405_);
v___x_410_ = l_Int_gcd(v___x_408_, v___x_409_);
lean_dec(v___x_409_);
lean_dec(v___x_408_);
return v___x_410_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_grid___boxed(lean_object* v_m_411_, lean_object* v_e_412_, lean_object* v_n_413_){
_start:
{
lean_object* v_res_414_; 
v_res_414_ = lp_golden_Golden_grid(v_m_411_, v_e_412_, v_n_413_);
lean_dec(v_n_413_);
lean_dec(v_e_412_);
lean_dec(v_m_411_);
return v_res_414_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_d2(lean_object* v_m_415_, lean_object* v_e_416_, lean_object* v_n_417_){
_start:
{
lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_418_ = lean_obj_once(&lp_golden_Golden_id2___closed__0, &lp_golden_Golden_id2___closed__0_once, _init_lp_golden_Golden_id2___closed__0);
v___x_419_ = l_Int_pow(v_e_416_, v_n_417_);
v___x_420_ = lean_int_add(v___x_418_, v___x_419_);
lean_dec(v___x_419_);
v___x_421_ = lp_golden_Golden_V(v_m_415_, v_e_416_, v_n_417_);
v___x_422_ = lean_int_sub(v___x_420_, v___x_421_);
lean_dec(v___x_421_);
lean_dec(v___x_420_);
v___x_423_ = lean_nat_abs(v___x_422_);
lean_dec(v___x_422_);
v___x_424_ = lp_golden_Golden_grid(v_m_415_, v_e_416_, v_n_417_);
v___x_425_ = lean_nat_div(v___x_423_, v___x_424_);
lean_dec(v___x_424_);
lean_dec(v___x_423_);
return v___x_425_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_d2___boxed(lean_object* v_m_426_, lean_object* v_e_427_, lean_object* v_n_428_){
_start:
{
lean_object* v_res_429_; 
v_res_429_ = lp_golden_Golden_d2(v_m_426_, v_e_427_, v_n_428_);
lean_dec(v_n_428_);
lean_dec(v_e_427_);
lean_dec(v_m_426_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_act___redArg(lean_object* v_T_430_, lean_object* v_A_431_, lean_object* v_p_432_){
_start:
{
lean_object* v_lin_433_; lean_object* v_a_434_; lean_object* v_b_435_; lean_object* v_c_436_; lean_object* v_d_437_; lean_object* v_fst_438_; lean_object* v_snd_439_; lean_object* v___x_441_; uint8_t v_isShared_442_; uint8_t v_isSharedCheck_448_; 
v_lin_433_ = lean_ctor_get(v_T_430_, 1);
lean_inc(v_lin_433_);
lean_dec_ref(v_T_430_);
v_a_434_ = lean_ctor_get(v_A_431_, 0);
lean_inc(v_a_434_);
v_b_435_ = lean_ctor_get(v_A_431_, 1);
lean_inc(v_b_435_);
v_c_436_ = lean_ctor_get(v_A_431_, 2);
lean_inc(v_c_436_);
v_d_437_ = lean_ctor_get(v_A_431_, 3);
lean_inc(v_d_437_);
lean_dec_ref(v_A_431_);
v_fst_438_ = lean_ctor_get(v_p_432_, 0);
v_snd_439_ = lean_ctor_get(v_p_432_, 1);
v_isSharedCheck_448_ = !lean_is_exclusive(v_p_432_);
if (v_isSharedCheck_448_ == 0)
{
v___x_441_ = v_p_432_;
v_isShared_442_ = v_isSharedCheck_448_;
goto v_resetjp_440_;
}
else
{
lean_inc(v_snd_439_);
lean_inc(v_fst_438_);
lean_dec(v_p_432_);
v___x_441_ = lean_box(0);
v_isShared_442_ = v_isSharedCheck_448_;
goto v_resetjp_440_;
}
v_resetjp_440_:
{
lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_446_; 
lean_inc(v_lin_433_);
lean_inc(v_snd_439_);
lean_inc(v_fst_438_);
v___x_443_ = lean_apply_4(v_lin_433_, v_a_434_, v_b_435_, v_fst_438_, v_snd_439_);
v___x_444_ = lean_apply_4(v_lin_433_, v_c_436_, v_d_437_, v_fst_438_, v_snd_439_);
if (v_isShared_442_ == 0)
{
lean_ctor_set(v___x_441_, 1, v___x_444_);
lean_ctor_set(v___x_441_, 0, v___x_443_);
v___x_446_ = v___x_441_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_447_; 
v_reuseFailAlloc_447_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_447_, 0, v___x_443_);
lean_ctor_set(v_reuseFailAlloc_447_, 1, v___x_444_);
v___x_446_ = v_reuseFailAlloc_447_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
return v___x_446_;
}
}
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_act(lean_object* v_X_449_, lean_object* v_T_450_, lean_object* v_A_451_, lean_object* v_p_452_){
_start:
{
lean_object* v___x_453_; 
v___x_453_ = lp_golden_Golden_act___redArg(v_T_450_, v_A_451_, v_p_452_);
return v___x_453_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_sm___redArg(lean_object* v_T_454_, lean_object* v_k_455_, lean_object* v_x_456_){
_start:
{
lean_object* v_z_457_; lean_object* v_lin_458_; lean_object* v___x_459_; lean_object* v___x_460_; 
v_z_457_ = lean_ctor_get(v_T_454_, 0);
lean_inc(v_z_457_);
v_lin_458_ = lean_ctor_get(v_T_454_, 1);
lean_inc(v_lin_458_);
lean_dec_ref(v_T_454_);
v___x_459_ = lean_obj_once(&lp_golden_Golden_instReprMat_repr___redArg___closed__15, &lp_golden_Golden_instReprMat_repr___redArg___closed__15_once, _init_lp_golden_Golden_instReprMat_repr___redArg___closed__15);
v___x_460_ = lean_apply_4(v_lin_458_, v_k_455_, v___x_459_, v_x_456_, v_z_457_);
return v___x_460_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_sm(lean_object* v_X_461_, lean_object* v_T_462_, lean_object* v_k_463_, lean_object* v_x_464_){
_start:
{
lean_object* v___x_465_; 
v___x_465_ = lp_golden_Golden_sm___redArg(v_T_462_, v_k_463_, v_x_464_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_frac___redArg(lean_object* v_H_466_, lean_object* v_d_467_, lean_object* v_i_468_){
_start:
{
lean_object* v_proj_469_; lean_object* v_part_470_; lean_object* v___x_471_; lean_object* v___x_472_; 
v_proj_469_ = lean_ctor_get(v_H_466_, 0);
lean_inc(v_proj_469_);
v_part_470_ = lean_ctor_get(v_H_466_, 4);
lean_inc(v_part_470_);
lean_dec_ref(v_H_466_);
v___x_471_ = lean_apply_2(v_part_470_, v_d_467_, v_i_468_);
v___x_472_ = lean_apply_1(v_proj_469_, v___x_471_);
return v___x_472_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_frac(lean_object* v_X_473_, lean_object* v_T_474_, lean_object* v_Y_475_, lean_object* v_H_476_, lean_object* v_d_477_, lean_object* v_i_478_){
_start:
{
lean_object* v___x_479_; 
v___x_479_ = lp_golden_Golden_frac___redArg(v_H_476_, v_d_477_, v_i_478_);
return v___x_479_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_frac___boxed(lean_object* v_X_480_, lean_object* v_T_481_, lean_object* v_Y_482_, lean_object* v_H_483_, lean_object* v_d_484_, lean_object* v_i_485_){
_start:
{
lean_object* v_res_486_; 
v_res_486_ = lp_golden_Golden_frac(v_X_480_, v_T_481_, v_Y_482_, v_H_483_, v_d_484_, v_i_485_);
lean_dec_ref(v_T_481_);
return v_res_486_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_obs___redArg(lean_object* v_T_487_, lean_object* v_P_488_, lean_object* v_p_489_){
_start:
{
lean_object* v_lin_490_; lean_object* v_a_491_; lean_object* v_b_492_; lean_object* v_fst_493_; lean_object* v_snd_494_; lean_object* v___x_495_; 
v_lin_490_ = lean_ctor_get(v_T_487_, 1);
lean_inc(v_lin_490_);
lean_dec_ref(v_T_487_);
v_a_491_ = lean_ctor_get(v_P_488_, 0);
lean_inc(v_a_491_);
v_b_492_ = lean_ctor_get(v_P_488_, 1);
lean_inc(v_b_492_);
lean_dec_ref(v_P_488_);
v_fst_493_ = lean_ctor_get(v_p_489_, 0);
lean_inc(v_fst_493_);
v_snd_494_ = lean_ctor_get(v_p_489_, 1);
lean_inc(v_snd_494_);
lean_dec_ref(v_p_489_);
v___x_495_ = lean_apply_4(v_lin_490_, v_a_491_, v_b_492_, v_fst_493_, v_snd_494_);
return v___x_495_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_obs(lean_object* v_X_496_, lean_object* v_T_497_, lean_object* v_P_498_, lean_object* v_p_499_){
_start:
{
lean_object* v___x_500_; 
v___x_500_ = lp_golden_Golden_Probe_obs___redArg(v_T_497_, v_P_498_, v_p_499_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_read___redArg(lean_object* v_T_501_, lean_object* v_P_502_, lean_object* v_p_503_){
_start:
{
lean_object* v_lin_504_; lean_object* v_u_505_; lean_object* v_v_506_; lean_object* v_fst_507_; lean_object* v_snd_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
v_lin_504_ = lean_ctor_get(v_T_501_, 1);
lean_inc(v_lin_504_);
lean_dec_ref(v_T_501_);
v_u_505_ = lean_ctor_get(v_P_502_, 2);
lean_inc(v_u_505_);
v_v_506_ = lean_ctor_get(v_P_502_, 3);
lean_inc(v_v_506_);
lean_dec_ref(v_P_502_);
v_fst_507_ = lean_ctor_get(v_p_503_, 0);
lean_inc(v_fst_507_);
v_snd_508_ = lean_ctor_get(v_p_503_, 1);
lean_inc(v_snd_508_);
lean_dec_ref(v_p_503_);
v___x_509_ = lean_int_neg(v_u_505_);
lean_dec(v_u_505_);
v___x_510_ = lean_apply_4(v_lin_504_, v_v_506_, v___x_509_, v_fst_507_, v_snd_508_);
return v___x_510_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_read(lean_object* v_X_511_, lean_object* v_T_512_, lean_object* v_P_513_, lean_object* v_p_514_){
_start:
{
lean_object* v___x_515_; 
v___x_515_ = lp_golden_Golden_Probe_read___redArg(v_T_512_, v_P_513_, v_p_514_);
return v___x_515_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_ray___redArg(lean_object* v_T_516_, lean_object* v_P_517_, lean_object* v_x_518_){
_start:
{
lean_object* v_a_519_; lean_object* v_b_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v_a_519_ = lean_ctor_get(v_P_517_, 0);
lean_inc(v_a_519_);
v_b_520_ = lean_ctor_get(v_P_517_, 1);
lean_inc(v_b_520_);
lean_dec_ref(v_P_517_);
lean_inc(v_x_518_);
lean_inc_ref(v_T_516_);
v___x_521_ = lp_golden_Golden_sm___redArg(v_T_516_, v_b_520_, v_x_518_);
v___x_522_ = lean_int_neg(v_a_519_);
lean_dec(v_a_519_);
v___x_523_ = lp_golden_Golden_sm___redArg(v_T_516_, v___x_522_, v_x_518_);
v___x_524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_524_, 0, v___x_521_);
lean_ctor_set(v___x_524_, 1, v___x_523_);
return v___x_524_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_ray(lean_object* v_X_525_, lean_object* v_T_526_, lean_object* v_P_527_, lean_object* v_x_528_){
_start:
{
lean_object* v___x_529_; 
v___x_529_ = lp_golden_Golden_Probe_ray___redArg(v_T_526_, v_P_527_, v_x_528_);
return v___x_529_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_D(lean_object* v_P_530_, lean_object* v_m_531_, lean_object* v_e_532_){
_start:
{
lean_object* v_a_533_; lean_object* v_b_534_; lean_object* v___x_535_; 
v_a_533_ = lean_ctor_get(v_P_530_, 0);
v_b_534_ = lean_ctor_get(v_P_530_, 1);
v___x_535_ = lp_golden_Golden_norm(v_m_531_, v_e_532_, v_b_534_, v_a_533_);
return v___x_535_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_D___boxed(lean_object* v_P_536_, lean_object* v_m_537_, lean_object* v_e_538_){
_start:
{
lean_object* v_res_539_; 
v_res_539_ = lp_golden_Golden_Probe_D(v_P_536_, v_m_537_, v_e_538_);
lean_dec(v_e_538_);
lean_dec(v_m_537_);
lean_dec_ref(v_P_536_);
return v_res_539_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_t(lean_object* v_P_540_, lean_object* v_m_541_, lean_object* v_e_542_){
_start:
{
lean_object* v_a_543_; lean_object* v_b_544_; lean_object* v_u_545_; lean_object* v_v_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; 
v_a_543_ = lean_ctor_get(v_P_540_, 0);
v_b_544_ = lean_ctor_get(v_P_540_, 1);
v_u_545_ = lean_ctor_get(v_P_540_, 2);
v_v_546_ = lean_ctor_get(v_P_540_, 3);
v___x_547_ = lean_int_mul(v_m_541_, v_b_544_);
v___x_548_ = lean_int_mul(v_e_542_, v_a_543_);
v___x_549_ = lean_int_add(v___x_547_, v___x_548_);
lean_dec(v___x_548_);
lean_dec(v___x_547_);
v___x_550_ = lean_int_mul(v_v_546_, v___x_549_);
lean_dec(v___x_549_);
v___x_551_ = lean_int_mul(v_u_545_, v_b_544_);
v___x_552_ = lean_int_sub(v___x_550_, v___x_551_);
lean_dec(v___x_551_);
lean_dec(v___x_550_);
return v___x_552_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_t___boxed(lean_object* v_P_553_, lean_object* v_m_554_, lean_object* v_e_555_){
_start:
{
lean_object* v_res_556_; 
v_res_556_ = lp_golden_Golden_Probe_t(v_P_553_, v_m_554_, v_e_555_);
lean_dec(v_e_555_);
lean_dec(v_m_554_);
lean_dec_ref(v_P_553_);
return v_res_556_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_loss(lean_object* v_P_557_, lean_object* v_m_558_, lean_object* v_e_559_, lean_object* v_n_560_){
_start:
{
lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
v___x_561_ = lp_golden_Golden_Probe_D(v_P_557_, v_m_558_, v_e_559_);
v___x_562_ = lp_golden_Golden_Probe_t(v_P_557_, v_m_558_, v_e_559_);
v___x_563_ = l_Int_pow(v___x_562_, v_n_560_);
lean_dec(v___x_562_);
v___x_564_ = lean_obj_once(&lp_golden_Golden_id2___closed__0, &lp_golden_Golden_id2___closed__0_once, _init_lp_golden_Golden_id2___closed__0);
v___x_565_ = lean_int_sub(v___x_563_, v___x_564_);
lean_dec(v___x_563_);
v___x_566_ = l_Int_gcd(v___x_561_, v___x_565_);
lean_dec(v___x_565_);
lean_dec(v___x_561_);
return v___x_566_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Probe_loss___boxed(lean_object* v_P_567_, lean_object* v_m_568_, lean_object* v_e_569_, lean_object* v_n_570_){
_start:
{
lean_object* v_res_571_; 
v_res_571_ = lp_golden_Golden_Probe_loss(v_P_567_, v_m_568_, v_e_569_, v_n_570_);
lean_dec(v_n_570_);
lean_dec(v_e_569_);
lean_dec(v_m_568_);
lean_dec_ref(v_P_567_);
return v_res_571_;
}
}
static lean_object* _init_lp_golden_Golden_bronze___closed__0(void){
_start:
{
lean_object* v___x_572_; lean_object* v___x_573_; 
v___x_572_ = lean_unsigned_to_nat(23u);
v___x_573_ = lean_nat_to_int(v___x_572_);
return v___x_573_;
}
}
static lean_object* _init_lp_golden_Golden_bronze___closed__1(void){
_start:
{
lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_574_ = lean_unsigned_to_nat(31u);
v___x_575_ = lean_nat_to_int(v___x_574_);
return v___x_575_;
}
}
static lean_object* _init_lp_golden_Golden_bronze___closed__2(void){
_start:
{
lean_object* v___x_576_; lean_object* v___x_577_; 
v___x_576_ = lean_unsigned_to_nat(4u);
v___x_577_ = lean_nat_to_int(v___x_576_);
return v___x_577_;
}
}
static lean_object* _init_lp_golden_Golden_bronze___closed__3(void){
_start:
{
lean_object* v___x_578_; lean_object* v___x_579_; 
v___x_578_ = lean_obj_once(&lp_golden_Golden_bronze___closed__2, &lp_golden_Golden_bronze___closed__2_once, _init_lp_golden_Golden_bronze___closed__2);
v___x_579_ = lean_int_neg(v___x_578_);
return v___x_579_;
}
}
static lean_object* _init_lp_golden_Golden_bronze___closed__4(void){
_start:
{
lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_580_ = lean_unsigned_to_nat(3u);
v___x_581_ = lean_nat_to_int(v___x_580_);
return v___x_581_;
}
}
static lean_object* _init_lp_golden_Golden_bronze___closed__5(void){
_start:
{
lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; 
v___x_582_ = lean_obj_once(&lp_golden_Golden_bronze___closed__4, &lp_golden_Golden_bronze___closed__4_once, _init_lp_golden_Golden_bronze___closed__4);
v___x_583_ = lean_obj_once(&lp_golden_Golden_bronze___closed__3, &lp_golden_Golden_bronze___closed__3_once, _init_lp_golden_Golden_bronze___closed__3);
v___x_584_ = lean_obj_once(&lp_golden_Golden_bronze___closed__1, &lp_golden_Golden_bronze___closed__1_once, _init_lp_golden_Golden_bronze___closed__1);
v___x_585_ = lean_obj_once(&lp_golden_Golden_bronze___closed__0, &lp_golden_Golden_bronze___closed__0_once, _init_lp_golden_Golden_bronze___closed__0);
v___x_586_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_586_, 0, v___x_585_);
lean_ctor_set(v___x_586_, 1, v___x_584_);
lean_ctor_set(v___x_586_, 2, v___x_583_);
lean_ctor_set(v___x_586_, 3, v___x_582_);
return v___x_586_;
}
}
static lean_object* _init_lp_golden_Golden_bronze(void){
_start:
{
lean_object* v___x_587_; 
v___x_587_ = lean_obj_once(&lp_golden_Golden_bronze___closed__5, &lp_golden_Golden_bronze___closed__5_once, _init_lp_golden_Golden_bronze___closed__5);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Q(lean_object* v_m_588_, lean_object* v_e_589_, lean_object* v_x_590_, lean_object* v_y_591_){
_start:
{
lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_592_ = lean_int_mul(v_x_590_, v_x_590_);
v___x_593_ = lean_int_mul(v_m_588_, v_x_590_);
v___x_594_ = lean_int_mul(v___x_593_, v_y_591_);
lean_dec(v___x_593_);
v___x_595_ = lean_int_sub(v___x_592_, v___x_594_);
lean_dec(v___x_594_);
lean_dec(v___x_592_);
v___x_596_ = lean_int_mul(v_e_589_, v_y_591_);
v___x_597_ = lean_int_mul(v___x_596_, v_y_591_);
lean_dec(v___x_596_);
v___x_598_ = lean_int_add(v___x_595_, v___x_597_);
lean_dec(v___x_597_);
lean_dec(v___x_595_);
return v___x_598_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Q___boxed(lean_object* v_m_599_, lean_object* v_e_600_, lean_object* v_x_601_, lean_object* v_y_602_){
_start:
{
lean_object* v_res_603_; 
v_res_603_ = lp_golden_Golden_Q(v_m_599_, v_e_600_, v_x_601_, v_y_602_);
lean_dec(v_y_602_);
lean_dec(v_x_601_);
lean_dec(v_e_600_);
lean_dec(v_m_599_);
return v_res_603_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_sq(lean_object* v_x_604_, lean_object* v_y_605_){
_start:
{
lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; 
v___x_606_ = lean_int_mul(v_x_604_, v_x_604_);
v___x_607_ = lean_int_mul(v_y_605_, v_y_605_);
v___x_608_ = lean_int_add(v___x_606_, v___x_607_);
lean_dec(v___x_607_);
lean_dec(v___x_606_);
return v___x_608_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_sq___boxed(lean_object* v_x_609_, lean_object* v_y_610_){
_start:
{
lean_object* v_res_611_; 
v_res_611_ = lp_golden_Golden_sq(v_x_609_, v_y_610_);
lean_dec(v_y_610_);
lean_dec(v_x_609_);
return v_res_611_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Carry_weight(lean_object* v_d_612_, lean_object* v_x_613_){
_start:
{
lean_object* v_zero_614_; uint8_t v_isZero_615_; 
v_zero_614_ = lean_unsigned_to_nat(0u);
v_isZero_615_ = lean_nat_dec_eq(v_x_613_, v_zero_614_);
if (v_isZero_615_ == 1)
{
lean_dec_ref(v_d_612_);
return v_zero_614_;
}
else
{
lean_object* v_one_616_; lean_object* v_n_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; 
v_one_616_ = lean_unsigned_to_nat(1u);
v_n_617_ = lean_nat_sub(v_x_613_, v_one_616_);
lean_inc_ref(v_d_612_);
v___x_618_ = lp_golden_Golden_Carry_weight(v_d_612_, v_n_617_);
v___x_619_ = lean_apply_1(v_d_612_, v_n_617_);
v___x_620_ = lean_nat_abs(v___x_619_);
lean_dec(v___x_619_);
v___x_621_ = lean_nat_add(v___x_618_, v___x_620_);
lean_dec(v___x_620_);
lean_dec(v___x_618_);
return v___x_621_;
}
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Carry_weight___boxed(lean_object* v_d_622_, lean_object* v_x_623_){
_start:
{
lean_object* v_res_624_; 
v_res_624_ = lp_golden_Golden_Carry_weight(v_d_622_, v_x_623_);
lean_dec(v_x_623_);
return v_res_624_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Carry_alt(lean_object* v_i_625_){
_start:
{
lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
v___x_626_ = lean_unsigned_to_nat(2u);
v___x_627_ = lean_nat_mod(v_i_625_, v___x_626_);
v___x_628_ = lean_nat_to_int(v___x_627_);
return v___x_628_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_Carry_alt___boxed(lean_object* v_i_629_){
_start:
{
lean_object* v_res_630_; 
v_res_630_ = lp_golden_Golden_Carry_alt(v_i_629_);
lean_dec(v_i_629_);
return v_res_630_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_undo(lean_object* v_m_631_, lean_object* v_e_632_){
_start:
{
lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; lean_object* v___x_637_; 
v___x_633_ = lean_obj_once(&lp_golden_Golden_instReprMat_repr___redArg___closed__15, &lp_golden_Golden_instReprMat_repr___redArg___closed__15_once, _init_lp_golden_Golden_instReprMat_repr___redArg___closed__15);
v___x_634_ = lean_obj_once(&lp_golden_Golden_id2___closed__0, &lp_golden_Golden_id2___closed__0_once, _init_lp_golden_Golden_id2___closed__0);
v___x_635_ = lean_int_neg(v_e_632_);
v___x_636_ = lean_int_mul(v_e_632_, v_m_631_);
v___x_637_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_637_, 0, v___x_633_);
lean_ctor_set(v___x_637_, 1, v___x_634_);
lean_ctor_set(v___x_637_, 2, v___x_635_);
lean_ctor_set(v___x_637_, 3, v___x_636_);
return v___x_637_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_undo___boxed(lean_object* v_m_638_, lean_object* v_e_639_){
_start:
{
lean_object* v_res_640_; 
v_res_640_ = lp_golden_Golden_undo(v_m_638_, v_e_639_);
lean_dec(v_e_639_);
lean_dec(v_m_638_);
return v_res_640_;
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_signed(lean_object* v_m_641_, lean_object* v_e_642_, lean_object* v_z_643_){
_start:
{
lean_object* v___x_644_; uint8_t v___x_645_; 
v___x_644_ = lean_obj_once(&lp_golden_Golden_instReprMat_repr___redArg___closed__15, &lp_golden_Golden_instReprMat_repr___redArg___closed__15_once, _init_lp_golden_Golden_instReprMat_repr___redArg___closed__15);
v___x_645_ = lean_int_dec_lt(v_z_643_, v___x_644_);
if (v___x_645_ == 0)
{
lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
v___x_646_ = lp_golden_Golden_M(v_m_641_, v_e_642_);
v___x_647_ = lean_nat_abs(v_z_643_);
v___x_648_ = lp_golden_Golden_mpow(v___x_646_, v___x_647_);
lean_dec(v___x_647_);
lean_dec_ref(v___x_646_);
return v___x_648_;
}
else
{
lean_object* v___x_649_; lean_object* v___x_650_; lean_object* v___x_651_; 
v___x_649_ = lp_golden_Golden_undo(v_m_641_, v_e_642_);
lean_dec(v_m_641_);
v___x_650_ = lean_nat_abs(v_z_643_);
v___x_651_ = lp_golden_Golden_mpow(v___x_649_, v___x_650_);
lean_dec(v___x_650_);
lean_dec_ref(v___x_649_);
return v___x_651_;
}
}
}
LEAN_EXPORT lean_object* lp_golden_Golden_signed___boxed(lean_object* v_m_652_, lean_object* v_e_653_, lean_object* v_z_654_){
_start:
{
lean_object* v_res_655_; 
v_res_655_ = lp_golden_Golden_signed(v_m_652_, v_e_653_, v_z_654_);
lean_dec(v_z_654_);
lean_dec(v_e_653_);
return v_res_655_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_golden_Golden(uint8_t builtin) {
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
lp_golden_Golden_id2 = _init_lp_golden_Golden_id2();
lean_mark_persistent(lp_golden_Golden_id2);
lp_golden_Golden_bronze = _init_lp_golden_Golden_bronze();
lean_mark_persistent(lp_golden_Golden_bronze);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

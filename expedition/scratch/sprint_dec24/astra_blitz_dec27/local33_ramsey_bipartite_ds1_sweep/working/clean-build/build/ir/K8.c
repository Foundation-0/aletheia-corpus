// Lean compiler output
// Module: K8
// Imports: public import Init public meta import Init public import J67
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
uint8_t lp_ramsey_Check_adj(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lp_ramsey_Check_nonedge(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_ramsey_K8_k8___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_ramsey_K8_k8___closed__0;
LEAN_EXPORT lean_object* lp_ramsey_K8_k8;
LEAN_EXPORT uint8_t lp_ramsey_K8_red(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_K8_red___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_K8_blue(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_K8_blue___boxed(lean_object*, lean_object*);
static lean_object* _init_lp_ramsey_K8_k8___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_cstr_to_nat("26115452216419423145485853987608305922714721770802705185952166896519520932298394613732297861304102189034266856034388652925404739515265700372173162060242772814324568692256159989535758130235270191989953412532957235037806202211268525368238280860655147483383268523405897274548094368725684963045382849547142486878329321995302295643888775254135801978401051721816857029997031923172788531464193623206445298399629494900291406101386607084122529818194007099908747767879614006782706681277668428893886769213498516463318460615018809513214263364261055540045686127670000713139050278605684993091384909712702958720727737910684527050475429009025821579693215071893448722270876373586905650632520280433885560770840323452333952345489980249730833776079727364170935757382404579864797922914339145602841928886244779698714332664008927398698494000747283179603397343643722154754015587046187921191848888965953451381943325060197461515579425791386379406295919026445029624243713732682137984628208395227741887648320199228183538826206207332858162508106087735730630857562947678408806022810910962829820526693523979889339431808122075819731697325408931058423480943375398833350694113602380478447380037745496883713504082448946237656657991330297459057712066464335477740824081541530735279989679506405979112544268050874204111095051894894247562068055448712748899623399471502813051778958859356536176185499287209392090788503840466203355123100628247293735519344145251560043748362797966324646176109056616518671467333637234960");
return v___x_1_;
}
}
static lean_object* _init_lp_ramsey_K8_k8(void){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_once(&lp_ramsey_K8_k8___closed__0, &lp_ramsey_K8_k8___closed__0_once, _init_lp_ramsey_K8_k8___closed__0);
return v___x_2_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_K8_red(lean_object* v_x_3_, lean_object* v_y_4_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; uint8_t v___x_7_; 
v___x_5_ = lean_unsigned_to_nat(70u);
v___x_6_ = lean_obj_once(&lp_ramsey_K8_k8___closed__0, &lp_ramsey_K8_k8___closed__0_once, _init_lp_ramsey_K8_k8___closed__0);
v___x_7_ = lp_ramsey_Check_adj(v___x_5_, v___x_6_, v_x_3_, v_y_4_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_K8_red___boxed(lean_object* v_x_8_, lean_object* v_y_9_){
_start:
{
uint8_t v_res_10_; lean_object* v_r_11_; 
v_res_10_ = lp_ramsey_K8_red(v_x_8_, v_y_9_);
lean_dec(v_y_9_);
lean_dec(v_x_8_);
v_r_11_ = lean_box(v_res_10_);
return v_r_11_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_K8_blue(lean_object* v_x_12_, lean_object* v_y_13_){
_start:
{
lean_object* v___x_14_; lean_object* v___x_15_; uint8_t v___x_16_; 
v___x_14_ = lean_unsigned_to_nat(70u);
v___x_15_ = lean_obj_once(&lp_ramsey_K8_k8___closed__0, &lp_ramsey_K8_k8___closed__0_once, _init_lp_ramsey_K8_k8___closed__0);
v___x_16_ = lp_ramsey_Check_nonedge(v___x_14_, v___x_15_, v_x_12_, v_y_13_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_K8_blue___boxed(lean_object* v_x_17_, lean_object* v_y_18_){
_start:
{
uint8_t v_res_19_; lean_object* v_r_20_; 
v_res_19_ = lp_ramsey_K8_blue(v_x_17_, v_y_18_);
lean_dec(v_y_18_);
lean_dec(v_x_17_);
v_r_20_ = lean_box(v_res_19_);
return v_r_20_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_ramsey_J67(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_ramsey_K8(uint8_t builtin) {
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
res = initialize_ramsey_J67(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_ramsey_K8_k8 = _init_lp_ramsey_K8_k8();
lean_mark_persistent(lp_ramsey_K8_k8);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

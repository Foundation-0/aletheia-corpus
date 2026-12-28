// Lean compiler output
// Module: J67
// Imports: public import Init public meta import Init public import J58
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
static lean_once_cell_t lp_ramsey_J67_j67___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_ramsey_J67_j67___closed__0;
LEAN_EXPORT lean_object* lp_ramsey_J67_j67;
LEAN_EXPORT uint8_t lp_ramsey_J67_red(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_J67_red___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_J67_blue(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_J67_blue___boxed(lean_object*, lean_object*);
static lean_object* _init_lp_ramsey_J67_j67___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_cstr_to_nat("477682667650437777917461065854189485963004284273741719712839245182454889673472200920452589795553280620035404403527512036673842804655564239090540390427223273812262855443002397720954418338283299779040821648256808914864668236100598666868372161606726003149271183565795755045090136215769033322568676046746941214405592579978433323550420463890964046265163213039854689276888768647263559226975882147014947218547476834938988039584242418371171260851461228182549994027975288363286659651010498494152531966172694248626243813690481926545295683804828360205636975087489908164142683409093768834056848052355370612653585298251690022950322700791542418752818149873259544794681048026673175222119050710701365595928394286913703609056634079426038115977930999394972395127603520683924655690032318233103679444835467053744121337516757155241956804269318790287780325870076253385948802015173925202327162956079854021380682263978350419225250709549455923306114548050980583429461894987060850388454412455217013213192077096654729808139354126626414203954029287459692995056258551890377770748507832672026115556550276422262526281745198366229875976763550940888000044687778913239541270451829428060818097253775839416527870731125391180971292584269570013478711348226278223413388274004388559171030068346635126419681914728249454487422560481714052842629117370640");
return v___x_1_;
}
}
static lean_object* _init_lp_ramsey_J67_j67(void){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_once(&lp_ramsey_J67_j67___closed__0, &lp_ramsey_J67_j67___closed__0_once, _init_lp_ramsey_J67_j67___closed__0);
return v___x_2_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_J67_red(lean_object* v_x_3_, lean_object* v_y_4_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; uint8_t v___x_7_; 
v___x_5_ = lean_unsigned_to_nat(66u);
v___x_6_ = lean_obj_once(&lp_ramsey_J67_j67___closed__0, &lp_ramsey_J67_j67___closed__0_once, _init_lp_ramsey_J67_j67___closed__0);
v___x_7_ = lp_ramsey_Check_adj(v___x_5_, v___x_6_, v_x_3_, v_y_4_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_J67_red___boxed(lean_object* v_x_8_, lean_object* v_y_9_){
_start:
{
uint8_t v_res_10_; lean_object* v_r_11_; 
v_res_10_ = lp_ramsey_J67_red(v_x_8_, v_y_9_);
lean_dec(v_y_9_);
lean_dec(v_x_8_);
v_r_11_ = lean_box(v_res_10_);
return v_r_11_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_J67_blue(lean_object* v_x_12_, lean_object* v_y_13_){
_start:
{
lean_object* v___x_14_; lean_object* v___x_15_; uint8_t v___x_16_; 
v___x_14_ = lean_unsigned_to_nat(66u);
v___x_15_ = lean_obj_once(&lp_ramsey_J67_j67___closed__0, &lp_ramsey_J67_j67___closed__0_once, _init_lp_ramsey_J67_j67___closed__0);
v___x_16_ = lp_ramsey_Check_nonedge(v___x_14_, v___x_15_, v_x_12_, v_y_13_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_J67_blue___boxed(lean_object* v_x_17_, lean_object* v_y_18_){
_start:
{
uint8_t v_res_19_; lean_object* v_r_20_; 
v_res_19_ = lp_ramsey_J67_blue(v_x_17_, v_y_18_);
lean_dec(v_y_18_);
lean_dec(v_x_17_);
v_r_20_ = lean_box(v_res_19_);
return v_r_20_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_ramsey_J58(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_ramsey_J67(uint8_t builtin) {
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
res = initialize_ramsey_J58(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_ramsey_J67_j67 = _init_lp_ramsey_J67_j67();
lean_mark_persistent(lp_ramsey_J67_j67);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

// Lean compiler output
// Module: K9
// Imports: public import Init public meta import Init public import K8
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
uint8_t lp_ramsey_Check_nonedge(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lp_ramsey_Check_adj(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t lp_ramsey_K9_k9___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_ramsey_K9_k9___closed__0;
LEAN_EXPORT lean_object* lp_ramsey_K9_k9;
LEAN_EXPORT uint8_t lp_ramsey_K9_red(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_K9_red___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_K9_blue(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_K9_blue___boxed(lean_object*, lean_object*);
static lean_object* _init_lp_ramsey_K9_k9___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_cstr_to_nat("8872941716969486177061218095835731199888482411414457834569873856790757533184397101612594421052802038983307711145896025761159243210676071266927876199005601928669226078745874740509527515954191937662015563033243711977431125511565298686400067238452583074329879841939644196490065474419601653362294164345712349038603576357108386767330548404504833193466853849211345192381193096249800944034231911414678702803091881301907546701506709663966941357207328326150959781221459589621845527195912233433892580068122382091604774326222172697714873621458669188422806180308738665249954439313362131112725476765075303836813019175307865337329817191445341773668394981215016840542528529246783207625020928691653871012018368372218924954220045267008105756493571344961913023314524211174249003740762760090296771093288704419622343089799954133138616087759837812936640285938161529932246250029141835373372504619939532208395968441320911907676791708808379709997689482151614080807504180837602071530875141771436754785805087793238591788062397073984515308973406308992041701396992238118424818833995745012725283697350885854482365320917158056434962271094790078419280789608169413203817012226814541796922643655377335213191088847219816493576194171116465318532268527920829220614284148130605960390507953182312240412593857783089159525014722174082514018442468005068894623304594982603251479912560131431605269141967252003216021660217078720591383077697505762714059400854561763408903755067657489163754548025365022771167813792152480368013425299018962424026250550412630834507496726845159152608143388958196500815881010539730864651306707237969364054049454325266016179226821263189154525273033241642657754961077116425060997042477255715168490514913757880592");
return v___x_1_;
}
}
static lean_object* _init_lp_ramsey_K9_k9(void){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_once(&lp_ramsey_K9_k9___closed__0, &lp_ramsey_K9_k9___closed__0_once, _init_lp_ramsey_K9_k9___closed__0);
return v___x_2_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_K9_red(lean_object* v_x_3_, lean_object* v_y_4_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; uint8_t v___x_7_; 
v___x_5_ = lean_unsigned_to_nat(75u);
v___x_6_ = lean_obj_once(&lp_ramsey_K9_k9___closed__0, &lp_ramsey_K9_k9___closed__0_once, _init_lp_ramsey_K9_k9___closed__0);
v___x_7_ = lp_ramsey_Check_adj(v___x_5_, v___x_6_, v_x_3_, v_y_4_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_K9_red___boxed(lean_object* v_x_8_, lean_object* v_y_9_){
_start:
{
uint8_t v_res_10_; lean_object* v_r_11_; 
v_res_10_ = lp_ramsey_K9_red(v_x_8_, v_y_9_);
lean_dec(v_y_9_);
lean_dec(v_x_8_);
v_r_11_ = lean_box(v_res_10_);
return v_r_11_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_K9_blue(lean_object* v_x_12_, lean_object* v_y_13_){
_start:
{
lean_object* v___x_14_; lean_object* v___x_15_; uint8_t v___x_16_; 
v___x_14_ = lean_unsigned_to_nat(75u);
v___x_15_ = lean_obj_once(&lp_ramsey_K9_k9___closed__0, &lp_ramsey_K9_k9___closed__0_once, _init_lp_ramsey_K9_k9___closed__0);
v___x_16_ = lp_ramsey_Check_nonedge(v___x_14_, v___x_15_, v_x_12_, v_y_13_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_K9_blue___boxed(lean_object* v_x_17_, lean_object* v_y_18_){
_start:
{
uint8_t v_res_19_; lean_object* v_r_20_; 
v_res_19_ = lp_ramsey_K9_blue(v_x_17_, v_y_18_);
lean_dec(v_y_18_);
lean_dec(v_x_17_);
v_r_20_ = lean_box(v_res_19_);
return v_r_20_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_ramsey_K8(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_ramsey_K9(uint8_t builtin) {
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
res = initialize_ramsey_K8(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_ramsey_K9_k9 = _init_lp_ramsey_K9_k9();
lean_mark_persistent(lp_ramsey_K9_k9);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

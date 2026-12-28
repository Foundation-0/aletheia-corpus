// Lean compiler output
// Module: J58
// Imports: public import Init public meta import Init public import Search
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
static lean_once_cell_t lp_ramsey_J58_j58___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* lp_ramsey_J58_j58___closed__0;
LEAN_EXPORT lean_object* lp_ramsey_J58_j58;
LEAN_EXPORT uint8_t lp_ramsey_J58_red(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_J58_red___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_ramsey_J58_blue(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_ramsey_J58_blue___boxed(lean_object*, lean_object*);
static lean_object* _init_lp_ramsey_J58_j58___closed__0(void){
_start:
{
lean_object* v___x_1_; 
v___x_1_ = lean_cstr_to_nat("64467526105306897065280508838383441746206015334745207734234817975257585977585719476943347393313329056218780039075471512609428241188630489890961876500068186585257244132613586612439546763688049986515450314478121859271893108856833427367964647505735986592901379607103705346203336648152474637956062109356765208804934737850063292239304517326237316497524248174719377066508511088271367141188811109130213417795542396569882689548613286324353052427305843340603793927596282507456059978469822081983926018932448568969176883791262725127155958270655275779524018265306603625517396220282477426938886594387454965583745026163182794732909273326663628561261113954342167672114509411329616429059709966669012035242071235031399043436564936860971760737757896489926888946341058139062054213757409368398430935932438312683138221375743271719769373816454733861415129730569945027889173259584305993917466852335666896816619189651390723578799484344865647635578106689473867549292670925377760868523491412701257584891268417351788967600424746477769652348514069151278585187771098635325996878530066890606904183680670953012854648417552106006953784940358737659084125401067392239210564175703442774562924858423137457122361261525973362820655170629256398410878555353707912013769634195909650438277472160821691625068805208781121799054407702471207001302126265346");
return v___x_1_;
}
}
static lean_object* _init_lp_ramsey_J58_j58(void){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_once(&lp_ramsey_J58_j58___closed__0, &lp_ramsey_J58_j58___closed__0_once, _init_lp_ramsey_J58_j58___closed__0);
return v___x_2_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_J58_red(lean_object* v_x_3_, lean_object* v_y_4_){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; uint8_t v___x_7_; 
v___x_5_ = lean_unsigned_to_nat(66u);
v___x_6_ = lean_obj_once(&lp_ramsey_J58_j58___closed__0, &lp_ramsey_J58_j58___closed__0_once, _init_lp_ramsey_J58_j58___closed__0);
v___x_7_ = lp_ramsey_Check_adj(v___x_5_, v___x_6_, v_x_3_, v_y_4_);
return v___x_7_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_J58_red___boxed(lean_object* v_x_8_, lean_object* v_y_9_){
_start:
{
uint8_t v_res_10_; lean_object* v_r_11_; 
v_res_10_ = lp_ramsey_J58_red(v_x_8_, v_y_9_);
lean_dec(v_y_9_);
lean_dec(v_x_8_);
v_r_11_ = lean_box(v_res_10_);
return v_r_11_;
}
}
LEAN_EXPORT uint8_t lp_ramsey_J58_blue(lean_object* v_x_12_, lean_object* v_y_13_){
_start:
{
lean_object* v___x_14_; lean_object* v___x_15_; uint8_t v___x_16_; 
v___x_14_ = lean_unsigned_to_nat(66u);
v___x_15_ = lean_obj_once(&lp_ramsey_J58_j58___closed__0, &lp_ramsey_J58_j58___closed__0_once, _init_lp_ramsey_J58_j58___closed__0);
v___x_16_ = lp_ramsey_Check_nonedge(v___x_14_, v___x_15_, v_x_12_, v_y_13_);
return v___x_16_;
}
}
LEAN_EXPORT lean_object* lp_ramsey_J58_blue___boxed(lean_object* v_x_17_, lean_object* v_y_18_){
_start:
{
uint8_t v_res_19_; lean_object* v_r_20_; 
v_res_19_ = lp_ramsey_J58_blue(v_x_17_, v_y_18_);
lean_dec(v_y_18_);
lean_dec(v_x_17_);
v_r_20_ = lean_box(v_res_19_);
return v_r_20_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_ramsey_Search(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_ramsey_J58(uint8_t builtin) {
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
res = initialize_ramsey_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
lp_ramsey_J58_j58 = _init_lp_ramsey_J58_j58();
lean_mark_persistent(lp_ramsey_J58_j58);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif

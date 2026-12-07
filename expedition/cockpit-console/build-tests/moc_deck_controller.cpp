/****************************************************************************
** Meta object code from reading C++ file 'deck_controller.h'
**
** Created by: The Qt Meta Object Compiler version 69 (Qt 6.12.0)
**
** WARNING! All changes made in this file will be lost!
*****************************************************************************/

#include "../src/deck_controller.h"
#include <QtCore/qmetatype.h>

#include <QtCore/qtmochelpers.h>

#include <memory>


#include <QtCore/qxptype_traits.h>
#if !defined(Q_MOC_OUTPUT_REVISION)
#error "The header file 'deck_controller.h' doesn't include <QObject>."
#elif Q_MOC_OUTPUT_REVISION != 69
#error "This file was generated using the moc from 6.12.0. It"
#error "cannot be used with the include files from this version of Qt."
#error "(The moc has changed too much.)"
#endif

#ifndef Q_CONSTINIT
#define Q_CONSTINIT
#endif

QT_WARNING_PUSH
QT_WARNING_DISABLE_DEPRECATED
QT_WARNING_DISABLE_GCC("-Wuseless-cast")
namespace {
struct qt_meta_tag_ZN7console14DeckControllerE_t {};
} // unnamed namespace

template <> constexpr inline auto console::DeckController::qt_create_metaobjectdata<qt_meta_tag_ZN7console14DeckControllerE_t>()
{
    namespace QMC = QtMocConstants;
    QtMocHelpers::StringRefStorage qt_stringData {
        "console::DeckController",
        "brightnessChanged",
        "",
        "stageChanged",
        "layoutChanged",
        "voiceChanged",
        "commandLogChanged",
        "notice",
        "text",
        "kind",
        "voiceText",
        "setPadBrightness",
        "QVariant",
        "percent",
        "setOledBrightness",
        "refreshBrightness",
        "pinOn",
        "sleepPad",
        "selectScene",
        "pill",
        "setLayoutMode",
        "mode",
        "flipLayout",
        "toggleDictation",
        "injectVoice",
        "flushPending",
        "padBrightness",
        "oledBrightness",
        "padBacklightPresent",
        "oledBacklightPresent",
        "stageScene",
        "activePill",
        "stageLabel",
        "stageOnline",
        "stageLatencyUs",
        "layoutMode",
        "dictating",
        "voiceStatus",
        "lastTranscript",
        "dryRun",
        "commandLog"
    };

    QtMocHelpers::UintData qt_methods {
        // Signal 'brightnessChanged'
        QtMocHelpers::SignalData<void()>(1, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'stageChanged'
        QtMocHelpers::SignalData<void()>(3, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'layoutChanged'
        QtMocHelpers::SignalData<void()>(4, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'voiceChanged'
        QtMocHelpers::SignalData<void()>(5, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'commandLogChanged'
        QtMocHelpers::SignalData<void()>(6, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'notice'
        QtMocHelpers::SignalData<void(const QString &, const QString &)>(7, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::QString, 8 }, { QMetaType::QString, 9 },
        }}),
        // Signal 'voiceText'
        QtMocHelpers::SignalData<void(const QString &)>(10, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::QString, 8 },
        }}),
        // Method 'setPadBrightness'
        QtMocHelpers::MethodData<void(const QVariant &)>(11, 2, QMC::AccessPublic, QMetaType::Void, {{
            { 0x80000000 | 12, 13 },
        }}),
        // Method 'setOledBrightness'
        QtMocHelpers::MethodData<void(const QVariant &)>(14, 2, QMC::AccessPublic, QMetaType::Void, {{
            { 0x80000000 | 12, 13 },
        }}),
        // Method 'refreshBrightness'
        QtMocHelpers::MethodData<void()>(15, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'pinOn'
        QtMocHelpers::MethodData<void()>(16, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'sleepPad'
        QtMocHelpers::MethodData<void()>(17, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'selectScene'
        QtMocHelpers::MethodData<void(int)>(18, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::Int, 19 },
        }}),
        // Method 'setLayoutMode'
        QtMocHelpers::MethodData<void(const QString &)>(20, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::QString, 21 },
        }}),
        // Method 'flipLayout'
        QtMocHelpers::MethodData<void()>(22, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'toggleDictation'
        QtMocHelpers::MethodData<void()>(23, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'injectVoice'
        QtMocHelpers::MethodData<void()>(24, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'flushPending'
        QtMocHelpers::MethodData<void()>(25, 2, QMC::AccessPublic, QMetaType::Void),
    };
    QtMocHelpers::UintData qt_properties {
        // property 'padBrightness'
        QtMocHelpers::PropertyData<int>(26, QMetaType::Int, QMC::DefaultPropertyFlags, 0),
        // property 'oledBrightness'
        QtMocHelpers::PropertyData<int>(27, QMetaType::Int, QMC::DefaultPropertyFlags, 0),
        // property 'padBacklightPresent'
        QtMocHelpers::PropertyData<bool>(28, QMetaType::Bool, QMC::DefaultPropertyFlags, 0),
        // property 'oledBacklightPresent'
        QtMocHelpers::PropertyData<bool>(29, QMetaType::Bool, QMC::DefaultPropertyFlags, 0),
        // property 'stageScene'
        QtMocHelpers::PropertyData<int>(30, QMetaType::Int, QMC::DefaultPropertyFlags, 1),
        // property 'activePill'
        QtMocHelpers::PropertyData<int>(31, QMetaType::Int, QMC::DefaultPropertyFlags, 1),
        // property 'stageLabel'
        QtMocHelpers::PropertyData<QString>(32, QMetaType::QString, QMC::DefaultPropertyFlags, 1),
        // property 'stageOnline'
        QtMocHelpers::PropertyData<bool>(33, QMetaType::Bool, QMC::DefaultPropertyFlags, 1),
        // property 'stageLatencyUs'
        QtMocHelpers::PropertyData<double>(34, QMetaType::Double, QMC::DefaultPropertyFlags, 1),
        // property 'layoutMode'
        QtMocHelpers::PropertyData<QString>(35, QMetaType::QString, QMC::DefaultPropertyFlags, 2),
        // property 'dictating'
        QtMocHelpers::PropertyData<bool>(36, QMetaType::Bool, QMC::DefaultPropertyFlags, 3),
        // property 'voiceStatus'
        QtMocHelpers::PropertyData<QString>(37, QMetaType::QString, QMC::DefaultPropertyFlags, 3),
        // property 'lastTranscript'
        QtMocHelpers::PropertyData<QString>(38, QMetaType::QString, QMC::DefaultPropertyFlags, 3),
        // property 'dryRun'
        QtMocHelpers::PropertyData<bool>(39, QMetaType::Bool, QMC::DefaultPropertyFlags | QMC::Constant),
        // property 'commandLog'
        QtMocHelpers::PropertyData<QStringList>(40, QMetaType::QStringList, QMC::DefaultPropertyFlags, 4),
    };
    QtMocHelpers::UintData qt_enums {
    };
    return QtMocHelpers::metaObjectData<DeckController, qt_meta_tag_ZN7console14DeckControllerE_t>(QMC::MetaObjectFlag{}, qt_stringData,
            qt_methods, qt_properties, qt_enums);
}
Q_CONSTINIT const QMetaObject console::DeckController::staticMetaObject = { {
    QMetaObject::SuperData::link<QObject::staticMetaObject>(),
    qt_staticMetaObjectStaticContent<qt_meta_tag_ZN7console14DeckControllerE_t>.stringdata,
    qt_staticMetaObjectStaticContent<qt_meta_tag_ZN7console14DeckControllerE_t>.data,
    qt_static_metacall,
    nullptr,
    qt_staticMetaObjectRelocatingContent<qt_meta_tag_ZN7console14DeckControllerE_t>.metaTypes,
    nullptr
} };

void console::DeckController::qt_static_metacall(QObject *_o, QMetaObject::Call _c, int _id, void **_a)
{
    auto *_t = static_cast<DeckController *>(_o);
    if (_c == QMetaObject::InvokeMetaMethod) {
        switch (_id) {
        case 0: _t->brightnessChanged(); break;
        case 1: _t->stageChanged(); break;
        case 2: _t->layoutChanged(); break;
        case 3: _t->voiceChanged(); break;
        case 4: _t->commandLogChanged(); break;
        case 5: _t->notice((*reinterpret_cast<std::add_pointer_t<QString>>(_a[1])),(*reinterpret_cast<std::add_pointer_t<QString>>(_a[2]))); break;
        case 6: _t->voiceText((*reinterpret_cast<std::add_pointer_t<QString>>(_a[1]))); break;
        case 7: _t->setPadBrightness((*reinterpret_cast<std::add_pointer_t<QVariant>>(_a[1]))); break;
        case 8: _t->setOledBrightness((*reinterpret_cast<std::add_pointer_t<QVariant>>(_a[1]))); break;
        case 9: _t->refreshBrightness(); break;
        case 10: _t->pinOn(); break;
        case 11: _t->sleepPad(); break;
        case 12: _t->selectScene((*reinterpret_cast<std::add_pointer_t<int>>(_a[1]))); break;
        case 13: _t->setLayoutMode((*reinterpret_cast<std::add_pointer_t<QString>>(_a[1]))); break;
        case 14: _t->flipLayout(); break;
        case 15: _t->toggleDictation(); break;
        case 16: _t->injectVoice(); break;
        case 17: _t->flushPending(); break;
        default: ;
        }
    }
    if (_c == QMetaObject::IndexOfMethod) {
        if (QtMocHelpers::indexOfMethod<void (DeckController::*)()>(_a, &DeckController::brightnessChanged, 0))
            return;
        if (QtMocHelpers::indexOfMethod<void (DeckController::*)()>(_a, &DeckController::stageChanged, 1))
            return;
        if (QtMocHelpers::indexOfMethod<void (DeckController::*)()>(_a, &DeckController::layoutChanged, 2))
            return;
        if (QtMocHelpers::indexOfMethod<void (DeckController::*)()>(_a, &DeckController::voiceChanged, 3))
            return;
        if (QtMocHelpers::indexOfMethod<void (DeckController::*)()>(_a, &DeckController::commandLogChanged, 4))
            return;
        if (QtMocHelpers::indexOfMethod<void (DeckController::*)(const QString & , const QString & )>(_a, &DeckController::notice, 5))
            return;
        if (QtMocHelpers::indexOfMethod<void (DeckController::*)(const QString & )>(_a, &DeckController::voiceText, 6))
            return;
    }
    if (_c == QMetaObject::ReadProperty) {
        void *_v = _a[0];
        switch (_id) {
        case 0: *reinterpret_cast<int*>(_v) = _t->padBrightness(); break;
        case 1: *reinterpret_cast<int*>(_v) = _t->oledBrightness(); break;
        case 2: *reinterpret_cast<bool*>(_v) = _t->padBacklightPresent(); break;
        case 3: *reinterpret_cast<bool*>(_v) = _t->oledBacklightPresent(); break;
        case 4: *reinterpret_cast<int*>(_v) = _t->stageScene(); break;
        case 5: *reinterpret_cast<int*>(_v) = _t->activePill(); break;
        case 6: *reinterpret_cast<QString*>(_v) = _t->stageLabel(); break;
        case 7: *reinterpret_cast<bool*>(_v) = _t->stageOnline(); break;
        case 8: *reinterpret_cast<double*>(_v) = _t->stageLatencyUs(); break;
        case 9: *reinterpret_cast<QString*>(_v) = _t->layoutMode(); break;
        case 10: *reinterpret_cast<bool*>(_v) = _t->dictating(); break;
        case 11: *reinterpret_cast<QString*>(_v) = _t->voiceStatus(); break;
        case 12: *reinterpret_cast<QString*>(_v) = _t->lastTranscript(); break;
        case 13: *reinterpret_cast<bool*>(_v) = _t->dryRun(); break;
        case 14: *reinterpret_cast<QStringList*>(_v) = _t->commandLog(); break;
        default: break;
        }
    }
}

const QMetaObject *console::DeckController::metaObject() const
{
    return QObject::d_ptr->metaObject ? QObject::d_ptr->dynamicMetaObject() : &staticMetaObject;
}

void *console::DeckController::qt_metacast(const char *_clname)
{
    if (!_clname) return nullptr;
    if (!strcmp(_clname, qt_staticMetaObjectStaticContent<qt_meta_tag_ZN7console14DeckControllerE_t>.strings))
        return static_cast<void*>(this);
    return QObject::qt_metacast(_clname);
}

int console::DeckController::qt_metacall(QMetaObject::Call _c, int _id, void **_a)
{
    _id = QObject::qt_metacall(_c, _id, _a);
    if (_id < 0)
        return _id;
    if (_c == QMetaObject::InvokeMetaMethod) {
        if (_id < 18)
            qt_static_metacall(this, _c, _id, _a);
        _id -= 18;
    }
    if (_c == QMetaObject::RegisterMethodArgumentMetaType) {
        if (_id < 18)
            *reinterpret_cast<QMetaType *>(_a[0]) = QMetaType();
        _id -= 18;
    }
    if (_c == QMetaObject::ReadProperty || _c == QMetaObject::WriteProperty
            || _c == QMetaObject::ResetProperty || _c == QMetaObject::BindableProperty
            || _c == QMetaObject::RegisterPropertyMetaType) {
        qt_static_metacall(this, _c, _id, _a);
        _id -= 15;
    }
    return _id;
}

// SIGNAL 0
void console::DeckController::brightnessChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 0, nullptr);
}

// SIGNAL 1
void console::DeckController::stageChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 1, nullptr);
}

// SIGNAL 2
void console::DeckController::layoutChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 2, nullptr);
}

// SIGNAL 3
void console::DeckController::voiceChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 3, nullptr);
}

// SIGNAL 4
void console::DeckController::commandLogChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 4, nullptr);
}

// SIGNAL 5
void console::DeckController::notice(const QString & _t1, const QString & _t2)
{
    QMetaObject::activate<void>(this, &staticMetaObject, 5, nullptr, _t1, _t2);
}

// SIGNAL 6
void console::DeckController::voiceText(const QString & _t1)
{
    QMetaObject::activate<void>(this, &staticMetaObject, 6, nullptr, _t1);
}
QT_WARNING_POP

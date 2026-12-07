/****************************************************************************
** Meta object code from reading C++ file 'theme_palette.h'
**
** Created by: The Qt Meta Object Compiler version 69 (Qt 6.12.0)
**
** WARNING! All changes made in this file will be lost!
*****************************************************************************/

#include "../src/theme_palette.h"
#include <QtCore/qmetatype.h>

#include <QtCore/qtmochelpers.h>

#include <memory>


#include <QtCore/qxptype_traits.h>
#if !defined(Q_MOC_OUTPUT_REVISION)
#error "The header file 'theme_palette.h' doesn't include <QObject>."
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
struct qt_meta_tag_ZN7console12ThemePaletteE_t {};
} // unnamed namespace

template <> constexpr inline auto console::ThemePalette::qt_create_metaobjectdata<qt_meta_tag_ZN7console12ThemePaletteE_t>()
{
    namespace QMC = QtMocConstants;
    QtMocHelpers::StringRefStorage qt_stringData {
        "console::ThemePalette",
        "changed",
        "",
        "reload",
        "background",
        "QColor",
        "surface",
        "surfaceDeep",
        "foreground",
        "dimForeground",
        "brightForeground",
        "accent",
        "muted",
        "selection",
        "red",
        "green",
        "yellow",
        "orange",
        "magenta",
        "blue",
        "themeName",
        "generation"
    };

    QtMocHelpers::UintData qt_methods {
        // Signal 'changed'
        QtMocHelpers::SignalData<void()>(1, 2, QMC::AccessPublic, QMetaType::Void),
        // Slot 'reload'
        QtMocHelpers::SlotData<void()>(3, 2, QMC::AccessPublic, QMetaType::Void),
    };
    QtMocHelpers::UintData qt_properties {
        // property 'background'
        QtMocHelpers::PropertyData<QColor>(4, 0x80000000 | 5, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'surface'
        QtMocHelpers::PropertyData<QColor>(6, 0x80000000 | 5, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'surfaceDeep'
        QtMocHelpers::PropertyData<QColor>(7, 0x80000000 | 5, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'foreground'
        QtMocHelpers::PropertyData<QColor>(8, 0x80000000 | 5, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'dimForeground'
        QtMocHelpers::PropertyData<QColor>(9, 0x80000000 | 5, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'brightForeground'
        QtMocHelpers::PropertyData<QColor>(10, 0x80000000 | 5, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'accent'
        QtMocHelpers::PropertyData<QColor>(11, 0x80000000 | 5, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'muted'
        QtMocHelpers::PropertyData<QColor>(12, 0x80000000 | 5, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'selection'
        QtMocHelpers::PropertyData<QColor>(13, 0x80000000 | 5, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'red'
        QtMocHelpers::PropertyData<QColor>(14, 0x80000000 | 5, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'green'
        QtMocHelpers::PropertyData<QColor>(15, 0x80000000 | 5, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'yellow'
        QtMocHelpers::PropertyData<QColor>(16, 0x80000000 | 5, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'orange'
        QtMocHelpers::PropertyData<QColor>(17, 0x80000000 | 5, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'magenta'
        QtMocHelpers::PropertyData<QColor>(18, 0x80000000 | 5, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'blue'
        QtMocHelpers::PropertyData<QColor>(19, 0x80000000 | 5, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'themeName'
        QtMocHelpers::PropertyData<QString>(20, QMetaType::QString, QMC::DefaultPropertyFlags, 0),
        // property 'generation'
        QtMocHelpers::PropertyData<int>(21, QMetaType::Int, QMC::DefaultPropertyFlags, 0),
    };
    QtMocHelpers::UintData qt_enums {
    };
    return QtMocHelpers::metaObjectData<ThemePalette, qt_meta_tag_ZN7console12ThemePaletteE_t>(QMC::MetaObjectFlag{}, qt_stringData,
            qt_methods, qt_properties, qt_enums);
}
Q_CONSTINIT const QMetaObject console::ThemePalette::staticMetaObject = { {
    QMetaObject::SuperData::link<QObject::staticMetaObject>(),
    qt_staticMetaObjectStaticContent<qt_meta_tag_ZN7console12ThemePaletteE_t>.stringdata,
    qt_staticMetaObjectStaticContent<qt_meta_tag_ZN7console12ThemePaletteE_t>.data,
    qt_static_metacall,
    nullptr,
    qt_staticMetaObjectRelocatingContent<qt_meta_tag_ZN7console12ThemePaletteE_t>.metaTypes,
    nullptr
} };

void console::ThemePalette::qt_static_metacall(QObject *_o, QMetaObject::Call _c, int _id, void **_a)
{
    auto *_t = static_cast<ThemePalette *>(_o);
    if (_c == QMetaObject::InvokeMetaMethod) {
        switch (_id) {
        case 0: _t->changed(); break;
        case 1: _t->reload(); break;
        default: ;
        }
    }
    if (_c == QMetaObject::IndexOfMethod) {
        if (QtMocHelpers::indexOfMethod<void (ThemePalette::*)()>(_a, &ThemePalette::changed, 0))
            return;
    }
    if (_c == QMetaObject::ReadProperty) {
        void *_v = _a[0];
        switch (_id) {
        case 0: *reinterpret_cast<QColor*>(_v) = _t->background(); break;
        case 1: *reinterpret_cast<QColor*>(_v) = _t->surface(); break;
        case 2: *reinterpret_cast<QColor*>(_v) = _t->surfaceDeep(); break;
        case 3: *reinterpret_cast<QColor*>(_v) = _t->foreground(); break;
        case 4: *reinterpret_cast<QColor*>(_v) = _t->dimForeground(); break;
        case 5: *reinterpret_cast<QColor*>(_v) = _t->brightForeground(); break;
        case 6: *reinterpret_cast<QColor*>(_v) = _t->accent(); break;
        case 7: *reinterpret_cast<QColor*>(_v) = _t->muted(); break;
        case 8: *reinterpret_cast<QColor*>(_v) = _t->selection(); break;
        case 9: *reinterpret_cast<QColor*>(_v) = _t->red(); break;
        case 10: *reinterpret_cast<QColor*>(_v) = _t->green(); break;
        case 11: *reinterpret_cast<QColor*>(_v) = _t->yellow(); break;
        case 12: *reinterpret_cast<QColor*>(_v) = _t->orange(); break;
        case 13: *reinterpret_cast<QColor*>(_v) = _t->magenta(); break;
        case 14: *reinterpret_cast<QColor*>(_v) = _t->blue(); break;
        case 15: *reinterpret_cast<QString*>(_v) = _t->themeName(); break;
        case 16: *reinterpret_cast<int*>(_v) = _t->generation(); break;
        default: break;
        }
    }
}

const QMetaObject *console::ThemePalette::metaObject() const
{
    return QObject::d_ptr->metaObject ? QObject::d_ptr->dynamicMetaObject() : &staticMetaObject;
}

void *console::ThemePalette::qt_metacast(const char *_clname)
{
    if (!_clname) return nullptr;
    if (!strcmp(_clname, qt_staticMetaObjectStaticContent<qt_meta_tag_ZN7console12ThemePaletteE_t>.strings))
        return static_cast<void*>(this);
    return QObject::qt_metacast(_clname);
}

int console::ThemePalette::qt_metacall(QMetaObject::Call _c, int _id, void **_a)
{
    _id = QObject::qt_metacall(_c, _id, _a);
    if (_id < 0)
        return _id;
    if (_c == QMetaObject::InvokeMetaMethod) {
        if (_id < 2)
            qt_static_metacall(this, _c, _id, _a);
        _id -= 2;
    }
    if (_c == QMetaObject::RegisterMethodArgumentMetaType) {
        if (_id < 2)
            *reinterpret_cast<QMetaType *>(_a[0]) = QMetaType();
        _id -= 2;
    }
    if (_c == QMetaObject::ReadProperty || _c == QMetaObject::WriteProperty
            || _c == QMetaObject::ResetProperty || _c == QMetaObject::BindableProperty
            || _c == QMetaObject::RegisterPropertyMetaType) {
        qt_static_metacall(this, _c, _id, _a);
        _id -= 17;
    }
    return _id;
}

// SIGNAL 0
void console::ThemePalette::changed()
{
    QMetaObject::activate(this, &staticMetaObject, 0, nullptr);
}
QT_WARNING_POP

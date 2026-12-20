/****************************************************************************
** Meta object code from reading C++ file 'stage_gl_item.h'
**
** Created by: The Qt Meta Object Compiler version 69 (Qt 6.12.0)
**
** WARNING! All changes made in this file will be lost!
*****************************************************************************/

#include "../src/stage_gl_item.h"
#include <QtCore/qmetatype.h>

#include <QtCore/qtmochelpers.h>

#include <memory>


#include <QtCore/qxptype_traits.h>
#if !defined(Q_MOC_OUTPUT_REVISION)
#error "The header file 'stage_gl_item.h' doesn't include <QObject>."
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
struct qt_meta_tag_ZN11StageGlItemE_t {};
} // unnamed namespace

template <> constexpr inline auto StageGlItem::qt_create_metaobjectdata<qt_meta_tag_ZN11StageGlItemE_t>()
{
    namespace QMC = QtMocConstants;
    QtMocHelpers::StringRefStorage qt_stringData {
        "StageGlItem",
        "backendChanged",
        "",
        "accentColorChanged",
        "backgroundColorChanged",
        "cameraChanged",
        "statsChanged",
        "shaderStatusChanged",
        "frameRateChanged",
        "labelAnchorsChanged",
        "labelFrameChanged",
        "labelX",
        "i",
        "labelY",
        "labelOpacity",
        "orbitDelta",
        "dx",
        "dy",
        "fling",
        "vx",
        "vy",
        "rotate4D",
        "twistZW",
        "degrees",
        "pinchScale",
        "factor",
        "resetCamera",
        "backend",
        "accentColor",
        "QColor",
        "backgroundColor",
        "yaw",
        "pitch",
        "zoom",
        "rotXW",
        "rotYW",
        "rotZW",
        "autoOrbit",
        "vertexCount",
        "edgeCount",
        "shaderStatus",
        "frameRate",
        "labelAnchors",
        "QVariantList",
        "labelVertexCount",
        "labelFrame"
    };

    QtMocHelpers::UintData qt_methods {
        // Signal 'backendChanged'
        QtMocHelpers::SignalData<void()>(1, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'accentColorChanged'
        QtMocHelpers::SignalData<void()>(3, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'backgroundColorChanged'
        QtMocHelpers::SignalData<void()>(4, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'cameraChanged'
        QtMocHelpers::SignalData<void()>(5, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'statsChanged'
        QtMocHelpers::SignalData<void()>(6, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'shaderStatusChanged'
        QtMocHelpers::SignalData<void()>(7, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'frameRateChanged'
        QtMocHelpers::SignalData<void()>(8, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'labelAnchorsChanged'
        QtMocHelpers::SignalData<void()>(9, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'labelFrameChanged'
        QtMocHelpers::SignalData<void()>(10, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'labelX'
        QtMocHelpers::MethodData<qreal(int) const>(11, 2, QMC::AccessPublic, QMetaType::QReal, {{
            { QMetaType::Int, 12 },
        }}),
        // Method 'labelY'
        QtMocHelpers::MethodData<qreal(int) const>(13, 2, QMC::AccessPublic, QMetaType::QReal, {{
            { QMetaType::Int, 12 },
        }}),
        // Method 'labelOpacity'
        QtMocHelpers::MethodData<qreal(int) const>(14, 2, QMC::AccessPublic, QMetaType::QReal, {{
            { QMetaType::Int, 12 },
        }}),
        // Method 'orbitDelta'
        QtMocHelpers::MethodData<void(float, float)>(15, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::Float, 16 }, { QMetaType::Float, 17 },
        }}),
        // Method 'fling'
        QtMocHelpers::MethodData<void(float, float)>(18, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::Float, 19 }, { QMetaType::Float, 20 },
        }}),
        // Method 'rotate4D'
        QtMocHelpers::MethodData<void(float, float)>(21, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::Float, 16 }, { QMetaType::Float, 17 },
        }}),
        // Method 'twistZW'
        QtMocHelpers::MethodData<void(float)>(22, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::Float, 23 },
        }}),
        // Method 'pinchScale'
        QtMocHelpers::MethodData<void(float)>(24, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::Float, 25 },
        }}),
        // Method 'resetCamera'
        QtMocHelpers::MethodData<void()>(26, 2, QMC::AccessPublic, QMetaType::Void),
    };
    QtMocHelpers::UintData qt_properties {
        // property 'backend'
        QtMocHelpers::PropertyData<QObject*>(27, QMetaType::QObjectStar, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 0),
        // property 'accentColor'
        QtMocHelpers::PropertyData<QColor>(28, 0x80000000 | 29, QMC::DefaultPropertyFlags | QMC::Writable | QMC::EnumOrFlag | QMC::StdCppSet, 1),
        // property 'backgroundColor'
        QtMocHelpers::PropertyData<QColor>(30, 0x80000000 | 29, QMC::DefaultPropertyFlags | QMC::Writable | QMC::EnumOrFlag | QMC::StdCppSet, 2),
        // property 'yaw'
        QtMocHelpers::PropertyData<float>(31, QMetaType::Float, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 3),
        // property 'pitch'
        QtMocHelpers::PropertyData<float>(32, QMetaType::Float, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 3),
        // property 'zoom'
        QtMocHelpers::PropertyData<float>(33, QMetaType::Float, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 3),
        // property 'rotXW'
        QtMocHelpers::PropertyData<float>(34, QMetaType::Float, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 3),
        // property 'rotYW'
        QtMocHelpers::PropertyData<float>(35, QMetaType::Float, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 3),
        // property 'rotZW'
        QtMocHelpers::PropertyData<float>(36, QMetaType::Float, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 3),
        // property 'autoOrbit'
        QtMocHelpers::PropertyData<bool>(37, QMetaType::Bool, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 3),
        // property 'vertexCount'
        QtMocHelpers::PropertyData<int>(38, QMetaType::Int, QMC::DefaultPropertyFlags, 4),
        // property 'edgeCount'
        QtMocHelpers::PropertyData<int>(39, QMetaType::Int, QMC::DefaultPropertyFlags, 4),
        // property 'shaderStatus'
        QtMocHelpers::PropertyData<QString>(40, QMetaType::QString, QMC::DefaultPropertyFlags, 5),
        // property 'frameRate'
        QtMocHelpers::PropertyData<double>(41, QMetaType::Double, QMC::DefaultPropertyFlags, 6),
        // property 'labelAnchors'
        QtMocHelpers::PropertyData<QVariantList>(42, 0x80000000 | 43, QMC::DefaultPropertyFlags | QMC::Writable | QMC::EnumOrFlag | QMC::StdCppSet, 7),
        // property 'labelVertexCount'
        QtMocHelpers::PropertyData<int>(44, QMetaType::Int, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 7),
        // property 'labelFrame'
        QtMocHelpers::PropertyData<int>(45, QMetaType::Int, QMC::DefaultPropertyFlags, 8),
    };
    QtMocHelpers::UintData qt_enums {
    };
    return QtMocHelpers::metaObjectData<StageGlItem, qt_meta_tag_ZN11StageGlItemE_t>(QMC::MetaObjectFlag{}, qt_stringData,
            qt_methods, qt_properties, qt_enums);
}
Q_CONSTINIT const QMetaObject StageGlItem::staticMetaObject = { {
    QMetaObject::SuperData::link<QQuickFramebufferObject::staticMetaObject>(),
    qt_staticMetaObjectStaticContent<qt_meta_tag_ZN11StageGlItemE_t>.stringdata,
    qt_staticMetaObjectStaticContent<qt_meta_tag_ZN11StageGlItemE_t>.data,
    qt_static_metacall,
    nullptr,
    qt_staticMetaObjectRelocatingContent<qt_meta_tag_ZN11StageGlItemE_t>.metaTypes,
    nullptr
} };

void StageGlItem::qt_static_metacall(QObject *_o, QMetaObject::Call _c, int _id, void **_a)
{
    auto *_t = static_cast<StageGlItem *>(_o);
    if (_c == QMetaObject::InvokeMetaMethod) {
        switch (_id) {
        case 0: _t->backendChanged(); break;
        case 1: _t->accentColorChanged(); break;
        case 2: _t->backgroundColorChanged(); break;
        case 3: _t->cameraChanged(); break;
        case 4: _t->statsChanged(); break;
        case 5: _t->shaderStatusChanged(); break;
        case 6: _t->frameRateChanged(); break;
        case 7: _t->labelAnchorsChanged(); break;
        case 8: _t->labelFrameChanged(); break;
        case 9: { qreal _r = _t->labelX((*reinterpret_cast<std::add_pointer_t<int>>(_a[1])));
            if (_a[0]) *reinterpret_cast<qreal*>(_a[0]) = std::move(_r); }  break;
        case 10: { qreal _r = _t->labelY((*reinterpret_cast<std::add_pointer_t<int>>(_a[1])));
            if (_a[0]) *reinterpret_cast<qreal*>(_a[0]) = std::move(_r); }  break;
        case 11: { qreal _r = _t->labelOpacity((*reinterpret_cast<std::add_pointer_t<int>>(_a[1])));
            if (_a[0]) *reinterpret_cast<qreal*>(_a[0]) = std::move(_r); }  break;
        case 12: _t->orbitDelta((*reinterpret_cast<std::add_pointer_t<float>>(_a[1])),(*reinterpret_cast<std::add_pointer_t<float>>(_a[2]))); break;
        case 13: _t->fling((*reinterpret_cast<std::add_pointer_t<float>>(_a[1])),(*reinterpret_cast<std::add_pointer_t<float>>(_a[2]))); break;
        case 14: _t->rotate4D((*reinterpret_cast<std::add_pointer_t<float>>(_a[1])),(*reinterpret_cast<std::add_pointer_t<float>>(_a[2]))); break;
        case 15: _t->twistZW((*reinterpret_cast<std::add_pointer_t<float>>(_a[1]))); break;
        case 16: _t->pinchScale((*reinterpret_cast<std::add_pointer_t<float>>(_a[1]))); break;
        case 17: _t->resetCamera(); break;
        default: ;
        }
    }
    if (_c == QMetaObject::IndexOfMethod) {
        if (QtMocHelpers::indexOfMethod<void (StageGlItem::*)()>(_a, &StageGlItem::backendChanged, 0))
            return;
        if (QtMocHelpers::indexOfMethod<void (StageGlItem::*)()>(_a, &StageGlItem::accentColorChanged, 1))
            return;
        if (QtMocHelpers::indexOfMethod<void (StageGlItem::*)()>(_a, &StageGlItem::backgroundColorChanged, 2))
            return;
        if (QtMocHelpers::indexOfMethod<void (StageGlItem::*)()>(_a, &StageGlItem::cameraChanged, 3))
            return;
        if (QtMocHelpers::indexOfMethod<void (StageGlItem::*)()>(_a, &StageGlItem::statsChanged, 4))
            return;
        if (QtMocHelpers::indexOfMethod<void (StageGlItem::*)()>(_a, &StageGlItem::shaderStatusChanged, 5))
            return;
        if (QtMocHelpers::indexOfMethod<void (StageGlItem::*)()>(_a, &StageGlItem::frameRateChanged, 6))
            return;
        if (QtMocHelpers::indexOfMethod<void (StageGlItem::*)()>(_a, &StageGlItem::labelAnchorsChanged, 7))
            return;
        if (QtMocHelpers::indexOfMethod<void (StageGlItem::*)()>(_a, &StageGlItem::labelFrameChanged, 8))
            return;
    }
    if (_c == QMetaObject::ReadProperty) {
        void *_v = _a[0];
        switch (_id) {
        case 0: *reinterpret_cast<QObject**>(_v) = _t->backend(); break;
        case 1: *reinterpret_cast<QColor*>(_v) = _t->accentColor(); break;
        case 2: *reinterpret_cast<QColor*>(_v) = _t->backgroundColor(); break;
        case 3: *reinterpret_cast<float*>(_v) = _t->yaw(); break;
        case 4: *reinterpret_cast<float*>(_v) = _t->pitch(); break;
        case 5: *reinterpret_cast<float*>(_v) = _t->zoom(); break;
        case 6: *reinterpret_cast<float*>(_v) = _t->rotXW(); break;
        case 7: *reinterpret_cast<float*>(_v) = _t->rotYW(); break;
        case 8: *reinterpret_cast<float*>(_v) = _t->rotZW(); break;
        case 9: *reinterpret_cast<bool*>(_v) = _t->autoOrbit(); break;
        case 10: *reinterpret_cast<int*>(_v) = _t->vertexCount(); break;
        case 11: *reinterpret_cast<int*>(_v) = _t->edgeCount(); break;
        case 12: *reinterpret_cast<QString*>(_v) = _t->shaderStatus(); break;
        case 13: *reinterpret_cast<double*>(_v) = _t->frameRate(); break;
        case 14: *reinterpret_cast<QVariantList*>(_v) = _t->labelAnchors(); break;
        case 15: *reinterpret_cast<int*>(_v) = _t->labelVertexCount(); break;
        case 16: *reinterpret_cast<int*>(_v) = _t->labelFrame(); break;
        default: break;
        }
    }
    if (_c == QMetaObject::WriteProperty) {
        void *_v = _a[0];
        switch (_id) {
        case 0: _t->setBackend(*reinterpret_cast<QObject**>(_v)); break;
        case 1: _t->setAccentColor(*reinterpret_cast<QColor*>(_v)); break;
        case 2: _t->setBackgroundColor(*reinterpret_cast<QColor*>(_v)); break;
        case 3: _t->setYaw(*reinterpret_cast<float*>(_v)); break;
        case 4: _t->setPitch(*reinterpret_cast<float*>(_v)); break;
        case 5: _t->setZoom(*reinterpret_cast<float*>(_v)); break;
        case 6: _t->setRotXW(*reinterpret_cast<float*>(_v)); break;
        case 7: _t->setRotYW(*reinterpret_cast<float*>(_v)); break;
        case 8: _t->setRotZW(*reinterpret_cast<float*>(_v)); break;
        case 9: _t->setAutoOrbit(*reinterpret_cast<bool*>(_v)); break;
        case 14: _t->setLabelAnchors(*reinterpret_cast<QVariantList*>(_v)); break;
        case 15: _t->setLabelVertexCount(*reinterpret_cast<int*>(_v)); break;
        default: break;
        }
    }
}

const QMetaObject *StageGlItem::metaObject() const
{
    return QObject::d_ptr->metaObject ? QObject::d_ptr->dynamicMetaObject() : &staticMetaObject;
}

void *StageGlItem::qt_metacast(const char *_clname)
{
    if (!_clname) return nullptr;
    if (!strcmp(_clname, qt_staticMetaObjectStaticContent<qt_meta_tag_ZN11StageGlItemE_t>.strings))
        return static_cast<void*>(this);
    return QQuickFramebufferObject::qt_metacast(_clname);
}

int StageGlItem::qt_metacall(QMetaObject::Call _c, int _id, void **_a)
{
    _id = QQuickFramebufferObject::qt_metacall(_c, _id, _a);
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
        _id -= 17;
    }
    return _id;
}

// SIGNAL 0
void StageGlItem::backendChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 0, nullptr);
}

// SIGNAL 1
void StageGlItem::accentColorChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 1, nullptr);
}

// SIGNAL 2
void StageGlItem::backgroundColorChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 2, nullptr);
}

// SIGNAL 3
void StageGlItem::cameraChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 3, nullptr);
}

// SIGNAL 4
void StageGlItem::statsChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 4, nullptr);
}

// SIGNAL 5
void StageGlItem::shaderStatusChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 5, nullptr);
}

// SIGNAL 6
void StageGlItem::frameRateChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 6, nullptr);
}

// SIGNAL 7
void StageGlItem::labelAnchorsChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 7, nullptr);
}

// SIGNAL 8
void StageGlItem::labelFrameChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 8, nullptr);
}
QT_WARNING_POP

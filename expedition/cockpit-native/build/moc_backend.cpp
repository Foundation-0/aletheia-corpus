/****************************************************************************
** Meta object code from reading C++ file 'backend.h'
**
** Created by: The Qt Meta Object Compiler version 69 (Qt 6.12.0)
**
** WARNING! All changes made in this file will be lost!
*****************************************************************************/

#include "../src/backend.h"
#include <QtCore/qmetatype.h>

#include <QtCore/qtmochelpers.h>

#include <memory>


#include <QtCore/qxptype_traits.h>
#if !defined(Q_MOC_OUTPUT_REVISION)
#error "The header file 'backend.h' doesn't include <QObject>."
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
struct qt_meta_tag_ZN14CockpitBackendE_t {};
} // unnamed namespace

template <> constexpr inline auto CockpitBackend::qt_create_metaobjectdata<qt_meta_tag_ZN14CockpitBackendE_t>()
{
    namespace QMC = QtMocConstants;
    QtMocHelpers::StringRefStorage qt_stringData {
        "CockpitBackend",
        "sceneChanged",
        "",
        "layoutChanged",
        "wave33Changed",
        "hotQmlChanged",
        "telemetryChanged",
        "arenaUpdated",
        "policyBannerChanged",
        "stageLabelsChanged",
        "onDoorbellActivated",
        "refreshSystemTelemetry",
        "setActiveScene",
        "sceneId",
        "setPolytopeIndex",
        "idx",
        "setSteklovN",
        "n",
        "setKahlerGamma",
        "g",
        "setShowCoveringWitness",
        "v",
        "setShowShallowSplit",
        "refreshLiveReceipts",
        "switchLayoutMode",
        "mode",
        "applyLive",
        "assignSlice",
        "QVariantMap",
        "sliceId",
        "kind",
        "assignee",
        "note",
        "applyHotQmlSample",
        "sampleId",
        "clearHotQml",
        "triggerSuperwhisperToggle",
        "readSuperwhisperAndDispatch",
        "runVoiceCommand",
        "transcript",
        "recordTouchTelemetry",
        "f0",
        "f1",
        "f2",
        "f3",
        "label",
        "detail",
        "activeScene",
        "polytopeIndex",
        "steklovN",
        "kahlerGamma",
        "showCoveringWitness",
        "showShallowSplit",
        "layoutMode",
        "stageTitle",
        "stageSubtitle",
        "calloutText",
        "narrationText",
        "polytopeList",
        "QVariantList",
        "currentPolytope",
        "currentSteklov",
        "wave33Tracks",
        "swarmMessages",
        "swarmWorkers",
        "laneCounts",
        "totalTheorems",
        "certifiedTracks",
        "activeAuditTracks",
        "stageLabels",
        "stageLabelVertexCount",
        "hyprStatus",
        "hyprStatusOk",
        "hotQmlSource",
        "hotQmlGeneration",
        "hotQmlError",
        "hardwareSummary",
        "superwhisperSummary",
        "ipcSummary",
        "rssMiB",
        "telemetryCount",
        "lastPolicyBanner"
    };

    QtMocHelpers::UintData qt_methods {
        // Signal 'sceneChanged'
        QtMocHelpers::SignalData<void()>(1, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'layoutChanged'
        QtMocHelpers::SignalData<void()>(3, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'wave33Changed'
        QtMocHelpers::SignalData<void()>(4, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'hotQmlChanged'
        QtMocHelpers::SignalData<void()>(5, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'telemetryChanged'
        QtMocHelpers::SignalData<void()>(6, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'arenaUpdated'
        QtMocHelpers::SignalData<void()>(7, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'policyBannerChanged'
        QtMocHelpers::SignalData<void()>(8, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'stageLabelsChanged'
        QtMocHelpers::SignalData<void()>(9, 2, QMC::AccessPublic, QMetaType::Void),
        // Slot 'onDoorbellActivated'
        QtMocHelpers::SlotData<void()>(10, 2, QMC::AccessPrivate, QMetaType::Void),
        // Slot 'refreshSystemTelemetry'
        QtMocHelpers::SlotData<void()>(11, 2, QMC::AccessPrivate, QMetaType::Void),
        // Method 'setActiveScene'
        QtMocHelpers::MethodData<void(int)>(12, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::Int, 13 },
        }}),
        // Method 'setPolytopeIndex'
        QtMocHelpers::MethodData<void(int)>(14, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::Int, 15 },
        }}),
        // Method 'setSteklovN'
        QtMocHelpers::MethodData<void(int)>(16, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::Int, 17 },
        }}),
        // Method 'setKahlerGamma'
        QtMocHelpers::MethodData<void(double)>(18, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::Double, 19 },
        }}),
        // Method 'setShowCoveringWitness'
        QtMocHelpers::MethodData<void(bool)>(20, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::Bool, 21 },
        }}),
        // Method 'setShowShallowSplit'
        QtMocHelpers::MethodData<void(bool)>(22, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::Bool, 21 },
        }}),
        // Method 'refreshLiveReceipts'
        QtMocHelpers::MethodData<void()>(23, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'switchLayoutMode'
        QtMocHelpers::MethodData<void(const QString &, bool)>(24, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::QString, 25 }, { QMetaType::Bool, 26 },
        }}),
        // Method 'switchLayoutMode'
        QtMocHelpers::MethodData<void(const QString &)>(24, 2, QMC::AccessPublic | QMC::MethodCloned, QMetaType::Void, {{
            { QMetaType::QString, 25 },
        }}),
        // Method 'assignSlice'
        QtMocHelpers::MethodData<QVariantMap(const QString &, const QString &, const QString &, const QString &)>(27, 2, QMC::AccessPublic, 0x80000000 | 28, {{
            { QMetaType::QString, 29 }, { QMetaType::QString, 30 }, { QMetaType::QString, 31 }, { QMetaType::QString, 32 },
        }}),
        // Method 'applyHotQmlSample'
        QtMocHelpers::MethodData<void(int)>(33, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::Int, 34 },
        }}),
        // Method 'clearHotQml'
        QtMocHelpers::MethodData<void()>(35, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'triggerSuperwhisperToggle'
        QtMocHelpers::MethodData<void()>(36, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'readSuperwhisperAndDispatch'
        QtMocHelpers::MethodData<void()>(37, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'runVoiceCommand'
        QtMocHelpers::MethodData<QVariantMap(const QString &)>(38, 2, QMC::AccessPublic, 0x80000000 | 28, {{
            { QMetaType::QString, 39 },
        }}),
        // Method 'recordTouchTelemetry'
        QtMocHelpers::MethodData<void(int, float, float, float, float, const QString &, const QString &)>(40, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::Int, 30 }, { QMetaType::Float, 41 }, { QMetaType::Float, 42 }, { QMetaType::Float, 43 },
            { QMetaType::Float, 44 }, { QMetaType::QString, 45 }, { QMetaType::QString, 46 },
        }}),
    };
    QtMocHelpers::UintData qt_properties {
        // property 'activeScene'
        QtMocHelpers::PropertyData<int>(47, QMetaType::Int, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 0),
        // property 'polytopeIndex'
        QtMocHelpers::PropertyData<int>(48, QMetaType::Int, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 0),
        // property 'steklovN'
        QtMocHelpers::PropertyData<int>(49, QMetaType::Int, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 0),
        // property 'kahlerGamma'
        QtMocHelpers::PropertyData<double>(50, QMetaType::Double, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 0),
        // property 'showCoveringWitness'
        QtMocHelpers::PropertyData<bool>(51, QMetaType::Bool, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 0),
        // property 'showShallowSplit'
        QtMocHelpers::PropertyData<bool>(52, QMetaType::Bool, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 0),
        // property 'layoutMode'
        QtMocHelpers::PropertyData<QString>(53, QMetaType::QString, QMC::DefaultPropertyFlags, 1),
        // property 'stageTitle'
        QtMocHelpers::PropertyData<QString>(54, QMetaType::QString, QMC::DefaultPropertyFlags, 0),
        // property 'stageSubtitle'
        QtMocHelpers::PropertyData<QString>(55, QMetaType::QString, QMC::DefaultPropertyFlags, 0),
        // property 'calloutText'
        QtMocHelpers::PropertyData<QString>(56, QMetaType::QString, QMC::DefaultPropertyFlags, 0),
        // property 'narrationText'
        QtMocHelpers::PropertyData<QString>(57, QMetaType::QString, QMC::DefaultPropertyFlags, 0),
        // property 'polytopeList'
        QtMocHelpers::PropertyData<QVariantList>(58, 0x80000000 | 59, QMC::DefaultPropertyFlags | QMC::EnumOrFlag | QMC::Constant),
        // property 'currentPolytope'
        QtMocHelpers::PropertyData<QVariantMap>(60, 0x80000000 | 28, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'currentSteklov'
        QtMocHelpers::PropertyData<QVariantMap>(61, 0x80000000 | 28, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 0),
        // property 'wave33Tracks'
        QtMocHelpers::PropertyData<QVariantList>(62, 0x80000000 | 59, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 2),
        // property 'swarmMessages'
        QtMocHelpers::PropertyData<QVariantList>(63, 0x80000000 | 59, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 2),
        // property 'swarmWorkers'
        QtMocHelpers::PropertyData<QVariantList>(64, 0x80000000 | 59, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 2),
        // property 'laneCounts'
        QtMocHelpers::PropertyData<QVariantMap>(65, 0x80000000 | 28, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 2),
        // property 'totalTheorems'
        QtMocHelpers::PropertyData<int>(66, QMetaType::Int, QMC::DefaultPropertyFlags, 2),
        // property 'certifiedTracks'
        QtMocHelpers::PropertyData<int>(67, QMetaType::Int, QMC::DefaultPropertyFlags, 2),
        // property 'activeAuditTracks'
        QtMocHelpers::PropertyData<int>(68, QMetaType::Int, QMC::DefaultPropertyFlags, 2),
        // property 'stageLabels'
        QtMocHelpers::PropertyData<QVariantList>(69, 0x80000000 | 59, QMC::DefaultPropertyFlags | QMC::EnumOrFlag, 7),
        // property 'stageLabelVertexCount'
        QtMocHelpers::PropertyData<int>(70, QMetaType::Int, QMC::DefaultPropertyFlags, 7),
        // property 'hyprStatus'
        QtMocHelpers::PropertyData<QString>(71, QMetaType::QString, QMC::DefaultPropertyFlags, 1),
        // property 'hyprStatusOk'
        QtMocHelpers::PropertyData<bool>(72, QMetaType::Bool, QMC::DefaultPropertyFlags, 1),
        // property 'hotQmlSource'
        QtMocHelpers::PropertyData<QString>(73, QMetaType::QString, QMC::DefaultPropertyFlags, 3),
        // property 'hotQmlGeneration'
        QtMocHelpers::PropertyData<int>(74, QMetaType::Int, QMC::DefaultPropertyFlags, 3),
        // property 'hotQmlError'
        QtMocHelpers::PropertyData<QString>(75, QMetaType::QString, QMC::DefaultPropertyFlags, 3),
        // property 'hardwareSummary'
        QtMocHelpers::PropertyData<QString>(76, QMetaType::QString, QMC::DefaultPropertyFlags, 4),
        // property 'superwhisperSummary'
        QtMocHelpers::PropertyData<QString>(77, QMetaType::QString, QMC::DefaultPropertyFlags, 4),
        // property 'ipcSummary'
        QtMocHelpers::PropertyData<QString>(78, QMetaType::QString, QMC::DefaultPropertyFlags, 5),
        // property 'rssMiB'
        QtMocHelpers::PropertyData<double>(79, QMetaType::Double, QMC::DefaultPropertyFlags, 4),
        // property 'telemetryCount'
        QtMocHelpers::PropertyData<int>(80, QMetaType::Int, QMC::DefaultPropertyFlags, 4),
        // property 'lastPolicyBanner'
        QtMocHelpers::PropertyData<QString>(81, QMetaType::QString, QMC::DefaultPropertyFlags, 6),
    };
    QtMocHelpers::UintData qt_enums {
    };
    return QtMocHelpers::metaObjectData<CockpitBackend, qt_meta_tag_ZN14CockpitBackendE_t>(QMC::MetaObjectFlag{}, qt_stringData,
            qt_methods, qt_properties, qt_enums);
}
Q_CONSTINIT const QMetaObject CockpitBackend::staticMetaObject = { {
    QMetaObject::SuperData::link<QObject::staticMetaObject>(),
    qt_staticMetaObjectStaticContent<qt_meta_tag_ZN14CockpitBackendE_t>.stringdata,
    qt_staticMetaObjectStaticContent<qt_meta_tag_ZN14CockpitBackendE_t>.data,
    qt_static_metacall,
    nullptr,
    qt_staticMetaObjectRelocatingContent<qt_meta_tag_ZN14CockpitBackendE_t>.metaTypes,
    nullptr
} };

void CockpitBackend::qt_static_metacall(QObject *_o, QMetaObject::Call _c, int _id, void **_a)
{
    auto *_t = static_cast<CockpitBackend *>(_o);
    if (_c == QMetaObject::InvokeMetaMethod) {
        switch (_id) {
        case 0: _t->sceneChanged(); break;
        case 1: _t->layoutChanged(); break;
        case 2: _t->wave33Changed(); break;
        case 3: _t->hotQmlChanged(); break;
        case 4: _t->telemetryChanged(); break;
        case 5: _t->arenaUpdated(); break;
        case 6: _t->policyBannerChanged(); break;
        case 7: _t->stageLabelsChanged(); break;
        case 8: _t->onDoorbellActivated(); break;
        case 9: _t->refreshSystemTelemetry(); break;
        case 10: _t->setActiveScene((*reinterpret_cast<std::add_pointer_t<int>>(_a[1]))); break;
        case 11: _t->setPolytopeIndex((*reinterpret_cast<std::add_pointer_t<int>>(_a[1]))); break;
        case 12: _t->setSteklovN((*reinterpret_cast<std::add_pointer_t<int>>(_a[1]))); break;
        case 13: _t->setKahlerGamma((*reinterpret_cast<std::add_pointer_t<double>>(_a[1]))); break;
        case 14: _t->setShowCoveringWitness((*reinterpret_cast<std::add_pointer_t<bool>>(_a[1]))); break;
        case 15: _t->setShowShallowSplit((*reinterpret_cast<std::add_pointer_t<bool>>(_a[1]))); break;
        case 16: _t->refreshLiveReceipts(); break;
        case 17: _t->switchLayoutMode((*reinterpret_cast<std::add_pointer_t<QString>>(_a[1])),(*reinterpret_cast<std::add_pointer_t<bool>>(_a[2]))); break;
        case 18: _t->switchLayoutMode((*reinterpret_cast<std::add_pointer_t<QString>>(_a[1]))); break;
        case 19: { QVariantMap _r = _t->assignSlice((*reinterpret_cast<std::add_pointer_t<QString>>(_a[1])),(*reinterpret_cast<std::add_pointer_t<QString>>(_a[2])),(*reinterpret_cast<std::add_pointer_t<QString>>(_a[3])),(*reinterpret_cast<std::add_pointer_t<QString>>(_a[4])));
            if (_a[0]) *reinterpret_cast<QVariantMap*>(_a[0]) = std::move(_r); }  break;
        case 20: _t->applyHotQmlSample((*reinterpret_cast<std::add_pointer_t<int>>(_a[1]))); break;
        case 21: _t->clearHotQml(); break;
        case 22: _t->triggerSuperwhisperToggle(); break;
        case 23: _t->readSuperwhisperAndDispatch(); break;
        case 24: { QVariantMap _r = _t->runVoiceCommand((*reinterpret_cast<std::add_pointer_t<QString>>(_a[1])));
            if (_a[0]) *reinterpret_cast<QVariantMap*>(_a[0]) = std::move(_r); }  break;
        case 25: _t->recordTouchTelemetry((*reinterpret_cast<std::add_pointer_t<int>>(_a[1])),(*reinterpret_cast<std::add_pointer_t<float>>(_a[2])),(*reinterpret_cast<std::add_pointer_t<float>>(_a[3])),(*reinterpret_cast<std::add_pointer_t<float>>(_a[4])),(*reinterpret_cast<std::add_pointer_t<float>>(_a[5])),(*reinterpret_cast<std::add_pointer_t<QString>>(_a[6])),(*reinterpret_cast<std::add_pointer_t<QString>>(_a[7]))); break;
        default: ;
        }
    }
    if (_c == QMetaObject::IndexOfMethod) {
        if (QtMocHelpers::indexOfMethod<void (CockpitBackend::*)()>(_a, &CockpitBackend::sceneChanged, 0))
            return;
        if (QtMocHelpers::indexOfMethod<void (CockpitBackend::*)()>(_a, &CockpitBackend::layoutChanged, 1))
            return;
        if (QtMocHelpers::indexOfMethod<void (CockpitBackend::*)()>(_a, &CockpitBackend::wave33Changed, 2))
            return;
        if (QtMocHelpers::indexOfMethod<void (CockpitBackend::*)()>(_a, &CockpitBackend::hotQmlChanged, 3))
            return;
        if (QtMocHelpers::indexOfMethod<void (CockpitBackend::*)()>(_a, &CockpitBackend::telemetryChanged, 4))
            return;
        if (QtMocHelpers::indexOfMethod<void (CockpitBackend::*)()>(_a, &CockpitBackend::arenaUpdated, 5))
            return;
        if (QtMocHelpers::indexOfMethod<void (CockpitBackend::*)()>(_a, &CockpitBackend::policyBannerChanged, 6))
            return;
        if (QtMocHelpers::indexOfMethod<void (CockpitBackend::*)()>(_a, &CockpitBackend::stageLabelsChanged, 7))
            return;
    }
    if (_c == QMetaObject::ReadProperty) {
        void *_v = _a[0];
        switch (_id) {
        case 0: *reinterpret_cast<int*>(_v) = _t->activeScene(); break;
        case 1: *reinterpret_cast<int*>(_v) = _t->polytopeIndex(); break;
        case 2: *reinterpret_cast<int*>(_v) = _t->steklovN(); break;
        case 3: *reinterpret_cast<double*>(_v) = _t->kahlerGamma(); break;
        case 4: *reinterpret_cast<bool*>(_v) = _t->showCoveringWitness(); break;
        case 5: *reinterpret_cast<bool*>(_v) = _t->showShallowSplit(); break;
        case 6: *reinterpret_cast<QString*>(_v) = _t->layoutMode(); break;
        case 7: *reinterpret_cast<QString*>(_v) = _t->stageTitle(); break;
        case 8: *reinterpret_cast<QString*>(_v) = _t->stageSubtitle(); break;
        case 9: *reinterpret_cast<QString*>(_v) = _t->calloutText(); break;
        case 10: *reinterpret_cast<QString*>(_v) = _t->narrationText(); break;
        case 11: *reinterpret_cast<QVariantList*>(_v) = _t->polytopeList(); break;
        case 12: *reinterpret_cast<QVariantMap*>(_v) = _t->currentPolytope(); break;
        case 13: *reinterpret_cast<QVariantMap*>(_v) = _t->currentSteklov(); break;
        case 14: *reinterpret_cast<QVariantList*>(_v) = _t->wave33Tracks(); break;
        case 15: *reinterpret_cast<QVariantList*>(_v) = _t->swarmMessages(); break;
        case 16: *reinterpret_cast<QVariantList*>(_v) = _t->swarmWorkers(); break;
        case 17: *reinterpret_cast<QVariantMap*>(_v) = _t->laneCounts(); break;
        case 18: *reinterpret_cast<int*>(_v) = _t->totalTheorems(); break;
        case 19: *reinterpret_cast<int*>(_v) = _t->certifiedTracks(); break;
        case 20: *reinterpret_cast<int*>(_v) = _t->activeAuditTracks(); break;
        case 21: *reinterpret_cast<QVariantList*>(_v) = _t->stageLabels(); break;
        case 22: *reinterpret_cast<int*>(_v) = _t->stageLabelVertexCount(); break;
        case 23: *reinterpret_cast<QString*>(_v) = _t->hyprStatus(); break;
        case 24: *reinterpret_cast<bool*>(_v) = _t->hyprStatusOk(); break;
        case 25: *reinterpret_cast<QString*>(_v) = _t->hotQmlSource(); break;
        case 26: *reinterpret_cast<int*>(_v) = _t->hotQmlGeneration(); break;
        case 27: *reinterpret_cast<QString*>(_v) = _t->hotQmlError(); break;
        case 28: *reinterpret_cast<QString*>(_v) = _t->hardwareSummary(); break;
        case 29: *reinterpret_cast<QString*>(_v) = _t->superwhisperSummary(); break;
        case 30: *reinterpret_cast<QString*>(_v) = _t->ipcSummary(); break;
        case 31: *reinterpret_cast<double*>(_v) = _t->rssMiB(); break;
        case 32: *reinterpret_cast<int*>(_v) = _t->telemetryCount(); break;
        case 33: *reinterpret_cast<QString*>(_v) = _t->lastPolicyBanner(); break;
        default: break;
        }
    }
    if (_c == QMetaObject::WriteProperty) {
        void *_v = _a[0];
        switch (_id) {
        case 0: _t->setActiveScene(*reinterpret_cast<int*>(_v)); break;
        case 1: _t->setPolytopeIndex(*reinterpret_cast<int*>(_v)); break;
        case 2: _t->setSteklovN(*reinterpret_cast<int*>(_v)); break;
        case 3: _t->setKahlerGamma(*reinterpret_cast<double*>(_v)); break;
        case 4: _t->setShowCoveringWitness(*reinterpret_cast<bool*>(_v)); break;
        case 5: _t->setShowShallowSplit(*reinterpret_cast<bool*>(_v)); break;
        default: break;
        }
    }
}

const QMetaObject *CockpitBackend::metaObject() const
{
    return QObject::d_ptr->metaObject ? QObject::d_ptr->dynamicMetaObject() : &staticMetaObject;
}

void *CockpitBackend::qt_metacast(const char *_clname)
{
    if (!_clname) return nullptr;
    if (!strcmp(_clname, qt_staticMetaObjectStaticContent<qt_meta_tag_ZN14CockpitBackendE_t>.strings))
        return static_cast<void*>(this);
    return QObject::qt_metacast(_clname);
}

int CockpitBackend::qt_metacall(QMetaObject::Call _c, int _id, void **_a)
{
    _id = QObject::qt_metacall(_c, _id, _a);
    if (_id < 0)
        return _id;
    if (_c == QMetaObject::InvokeMetaMethod) {
        if (_id < 26)
            qt_static_metacall(this, _c, _id, _a);
        _id -= 26;
    }
    if (_c == QMetaObject::RegisterMethodArgumentMetaType) {
        if (_id < 26)
            *reinterpret_cast<QMetaType *>(_a[0]) = QMetaType();
        _id -= 26;
    }
    if (_c == QMetaObject::ReadProperty || _c == QMetaObject::WriteProperty
            || _c == QMetaObject::ResetProperty || _c == QMetaObject::BindableProperty
            || _c == QMetaObject::RegisterPropertyMetaType) {
        qt_static_metacall(this, _c, _id, _a);
        _id -= 34;
    }
    return _id;
}

// SIGNAL 0
void CockpitBackend::sceneChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 0, nullptr);
}

// SIGNAL 1
void CockpitBackend::layoutChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 1, nullptr);
}

// SIGNAL 2
void CockpitBackend::wave33Changed()
{
    QMetaObject::activate(this, &staticMetaObject, 2, nullptr);
}

// SIGNAL 3
void CockpitBackend::hotQmlChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 3, nullptr);
}

// SIGNAL 4
void CockpitBackend::telemetryChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 4, nullptr);
}

// SIGNAL 5
void CockpitBackend::arenaUpdated()
{
    QMetaObject::activate(this, &staticMetaObject, 5, nullptr);
}

// SIGNAL 6
void CockpitBackend::policyBannerChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 6, nullptr);
}

// SIGNAL 7
void CockpitBackend::stageLabelsChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 7, nullptr);
}
QT_WARNING_POP

/****************************************************************************
** Meta object code from reading C++ file 'terminal_item.h'
**
** Created by: The Qt Meta Object Compiler version 69 (Qt 6.12.0)
**
** WARNING! All changes made in this file will be lost!
*****************************************************************************/

#include "../src/terminal_item.h"
#include <QtCore/qmetatype.h>

#include <QtCore/qtmochelpers.h>

#include <memory>


#include <QtCore/qxptype_traits.h>
#if !defined(Q_MOC_OUTPUT_REVISION)
#error "The header file 'terminal_item.h' doesn't include <QObject>."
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
struct qt_meta_tag_ZN7console12TerminalItemE_t {};
} // unnamed namespace

template <> constexpr inline auto console::TerminalItem::qt_create_metaobjectdata<qt_meta_tag_ZN7console12TerminalItemE_t>()
{
    namespace QMC = QtMocConstants;
    QtMocHelpers::StringRefStorage qt_stringData {
        "console::TerminalItem",
        "commandChanged",
        "",
        "workingDirectoryChanged",
        "autoStartChanged",
        "fontSizeChanged",
        "fontFamilyChanged",
        "backgroundOpacityChanged",
        "colorSchemeChanged",
        "gridChanged",
        "scrollChanged",
        "runningChanged",
        "titleChanged",
        "selectionChanged",
        "modesChanged",
        "bellRang",
        "start",
        "restart",
        "zoomIn",
        "zoomOut",
        "resetZoom",
        "copySelection",
        "pasteClipboard",
        "pasteText",
        "text",
        "sendText",
        "sendShiftEnter",
        "clearTerminal",
        "scrollBy",
        "lines",
        "scrollToBottom",
        "clearSelection",
        "focusTerminal",
        "selectedText",
        "applyPendingResize",
        "command",
        "workingDirectory",
        "autoStart",
        "fontSize",
        "fontFamily",
        "backgroundOpacity",
        "colorScheme",
        "columns",
        "rows",
        "cellWidth",
        "cellHeight",
        "scrollOffset",
        "scrollbackLines",
        "scrollbackCapacity",
        "running",
        "exitCode",
        "title",
        "hasSelection",
        "altScreen"
    };

    QtMocHelpers::UintData qt_methods {
        // Signal 'commandChanged'
        QtMocHelpers::SignalData<void()>(1, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'workingDirectoryChanged'
        QtMocHelpers::SignalData<void()>(3, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'autoStartChanged'
        QtMocHelpers::SignalData<void()>(4, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'fontSizeChanged'
        QtMocHelpers::SignalData<void()>(5, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'fontFamilyChanged'
        QtMocHelpers::SignalData<void()>(6, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'backgroundOpacityChanged'
        QtMocHelpers::SignalData<void()>(7, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'colorSchemeChanged'
        QtMocHelpers::SignalData<void()>(8, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'gridChanged'
        QtMocHelpers::SignalData<void()>(9, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'scrollChanged'
        QtMocHelpers::SignalData<void()>(10, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'runningChanged'
        QtMocHelpers::SignalData<void()>(11, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'titleChanged'
        QtMocHelpers::SignalData<void()>(12, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'selectionChanged'
        QtMocHelpers::SignalData<void()>(13, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'modesChanged'
        QtMocHelpers::SignalData<void()>(14, 2, QMC::AccessPublic, QMetaType::Void),
        // Signal 'bellRang'
        QtMocHelpers::SignalData<void()>(15, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'start'
        QtMocHelpers::MethodData<bool()>(16, 2, QMC::AccessPublic, QMetaType::Bool),
        // Method 'restart'
        QtMocHelpers::MethodData<void()>(17, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'zoomIn'
        QtMocHelpers::MethodData<void()>(18, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'zoomOut'
        QtMocHelpers::MethodData<void()>(19, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'resetZoom'
        QtMocHelpers::MethodData<void()>(20, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'copySelection'
        QtMocHelpers::MethodData<void()>(21, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'pasteClipboard'
        QtMocHelpers::MethodData<void()>(22, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'pasteText'
        QtMocHelpers::MethodData<void(const QString &)>(23, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::QString, 24 },
        }}),
        // Method 'sendText'
        QtMocHelpers::MethodData<void(const QString &)>(25, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::QString, 24 },
        }}),
        // Method 'sendShiftEnter'
        QtMocHelpers::MethodData<void()>(26, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'clearTerminal'
        QtMocHelpers::MethodData<void()>(27, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'scrollBy'
        QtMocHelpers::MethodData<void(int)>(28, 2, QMC::AccessPublic, QMetaType::Void, {{
            { QMetaType::Int, 29 },
        }}),
        // Method 'scrollToBottom'
        QtMocHelpers::MethodData<void()>(30, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'clearSelection'
        QtMocHelpers::MethodData<void()>(31, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'focusTerminal'
        QtMocHelpers::MethodData<void()>(32, 2, QMC::AccessPublic, QMetaType::Void),
        // Method 'selectedText'
        QtMocHelpers::MethodData<QString() const>(33, 2, QMC::AccessPublic, QMetaType::QString),
        // Method 'applyPendingResize'
        QtMocHelpers::MethodData<void()>(34, 2, QMC::AccessPublic, QMetaType::Void),
    };
    QtMocHelpers::UintData qt_properties {
        // property 'command'
        QtMocHelpers::PropertyData<QString>(35, QMetaType::QString, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 0),
        // property 'workingDirectory'
        QtMocHelpers::PropertyData<QString>(36, QMetaType::QString, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 1),
        // property 'autoStart'
        QtMocHelpers::PropertyData<bool>(37, QMetaType::Bool, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 2),
        // property 'fontSize'
        QtMocHelpers::PropertyData<qreal>(38, QMetaType::QReal, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 3),
        // property 'fontFamily'
        QtMocHelpers::PropertyData<QString>(39, QMetaType::QString, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 4),
        // property 'backgroundOpacity'
        QtMocHelpers::PropertyData<qreal>(40, QMetaType::QReal, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 5),
        // property 'colorScheme'
        QtMocHelpers::PropertyData<QObject*>(41, QMetaType::QObjectStar, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 6),
        // property 'columns'
        QtMocHelpers::PropertyData<int>(42, QMetaType::Int, QMC::DefaultPropertyFlags, 7),
        // property 'rows'
        QtMocHelpers::PropertyData<int>(43, QMetaType::Int, QMC::DefaultPropertyFlags, 7),
        // property 'cellWidth'
        QtMocHelpers::PropertyData<qreal>(44, QMetaType::QReal, QMC::DefaultPropertyFlags, 7),
        // property 'cellHeight'
        QtMocHelpers::PropertyData<qreal>(45, QMetaType::QReal, QMC::DefaultPropertyFlags, 7),
        // property 'scrollOffset'
        QtMocHelpers::PropertyData<int>(46, QMetaType::Int, QMC::DefaultPropertyFlags | QMC::Writable | QMC::StdCppSet, 8),
        // property 'scrollbackLines'
        QtMocHelpers::PropertyData<int>(47, QMetaType::Int, QMC::DefaultPropertyFlags, 8),
        // property 'scrollbackCapacity'
        QtMocHelpers::PropertyData<int>(48, QMetaType::Int, QMC::DefaultPropertyFlags, 8),
        // property 'running'
        QtMocHelpers::PropertyData<bool>(49, QMetaType::Bool, QMC::DefaultPropertyFlags, 9),
        // property 'exitCode'
        QtMocHelpers::PropertyData<int>(50, QMetaType::Int, QMC::DefaultPropertyFlags, 9),
        // property 'title'
        QtMocHelpers::PropertyData<QString>(51, QMetaType::QString, QMC::DefaultPropertyFlags, 10),
        // property 'hasSelection'
        QtMocHelpers::PropertyData<bool>(52, QMetaType::Bool, QMC::DefaultPropertyFlags, 11),
        // property 'altScreen'
        QtMocHelpers::PropertyData<bool>(53, QMetaType::Bool, QMC::DefaultPropertyFlags, 12),
    };
    QtMocHelpers::UintData qt_enums {
    };
    return QtMocHelpers::metaObjectData<TerminalItem, qt_meta_tag_ZN7console12TerminalItemE_t>(QMC::MetaObjectFlag{}, qt_stringData,
            qt_methods, qt_properties, qt_enums);
}
Q_CONSTINIT const QMetaObject console::TerminalItem::staticMetaObject = { {
    QMetaObject::SuperData::link<QQuickPaintedItem::staticMetaObject>(),
    qt_staticMetaObjectStaticContent<qt_meta_tag_ZN7console12TerminalItemE_t>.stringdata,
    qt_staticMetaObjectStaticContent<qt_meta_tag_ZN7console12TerminalItemE_t>.data,
    qt_static_metacall,
    nullptr,
    qt_staticMetaObjectRelocatingContent<qt_meta_tag_ZN7console12TerminalItemE_t>.metaTypes,
    nullptr
} };

void console::TerminalItem::qt_static_metacall(QObject *_o, QMetaObject::Call _c, int _id, void **_a)
{
    auto *_t = static_cast<TerminalItem *>(_o);
    if (_c == QMetaObject::InvokeMetaMethod) {
        switch (_id) {
        case 0: _t->commandChanged(); break;
        case 1: _t->workingDirectoryChanged(); break;
        case 2: _t->autoStartChanged(); break;
        case 3: _t->fontSizeChanged(); break;
        case 4: _t->fontFamilyChanged(); break;
        case 5: _t->backgroundOpacityChanged(); break;
        case 6: _t->colorSchemeChanged(); break;
        case 7: _t->gridChanged(); break;
        case 8: _t->scrollChanged(); break;
        case 9: _t->runningChanged(); break;
        case 10: _t->titleChanged(); break;
        case 11: _t->selectionChanged(); break;
        case 12: _t->modesChanged(); break;
        case 13: _t->bellRang(); break;
        case 14: { bool _r = _t->start();
            if (_a[0]) *reinterpret_cast<bool*>(_a[0]) = std::move(_r); }  break;
        case 15: _t->restart(); break;
        case 16: _t->zoomIn(); break;
        case 17: _t->zoomOut(); break;
        case 18: _t->resetZoom(); break;
        case 19: _t->copySelection(); break;
        case 20: _t->pasteClipboard(); break;
        case 21: _t->pasteText((*reinterpret_cast<std::add_pointer_t<QString>>(_a[1]))); break;
        case 22: _t->sendText((*reinterpret_cast<std::add_pointer_t<QString>>(_a[1]))); break;
        case 23: _t->sendShiftEnter(); break;
        case 24: _t->clearTerminal(); break;
        case 25: _t->scrollBy((*reinterpret_cast<std::add_pointer_t<int>>(_a[1]))); break;
        case 26: _t->scrollToBottom(); break;
        case 27: _t->clearSelection(); break;
        case 28: _t->focusTerminal(); break;
        case 29: { QString _r = _t->selectedText();
            if (_a[0]) *reinterpret_cast<QString*>(_a[0]) = std::move(_r); }  break;
        case 30: _t->applyPendingResize(); break;
        default: ;
        }
    }
    if (_c == QMetaObject::IndexOfMethod) {
        if (QtMocHelpers::indexOfMethod<void (TerminalItem::*)()>(_a, &TerminalItem::commandChanged, 0))
            return;
        if (QtMocHelpers::indexOfMethod<void (TerminalItem::*)()>(_a, &TerminalItem::workingDirectoryChanged, 1))
            return;
        if (QtMocHelpers::indexOfMethod<void (TerminalItem::*)()>(_a, &TerminalItem::autoStartChanged, 2))
            return;
        if (QtMocHelpers::indexOfMethod<void (TerminalItem::*)()>(_a, &TerminalItem::fontSizeChanged, 3))
            return;
        if (QtMocHelpers::indexOfMethod<void (TerminalItem::*)()>(_a, &TerminalItem::fontFamilyChanged, 4))
            return;
        if (QtMocHelpers::indexOfMethod<void (TerminalItem::*)()>(_a, &TerminalItem::backgroundOpacityChanged, 5))
            return;
        if (QtMocHelpers::indexOfMethod<void (TerminalItem::*)()>(_a, &TerminalItem::colorSchemeChanged, 6))
            return;
        if (QtMocHelpers::indexOfMethod<void (TerminalItem::*)()>(_a, &TerminalItem::gridChanged, 7))
            return;
        if (QtMocHelpers::indexOfMethod<void (TerminalItem::*)()>(_a, &TerminalItem::scrollChanged, 8))
            return;
        if (QtMocHelpers::indexOfMethod<void (TerminalItem::*)()>(_a, &TerminalItem::runningChanged, 9))
            return;
        if (QtMocHelpers::indexOfMethod<void (TerminalItem::*)()>(_a, &TerminalItem::titleChanged, 10))
            return;
        if (QtMocHelpers::indexOfMethod<void (TerminalItem::*)()>(_a, &TerminalItem::selectionChanged, 11))
            return;
        if (QtMocHelpers::indexOfMethod<void (TerminalItem::*)()>(_a, &TerminalItem::modesChanged, 12))
            return;
        if (QtMocHelpers::indexOfMethod<void (TerminalItem::*)()>(_a, &TerminalItem::bellRang, 13))
            return;
    }
    if (_c == QMetaObject::ReadProperty) {
        void *_v = _a[0];
        switch (_id) {
        case 0: *reinterpret_cast<QString*>(_v) = _t->command(); break;
        case 1: *reinterpret_cast<QString*>(_v) = _t->workingDirectory(); break;
        case 2: *reinterpret_cast<bool*>(_v) = _t->autoStart(); break;
        case 3: *reinterpret_cast<qreal*>(_v) = _t->fontSize(); break;
        case 4: *reinterpret_cast<QString*>(_v) = _t->fontFamily(); break;
        case 5: *reinterpret_cast<qreal*>(_v) = _t->backgroundOpacity(); break;
        case 6: *reinterpret_cast<QObject**>(_v) = _t->colorScheme(); break;
        case 7: *reinterpret_cast<int*>(_v) = _t->columns(); break;
        case 8: *reinterpret_cast<int*>(_v) = _t->rows(); break;
        case 9: *reinterpret_cast<qreal*>(_v) = _t->cellWidth(); break;
        case 10: *reinterpret_cast<qreal*>(_v) = _t->cellHeight(); break;
        case 11: *reinterpret_cast<int*>(_v) = _t->scrollOffset(); break;
        case 12: *reinterpret_cast<int*>(_v) = _t->scrollbackLines(); break;
        case 13: *reinterpret_cast<int*>(_v) = _t->scrollbackCapacity(); break;
        case 14: *reinterpret_cast<bool*>(_v) = _t->running(); break;
        case 15: *reinterpret_cast<int*>(_v) = _t->exitCode(); break;
        case 16: *reinterpret_cast<QString*>(_v) = _t->title(); break;
        case 17: *reinterpret_cast<bool*>(_v) = _t->hasSelection(); break;
        case 18: *reinterpret_cast<bool*>(_v) = _t->altScreen(); break;
        default: break;
        }
    }
    if (_c == QMetaObject::WriteProperty) {
        void *_v = _a[0];
        switch (_id) {
        case 0: _t->setCommand(*reinterpret_cast<QString*>(_v)); break;
        case 1: _t->setWorkingDirectory(*reinterpret_cast<QString*>(_v)); break;
        case 2: _t->setAutoStart(*reinterpret_cast<bool*>(_v)); break;
        case 3: _t->setFontSize(*reinterpret_cast<qreal*>(_v)); break;
        case 4: _t->setFontFamily(*reinterpret_cast<QString*>(_v)); break;
        case 5: _t->setBackgroundOpacity(*reinterpret_cast<qreal*>(_v)); break;
        case 6: _t->setColorScheme(*reinterpret_cast<QObject**>(_v)); break;
        case 11: _t->setScrollOffset(*reinterpret_cast<int*>(_v)); break;
        default: break;
        }
    }
}

const QMetaObject *console::TerminalItem::metaObject() const
{
    return QObject::d_ptr->metaObject ? QObject::d_ptr->dynamicMetaObject() : &staticMetaObject;
}

void *console::TerminalItem::qt_metacast(const char *_clname)
{
    if (!_clname) return nullptr;
    if (!strcmp(_clname, qt_staticMetaObjectStaticContent<qt_meta_tag_ZN7console12TerminalItemE_t>.strings))
        return static_cast<void*>(this);
    return QQuickPaintedItem::qt_metacast(_clname);
}

int console::TerminalItem::qt_metacall(QMetaObject::Call _c, int _id, void **_a)
{
    _id = QQuickPaintedItem::qt_metacall(_c, _id, _a);
    if (_id < 0)
        return _id;
    if (_c == QMetaObject::InvokeMetaMethod) {
        if (_id < 31)
            qt_static_metacall(this, _c, _id, _a);
        _id -= 31;
    }
    if (_c == QMetaObject::RegisterMethodArgumentMetaType) {
        if (_id < 31)
            *reinterpret_cast<QMetaType *>(_a[0]) = QMetaType();
        _id -= 31;
    }
    if (_c == QMetaObject::ReadProperty || _c == QMetaObject::WriteProperty
            || _c == QMetaObject::ResetProperty || _c == QMetaObject::BindableProperty
            || _c == QMetaObject::RegisterPropertyMetaType) {
        qt_static_metacall(this, _c, _id, _a);
        _id -= 19;
    }
    return _id;
}

// SIGNAL 0
void console::TerminalItem::commandChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 0, nullptr);
}

// SIGNAL 1
void console::TerminalItem::workingDirectoryChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 1, nullptr);
}

// SIGNAL 2
void console::TerminalItem::autoStartChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 2, nullptr);
}

// SIGNAL 3
void console::TerminalItem::fontSizeChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 3, nullptr);
}

// SIGNAL 4
void console::TerminalItem::fontFamilyChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 4, nullptr);
}

// SIGNAL 5
void console::TerminalItem::backgroundOpacityChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 5, nullptr);
}

// SIGNAL 6
void console::TerminalItem::colorSchemeChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 6, nullptr);
}

// SIGNAL 7
void console::TerminalItem::gridChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 7, nullptr);
}

// SIGNAL 8
void console::TerminalItem::scrollChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 8, nullptr);
}

// SIGNAL 9
void console::TerminalItem::runningChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 9, nullptr);
}

// SIGNAL 10
void console::TerminalItem::titleChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 10, nullptr);
}

// SIGNAL 11
void console::TerminalItem::selectionChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 11, nullptr);
}

// SIGNAL 12
void console::TerminalItem::modesChanged()
{
    QMetaObject::activate(this, &staticMetaObject, 12, nullptr);
}

// SIGNAL 13
void console::TerminalItem::bellRang()
{
    QMetaObject::activate(this, &staticMetaObject, 13, nullptr);
}
QT_WARNING_POP

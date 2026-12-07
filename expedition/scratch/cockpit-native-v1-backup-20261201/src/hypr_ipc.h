#pragma once

#include <QJsonArray>
#include <QJsonObject>
#include <QString>
#include <QStringList>

namespace cockpit {

struct DetectedDualScreen {
    QString primaryOutput = QStringLiteral("eDP-1");
    QString padOutput = QStringLiteral("DP-3");
    QString primaryDesc;
    QString padDesc;
    bool primaryActive = true;
    bool padActive = false;
    int primaryWidth = 3840;
    int primaryHeight = 2160;
    int padWidth = 3840;
    int padHeight = 1100;
    int rounding = 0;
    QStringList touchDevices;
    QStringList stylusDevices;
    QString hyprSocketPath;
};

class HyprIpc {
public:
    // Discovers $XDG_RUNTIME_DIR/hypr/<HYPRLAND_INSTANCE_SIGNATURE>/.socket.sock
    static QString discoverSocketPath();

    // Direct POSIX AF_UNIX SOCK_STREAM query to Hyprland (zero fork/exec).
    static bool queryRaw(const QString &socketPath, const QByteArray &command, QByteArray *replyOut,
                         QString *errorOut = nullptr, int timeoutMs = 400);

    static DetectedDualScreen inspectHardware(const QString &socketPath = {});

    // Generates exact Hyprland UNIX socket commands for Mode A / Mode B / Single.
    // ZERO edits to ~/.config/hypr/*; strictly runtime-reversible!
    static QStringList buildModeCommands(const DetectedDualScreen &hw, const QString &mode,
                                         const QString &stageAppClass = QStringLiteral("cockpit-stage"));

    // Executes Mode A/B/single directly over Hyprland's AF_UNIX socket (or dry-run preview).
    static QJsonObject applyMode(const QString &mode, bool dryRun = true,
                                 const QString &socketPath = {},
                                 const QString &stateFileOverride = {});
};

}  // namespace cockpit

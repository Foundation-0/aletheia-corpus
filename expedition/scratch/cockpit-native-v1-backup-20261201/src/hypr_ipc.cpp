#include "hypr_ipc.h"

#include <QDateTime>
#include <QDir>
#include <QFile>
#include <QFileInfo>
#include <QJsonDocument>
#include <QSaveFile>

#include <cerrno>
#include <cstring>
#include <sys/socket.h>
#include <sys/time.h>
#include <sys/un.h>
#include <unistd.h>

namespace cockpit {

QString HyprIpc::discoverSocketPath() {
    QString runtimeDir = qEnvironmentVariable("XDG_RUNTIME_DIR");
    if (runtimeDir.isEmpty())
        runtimeDir = QStringLiteral("/run/user/%1").arg(static_cast<qulonglong>(::getuid()));

    const QString sig = qEnvironmentVariable("HYPRLAND_INSTANCE_SIGNATURE");
    if (!sig.isEmpty()) {
        const QString direct = runtimeDir + QStringLiteral("/hypr/") + sig + QStringLiteral("/.socket.sock");
        if (QFileInfo::exists(direct))
            return direct;
    }

    QDir hyprDir(runtimeDir + QStringLiteral("/hypr"));
    if (!hyprDir.exists())
        return {};

    const auto entries = hyprDir.entryInfoList(QDir::Dirs | QDir::NoDotAndDotDot, QDir::Time);
    for (const auto &info : entries) {
        const QString sock = info.absoluteFilePath() + QStringLiteral("/.socket.sock");
        if (QFileInfo::exists(sock))
            return sock;
    }
    return {};
}

bool HyprIpc::queryRaw(const QString &socketPath, const QByteArray &command, QByteArray *replyOut,
                       QString *errorOut, int timeoutMs) {
    if (socketPath.isEmpty()) {
        if (errorOut) *errorOut = QStringLiteral("Hyprland UNIX socket not found");
        return false;
    }
    const QByteArray pathBytes = socketPath.toUtf8();
    if (static_cast<size_t>(pathBytes.size()) >= sizeof(sockaddr_un::sun_path)) {
        if (errorOut) *errorOut = QStringLiteral("Hyprland socket path exceeds sun_path");
        return false;
    }

    int fd = ::socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd < 0) {
        if (errorOut) *errorOut = QStringLiteral("socket() failed: %1").arg(QString::fromLocal8Bit(std::strerror(errno)));
        return false;
    }

    struct timeval tv {};
    tv.tv_sec = timeoutMs / 1000;
    tv.tv_usec = (timeoutMs % 1000) * 1000;
    ::setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
    ::setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));

    struct sockaddr_un addr {};
    addr.sun_family = AF_UNIX;
    std::memcpy(addr.sun_path, pathBytes.constData(), static_cast<size_t>(pathBytes.size()) + 1);

    if (::connect(fd, reinterpret_cast<struct sockaddr *>(&addr), sizeof(addr)) != 0) {
        if (errorOut) *errorOut = QStringLiteral("connect(%1) failed: %2").arg(socketPath, QString::fromLocal8Bit(std::strerror(errno)));
        ::close(fd);
        return false;
    }

    const char *ptr = command.constData();
    ssize_t rem = command.size();
    while (rem > 0) {
        ssize_t sent = ::send(fd, ptr, static_cast<size_t>(rem), MSG_NOSIGNAL);
        if (sent <= 0) {
            if (errorOut) *errorOut = QStringLiteral("send() failed");
            ::close(fd);
            return false;
        }
        ptr += sent;
        rem -= sent;
    }

    QByteArray reply;
    char buf[16384];
    while (true) {
        ssize_t n = ::recv(fd, buf, sizeof(buf), 0);
        if (n <= 0) break;
        reply.append(buf, static_cast<int>(n));
        if (reply.size() > 2 * 1024 * 1024) break;
    }
    ::close(fd);
    if (replyOut) *replyOut = reply;
    return true;
}

DetectedDualScreen HyprIpc::inspectHardware(const QString &socketPath) {
    DetectedDualScreen hw;
    hw.hyprSocketPath = socketPath.isEmpty() ? discoverSocketPath() : socketPath;
    if (hw.hyprSocketPath.isEmpty())
        return hw;

    QByteArray rawMons;
    if (queryRaw(hw.hyprSocketPath, QByteArrayLiteral("j/monitors all"), &rawMons)) {
        const auto doc = QJsonDocument::fromJson(rawMons);
        if (doc.isArray()) {
            for (const auto &v : doc.array()) {
                const auto o = v.toObject();
                const QString name = o.value(QStringLiteral("name")).toString();
                const QString desc = o.value(QStringLiteral("description")).toString();
                const int w = o.value(QStringLiteral("width")).toInt();
                const int h = o.value(QStringLiteral("height")).toInt();
                const bool disabled = o.value(QStringLiteral("disabled")).toBool(false);
                if (name.startsWith(QStringLiteral("eDP"))) {
                    hw.primaryOutput = name;
                    hw.primaryDesc = desc;
                    hw.primaryWidth = w > 0 ? w : 3840;
                    hw.primaryHeight = h > 0 ? h : 2160;
                    hw.primaryActive = !disabled;
                } else if (h == 1100 || h == 550 || desc.contains(QStringLiteral("0x085F"), Qt::CaseInsensitive) ||
                           name == QStringLiteral("DP-3")) {
                    hw.padOutput = name;
                    hw.padDesc = desc;
                    hw.padWidth = w > 0 ? w : 3840;
                    hw.padHeight = h > 0 ? h : 1100;
                    hw.padActive = !disabled;
                }
            }
        }
    }

    QByteArray rawDevs;
    if (queryRaw(hw.hyprSocketPath, QByteArrayLiteral("j/devices"), &rawDevs)) {
        const auto doc = QJsonDocument::fromJson(rawDevs);
        if (doc.isObject()) {
            const auto obj = doc.object();
            for (const auto &t : obj.value(QStringLiteral("touch")).toArray()) {
                const QString nm = t.toObject().value(QStringLiteral("name")).toString();
                if (!nm.isEmpty()) hw.touchDevices.append(nm);
            }
            for (const auto &s : obj.value(QStringLiteral("tablets")).toArray()) {
                const QString nm = s.toObject().value(QStringLiteral("name")).toString();
                if (!nm.isEmpty()) hw.stylusDevices.append(nm);
            }
        }
    }

    QByteArray rawRound;
    if (queryRaw(hw.hyprSocketPath, QByteArrayLiteral("j/getoption decoration:rounding"), &rawRound)) {
        const auto doc = QJsonDocument::fromJson(rawRound);
        if (doc.isObject()) {
            const int r = doc.object().value(QStringLiteral("int")).toInt(0);
            if (r >= 0 && r <= 32) hw.rounding = r;
        }
    }

    return hw;
}

QStringList HyprIpc::buildModeCommands(const DetectedDualScreen &hw, const QString &mode,
                                       const QString &stageAppClass) {
    const QString m = mode.trimmed().toUpper();
    QStringList cmds;
    // Always preserve primary OLED native EDID (3840x2160@60 scale 2 -> 1920x1080 logical) — never disable eDP-1!
    const QString edpOn = QStringLiteral("keyword monitor %1,3840x2160@60,0x0,2").arg(hw.primaryOutput);
    const QString padOn = QStringLiteral("keyword monitor %1,3840x1100@60,0x1080,2").arg(hw.padOutput);
    const QString padOff = QStringLiteral("keyword monitor %1,disable").arg(hw.padOutput);

    if (m == QStringLiteral("A") || m == QStringLiteral("MODE_A")) {
        // Mode A: Stage-Top (eDP-1 ws 1) + Command-Pad (DP-3 ws 19)
        cmds << edpOn
             << padOn
             << QStringLiteral("dispatch moveworkspacetomonitor 1 %1").arg(hw.primaryOutput)
             << QStringLiteral("dispatch moveworkspacetomonitor 19 %1").arg(hw.padOutput)
             << QStringLiteral("dispatch movetoworkspacesilent 1,class:^(%1)$").arg(stageAppClass)
             << QStringLiteral("dispatch movetoworkspacesilent 19,class:^(aletheia-deck)$");
    } else if (m == QStringLiteral("B") || m == QStringLiteral("MODE_B")) {
        // Mode B: Work-Top (eDP-1 ws 1 unobstructed terminal/Lean) + Compact Touch Stage (DP-3 ws 19)
        cmds << edpOn
             << padOn
             << QStringLiteral("dispatch moveworkspacetomonitor 1 %1").arg(hw.primaryOutput)
             << QStringLiteral("dispatch moveworkspacetomonitor 19 %1").arg(hw.padOutput)
             << QStringLiteral("dispatch movetoworkspacesilent 19,class:^(%1)$").arg(stageAppClass);
    } else {
        // Single OLED mode (thermal/battery safe, honoring aletheion-therm-display-guard)
        cmds << edpOn
             << padOff
             << QStringLiteral("dispatch movetoworkspacesilent 1,class:^(%1)$").arg(stageAppClass);
    }
    return cmds;
}

static void updateAletheionManualOverride(const QString &overrideValue, const QString &lastMode,
                                          const QString &stateFileOverride) {
    QString statePath = stateFileOverride;
    if (statePath.isEmpty()) {
        QString xdg = qEnvironmentVariable("XDG_STATE_HOME");
        if (xdg.isEmpty()) xdg = QDir::homePath() + QStringLiteral("/.local/state");
        statePath = xdg + QStringLiteral("/aletheion/display_guard.json");
    }
    QFileInfo fi(statePath);
    if (fi.isSymLink()) return;
    QDir().mkpath(fi.absolutePath());

    QJsonObject obj;
    QFile in(statePath);
    if (in.open(QIODevice::ReadOnly)) {
        const auto doc = QJsonDocument::fromJson(in.read(65536));
        if (doc.isObject()) obj = doc.object();
        in.close();
    }
    obj.insert(QStringLiteral("schema"), QStringLiteral("aletheion-display-guard-state/v1"));
    obj.insert(QStringLiteral("manual_override"), overrideValue);
    obj.insert(QStringLiteral("last_mode"), lastMode);
    obj.insert(QStringLiteral("updated_utc"), QDateTime::currentDateTimeUtc().toString(Qt::ISODate));

    QSaveFile out(statePath);
    if (out.open(QIODevice::WriteOnly)) {
        out.write(QJsonDocument(obj).toJson(QJsonDocument::Indented));
        out.commit();
    }
}

QJsonObject HyprIpc::applyMode(const QString &mode, bool dryRun,
                               const QString &socketPath,
                               const QString &stateFileOverride) {
    const DetectedDualScreen hw = inspectHardware(socketPath);
    const QString m = mode.trimmed().toUpper();
    const QStringList cmds = buildModeCommands(hw, m);

    QJsonArray results;
    bool allOk = true;
    for (const QString &cmd : cmds) {
        QJsonObject item;
        item.insert(QStringLiteral("cmd"), cmd);
        if (dryRun) {
            item.insert(QStringLiteral("dry_run"), true);
            item.insert(QStringLiteral("ok"), true);
        } else {
            QByteArray reply;
            QString err;
            const bool ok = queryRaw(hw.hyprSocketPath, cmd.toUtf8(), &reply, &err);
            item.insert(QStringLiteral("ok"), ok);
            item.insert(QStringLiteral("reply"), QString::fromUtf8(reply).trimmed());
            if (!err.isEmpty()) item.insert(QStringLiteral("error"), err);
            if (!ok) allOk = false;
        }
        results.append(item);
    }

    if (!dryRun && allOk) {
        if (m == QStringLiteral("SINGLE")) {
            updateAletheionManualOverride(QStringLiteral("pin-off"), QStringLiteral("single"), stateFileOverride);
        } else {
            updateAletheionManualOverride(QStringLiteral("pin-on"), QStringLiteral("dual"), stateFileOverride);
        }
    }

    QJsonObject report;
    report.insert(QStringLiteral("ok"), allOk);
    report.insert(QStringLiteral("dry_run"), dryRun);
    report.insert(QStringLiteral("mode"), m);
    report.insert(QStringLiteral("primary_output"), hw.primaryOutput);
    report.insert(QStringLiteral("pad_output"), hw.padOutput);
    report.insert(QStringLiteral("hypr_socket"), hw.hyprSocketPath);
    report.insert(QStringLiteral("config_hypr_mutated"), false);
    report.insert(QStringLiteral("commands"), results);
    return report;
}

}  // namespace cockpit

#include "stage_gl_item.h"
#include "backend.h"
#include "shm_arena.h"

#include <QElapsedTimer>
#include <QMatrix4x4>
#include <QOpenGLBuffer>
#include <QOpenGLFramebufferObject>
#include <QOpenGLFramebufferObjectFormat>
#include <QOpenGLFunctions>
#include <QOpenGLShaderProgram>
#include <QOpenGLVertexArrayObject>
#include <QQuickOpenGLUtils>
#include <QQuickWindow>

#include <algorithm>
#include <cmath>
#include <cstring>
#include <vector>

namespace {

static const char *kDefaultVertexGlsl = R"GLSL(
#version 330 core
layout(location = 0) in vec4 aPos4;
layout(location = 1) in vec4 aColorSize;

uniform mat4 uMvp;
uniform float uRotXW;
uniform float uRotYW;
uniform float uRotZW;
uniform float uTime;
uniform float uPointScale;
uniform float uEdgePass;
uniform vec3 uAccent;

out vec3 vColor;
out float vDepth;
out float vEdgePass;

void main() {
    vec4 p = aPos4;

    // 4D rotations in the XW, YW, ZW planes.
    float cx = cos(uRotXW), sx = sin(uRotXW);
    p.xw = vec2(p.x * cx - p.w * sx, p.x * sx + p.w * cx);
    float cy = cos(uRotYW), sy = sin(uRotYW);
    p.yw = vec2(p.y * cy - p.w * sy, p.y * sy + p.w * cy);
    float cz = cos(uRotZW), sz = sin(uRotZW);
    p.zw = vec2(p.z * cz - p.w * sz, p.z * sz + p.w * cz);

    // Stereographic 4D -> 3D projection from S^3: x / (2.6 - w), rescaled to unit size.
    vec3 p3 = p.xyz * (2.2 / max(0.6, 2.6 - p.w));

    gl_Position = uMvp * vec4(p3, 1.0);
    float depthFactor = clamp(1.45 - gl_Position.w * 0.22, 0.55, 1.6);
    gl_PointSize = clamp(aColorSize.w * uPointScale * depthFactor, 2.0, 40.0);

    float accentPulse = 0.06 * sin(uTime * 2.2 + p.w * 3.0);
    vColor = mix(aColorSize.rgb, uAccent, clamp(0.06 + accentPulse, 0.0, 0.2));
    vDepth = depthFactor;
    vEdgePass = uEdgePass;
}
)GLSL";

static const char *kDefaultFragmentGlsl = R"GLSL(
#version 330 core
in vec3 vColor;
in float vDepth;
in float vEdgePass;

out vec4 fragColor;

void main() {
    if (vEdgePass > 0.5) {
        // Bright glowing edges, depth-cued.
        fragColor = vec4(vColor * (0.75 + 0.45 * vDepth), clamp(0.45 + 0.35 * vDepth, 0.0, 0.95));
        return;
    }
    // Crisp radial-glow circular points.
    float r = length(gl_PointCoord - vec2(0.5));
    if (r > 0.5) discard;
    float core = 1.0 - smoothstep(0.10, 0.24, r);
    float halo = exp(-r * r * 22.0);
    vec3 col = vColor * (0.55 + 0.9 * halo) + vec3(0.9) * core * 0.55;
    float a = clamp(core + 0.85 * halo * (1.0 - smoothstep(0.38, 0.5, r)), 0.0, 1.0);
    fragColor = vec4(col, a);
}
)GLSL";

// Static backdrop (coordinate axes + horizon/latitude rings) so depth is immediately legible.
static const char *kGridVertexGlsl = R"GLSL(
#version 330 core
layout(location = 0) in vec4 aPos;
layout(location = 1) in vec4 aCol;
uniform mat4 uMvp;
out vec4 vCol;
void main() {
    gl_Position = uMvp * vec4(aPos.xyz, 1.0);
    vCol = aCol;
}
)GLSL";

static const char *kGridFragmentGlsl = R"GLSL(
#version 330 core
in vec4 vCol;
out vec4 fragColor;
void main() { fragColor = vCol; }
)GLSL";

static std::vector<float> buildBackdrop(int *lineVertexCount) {
    std::vector<float> v;  // (x,y,z,1, r,g,b,a) per vertex, GL_LINES
    auto push = [&v](float x, float y, float z, float r, float g, float b, float a) {
        v.insert(v.end(), {x, y, z, 1.0f, r, g, b, a});
    };
    constexpr float kTau = 6.28318530718f;
    const int segs = 96;
    // Horizon floor rings (y = -1.25) + equatorial great circle + two meridians of the S^2 shell.
    for (int ring = 1; ring <= 4; ++ring) {
        const float rad = 0.55f * static_cast<float>(ring);
        const float a = 0.22f - 0.035f * static_cast<float>(ring);
        for (int k = 0; k < segs; ++k) {
            const float t0 = kTau * k / segs, t1 = kTau * (k + 1) / segs;
            push(rad * std::cos(t0), -1.25f, rad * std::sin(t0), 0.30f, 0.55f, 0.95f, a);
            push(rad * std::cos(t1), -1.25f, rad * std::sin(t1), 0.30f, 0.55f, 0.95f, a);
        }
    }
    for (int k = 0; k < segs; ++k) {
        const float t0 = kTau * k / segs, t1 = kTau * (k + 1) / segs;
        const float c0 = std::cos(t0), s0 = std::sin(t0), c1 = std::cos(t1), s1 = std::sin(t1);
        const float R = 1.35f;
        push(R * c0, 0.0f, R * s0, 0.45f, 0.65f, 1.0f, 0.16f);
        push(R * c1, 0.0f, R * s1, 0.45f, 0.65f, 1.0f, 0.16f);
        push(R * c0, R * s0, 0.0f, 0.45f, 0.65f, 1.0f, 0.08f);
        push(R * c1, R * s1, 0.0f, 0.45f, 0.65f, 1.0f, 0.08f);
        push(0.0f, R * s0, R * c0, 0.45f, 0.65f, 1.0f, 0.08f);
        push(0.0f, R * s1, R * c1, 0.45f, 0.65f, 1.0f, 0.08f);
    }
    // Radial floor spokes.
    for (int k = 0; k < 12; ++k) {
        const float t = kTau * k / 12;
        push(0.0f, -1.25f, 0.0f, 0.30f, 0.55f, 0.95f, 0.10f);
        push(2.2f * std::cos(t), -1.25f, 2.2f * std::sin(t), 0.30f, 0.55f, 0.95f, 0.0f);
    }
    // XYZ axes: coral X, emerald Y, azure Z.
    push(-1.6f, 0, 0, 1.0f, 0.45f, 0.40f, 0.05f); push(1.6f, 0, 0, 1.0f, 0.45f, 0.40f, 0.45f);
    push(0, -1.25f, 0, 0.35f, 1.0f, 0.6f, 0.05f); push(0, 1.6f, 0, 0.35f, 1.0f, 0.6f, 0.45f);
    push(0, 0, -1.6f, 0.4f, 0.7f, 1.0f, 0.05f);   push(0, 0, 1.6f, 0.4f, 0.7f, 1.0f, 0.45f);
    *lineVertexCount = static_cast<int>(v.size() / 8);
    return v;
}

class StageGlRenderer : public QQuickFramebufferObject::Renderer, protected QOpenGLFunctions {
public:
    StageGlRenderer() {
        initializeOpenGLFunctions();
        m_clock.start();
        compileProgram(QString::fromLatin1(kDefaultVertexGlsl), QString::fromLatin1(kDefaultFragmentGlsl), true);

        m_gridProgram = new QOpenGLShaderProgram();
        if (!(m_gridProgram->addShaderFromSourceCode(QOpenGLShader::Vertex, QString::fromLatin1(kGridVertexGlsl)) &&
              m_gridProgram->addShaderFromSourceCode(QOpenGLShader::Fragment, QString::fromLatin1(kGridFragmentGlsl)) &&
              m_gridProgram->link())) {
            delete m_gridProgram;
            m_gridProgram = nullptr;
        }

        // Core profile requires a bound VAO for every draw call.
        m_vao.create();
        m_gridVao.create();

        const std::vector<float> grid = buildBackdrop(&m_gridVertexCount);
        if (m_gridVao.isCreated() && m_gridProgram) {
            QOpenGLVertexArrayObject::Binder bind(&m_gridVao);
            m_gridVbo.create();
            m_gridVbo.bind();
            m_gridVbo.allocate(grid.data(), static_cast<int>(grid.size() * sizeof(float)));
            m_gridProgram->enableAttributeArray(0);
            m_gridProgram->enableAttributeArray(1);
            m_gridProgram->setAttributeBuffer(0, GL_FLOAT, 0, 4, 8 * sizeof(float));
            m_gridProgram->setAttributeBuffer(1, GL_FLOAT, 4 * sizeof(float), 4, 8 * sizeof(float));
        }

        GLfloat range[2] = {1.0f, 1.0f};
        glGetFloatv(GL_ALIASED_LINE_WIDTH_RANGE, range);
        m_maxLineWidth = range[1];
        while (glGetError() != GL_NO_ERROR) {}
    }

    ~StageGlRenderer() override {
        delete m_program;
        delete m_gridProgram;
        m_vbo.destroy();
        m_ebo.destroy();
        m_gridVbo.destroy();
        m_vao.destroy();
        m_gridVao.destroy();
    }

    QOpenGLFramebufferObject *createFramebufferObject(const QSize &size) override {
        QOpenGLFramebufferObjectFormat fmt;
        fmt.setAttachment(QOpenGLFramebufferObject::CombinedDepthStencil);
        fmt.setSamples(4);
        return new QOpenGLFramebufferObject(size, fmt);
    }

    void synchronize(QQuickFramebufferObject *item) override {
        auto *glItem = static_cast<StageGlItem *>(item);
        m_window = glItem->window();
        m_accent = glItem->accentColor();
        m_bg = glItem->backgroundColor();
        m_yaw = glItem->yaw();
        m_pitch = glItem->pitch();
        m_zoom = glItem->zoom();
        m_rotXW = glItem->rotXW();
        m_rotYW = glItem->rotYW();
        m_rotZW = glItem->rotZW();
        m_autoOrbit = glItem->autoOrbit();

        CockpitBackend *backend = glItem->typedBackend();
        cockpit::CockpitArena *arena = backend ? backend->arenaPtr() : nullptr;
        if (!arena) {
            glItem->reportRenderStats(static_cast<int>(m_cpuVerts.size()),
                                      static_cast<int>(m_cpuEdges.size() / 2),
                                      backend ? QStringLiteral("no-arena") : QStringLiteral("no-backend"));
            return;
        }

        const uint64_t arenaGen = arena->generation.load(std::memory_order_acquire);
        const uint64_t arenaShaderGen = arena->shader_gen.load(std::memory_order_acquire);

        if (arenaGen != m_uploadedGen || m_cpuVerts.empty()) {
            if (StageGlItem::snapshotArenaGeometry(arena, &m_cpuVerts, &m_cpuEdges)) {
                m_uploadedGen = arenaGen;
                m_gpuDirty = true;
            }
        }

        if (arenaShaderGen != m_compiledShaderGen && arenaShaderGen > 0) {
            QString vSrc, fSrc;
            for (int tries = 0; tries < 64; ++tries) {
                const uint64_t s0 = arena->seqlock.load(std::memory_order_acquire);
                if (s0 & 1ULL) continue;
                vSrc = (arena->vert_shader_len > 0)
                           ? QString::fromUtf8(arena->vert_shader, static_cast<int>(std::min(arena->vert_shader_len, cockpit::kMaxShaderBytes - 1)))
                           : QString::fromLatin1(kDefaultVertexGlsl);
                fSrc = (arena->frag_shader_len > 0)
                           ? QString::fromUtf8(arena->frag_shader, static_cast<int>(std::min(arena->frag_shader_len, cockpit::kMaxShaderBytes - 1)))
                           : QString::fromLatin1(kDefaultFragmentGlsl);
                const uint64_t s1 = arena->seqlock.load(std::memory_order_acquire);
                if (s0 == s1) {
                    m_pendingVertGlsl = vSrc;
                    m_pendingFragGlsl = fSrc;
                    m_shaderDirty = true;
                    m_compiledShaderGen = arenaShaderGen;
                    break;
                }
            }
        }

        glItem->reportRenderStats(static_cast<int>(m_cpuVerts.size()),
                                  static_cast<int>(m_cpuEdges.size() / 2),
                                  m_shaderStatus);
    }

    void render() override {
        if (m_shaderDirty) {
            m_shaderDirty = false;
            compileProgram(m_pendingVertGlsl, m_pendingFragGlsl, false);
        }
        if (m_gpuDirty) {
            uploadBuffers();
            m_gpuDirty = false;
        }

        const QSize fboSize = framebufferObject()->size();
        glViewport(0, 0, fboSize.width(), fboSize.height());
        // Deep obsidian-navy: blend the theme background toward navy so it is never pure black.
        const float br = 0.35f * m_bg.redF() + 0.65f * 0.035f;
        const float bgc = 0.35f * m_bg.greenF() + 0.65f * 0.055f;
        const float bb = 0.35f * m_bg.blueF() + 0.65f * 0.105f;
        glClearColor(br, bgc, bb, 1.0f);
        glDepthMask(GL_TRUE);
        glClear(GL_COLOR_BUFFER_BIT | GL_DEPTH_BUFFER_BIT);

        glEnable(GL_DEPTH_TEST);
        glDepthFunc(GL_LEQUAL);
        glEnable(GL_BLEND);
        glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
        glEnable(0x8642);  // GL_PROGRAM_POINT_SIZE
        glDisable(GL_CULL_FACE);

        const float elapsed = static_cast<float>(m_clock.elapsed()) * 0.001f;
        const float aspect = fboSize.height() > 0 ? static_cast<float>(fboSize.width()) / static_cast<float>(fboSize.height()) : 1.0f;

        QMatrix4x4 proj;
        proj.perspective(42.0f, aspect, 0.1f, 40.0f);
        QMatrix4x4 view;
        view.translate(0.0f, 0.0f, -4.4f / std::clamp(m_zoom, 0.35f, 3.5f));
        view.rotate(m_pitch * 57.29578f, 1.0f, 0.0f, 0.0f);
        view.rotate((m_yaw + (m_autoOrbit ? elapsed * 0.28f : 0.0f)) * 57.29578f, 0.0f, 1.0f, 0.0f);
        const QMatrix4x4 mvp = proj * view;

        // Backdrop rings/axes (no depth writes).
        if (m_gridProgram && m_gridVao.isCreated() && m_gridVertexCount > 0) {
            glDepthMask(GL_FALSE);
            setLineWidth(1.0f);
            m_gridProgram->bind();
            m_gridProgram->setUniformValue("uMvp", mvp);
            QOpenGLVertexArrayObject::Binder bind(&m_gridVao);
            glDrawArrays(GL_LINES, 0, m_gridVertexCount);
            m_gridProgram->release();
            glDepthMask(GL_TRUE);
        }

        if (m_program && m_program->isLinked() && !m_cpuVerts.empty() && m_vao.isCreated()) {
            m_program->bind();
            m_program->setUniformValue("uMvp", mvp);
            m_program->setUniformValue("uRotXW", m_rotXW + (m_autoOrbit ? elapsed * 0.22f : 0.0f));
            m_program->setUniformValue("uRotYW", m_rotYW + (m_autoOrbit ? elapsed * 0.15f : 0.0f));
            m_program->setUniformValue("uRotZW", m_rotZW);
            m_program->setUniformValue("uTime", elapsed);
            m_program->setUniformValue("uPointScale", std::clamp(static_cast<float>(fboSize.height()) / 620.0f, 0.8f, 2.4f));
            m_program->setUniformValue("uAccent", QVector3D(m_accent.redF(), m_accent.greenF(), m_accent.blueF()));

            QOpenGLVertexArrayObject::Binder bind(&m_vao);

            // Pass 1: glowing edges.
            if (!m_cpuEdges.empty()) {
                m_program->setUniformValue("uEdgePass", 1.0f);
                glDepthMask(GL_FALSE);
                setLineWidth(2.0f);
                glDrawElements(GL_LINES, static_cast<GLsizei>(m_cpuEdges.size()), GL_UNSIGNED_INT, nullptr);
                setLineWidth(1.0f);
                glDepthMask(GL_TRUE);
            }

            // Pass 2: radial-glow vertices / witnesses.
            m_program->setUniformValue("uEdgePass", 0.0f);
            glDrawArrays(GL_POINTS, 0, static_cast<GLsizei>(m_cpuVerts.size()));
            m_program->release();
        }

        glDisable(GL_DEPTH_TEST);
        glDisable(GL_BLEND);
        glDisable(0x8642);
        QQuickOpenGLUtils::resetOpenGLState();

        if (m_autoOrbit) update();
    }

private:
    void setLineWidth(float w) {
        glLineWidth(std::min(w, std::max(1.0f, m_maxLineWidth)));
    }

    void compileProgram(const QString &vertSrc, const QString &fragSrc, bool isDefault) {
        auto *prog = new QOpenGLShaderProgram();
        prog->bindAttributeLocation("aPos4", 0);
        prog->bindAttributeLocation("aColorSize", 1);
        bool ok = prog->addShaderFromSourceCode(QOpenGLShader::Vertex, vertSrc) &&
                  prog->addShaderFromSourceCode(QOpenGLShader::Fragment, fragSrc) &&
                  prog->link();
        if (ok) {
            delete m_program;
            m_program = prog;
            m_shaderStatus = isDefault ? QStringLiteral("default")
                                       : QStringLiteral("hot-glsl-gen-%1").arg(static_cast<qulonglong>(m_compiledShaderGen));
        } else {
            // Fail-closed: keep previously compiled valid program, surface exact error.
            m_shaderStatus = QStringLiteral("shader-compile-error: %1").arg(prog->log().left(160).simplified());
            delete prog;
        }
    }

    void uploadBuffers() {
        if (!m_vao.isCreated()) return;
        QOpenGLVertexArrayObject::Binder bind(&m_vao);
        if (!m_vbo.isCreated()) {
            m_vbo.create();
            m_vbo.setUsagePattern(QOpenGLBuffer::DynamicDraw);
        }
        m_vbo.bind();
        m_vbo.allocate(m_cpuVerts.data(), static_cast<int>(m_cpuVerts.size() * sizeof(cockpit::Vertex4D)));
        // Fixed attribute locations 0/1 (bound before link), so hot-swapped programs share the VAO layout.
        glEnableVertexAttribArray(0);
        glEnableVertexAttribArray(1);
        glVertexAttribPointer(0, 4, GL_FLOAT, GL_FALSE, sizeof(cockpit::Vertex4D), nullptr);
        glVertexAttribPointer(1, 4, GL_FLOAT, GL_FALSE, sizeof(cockpit::Vertex4D),
                              reinterpret_cast<const void *>(4 * sizeof(float)));

        if (!m_ebo.isCreated()) {
            m_ebo.create();
            m_ebo.setUsagePattern(QOpenGLBuffer::DynamicDraw);
        }
        m_ebo.bind();  // element binding is VAO state
        if (!m_cpuEdges.empty()) {
            m_ebo.allocate(m_cpuEdges.data(), static_cast<int>(m_cpuEdges.size() * sizeof(uint32_t)));
        }
    }

    QOpenGLShaderProgram *m_program = nullptr;
    QOpenGLShaderProgram *m_gridProgram = nullptr;
    QOpenGLVertexArrayObject m_vao;
    QOpenGLVertexArrayObject m_gridVao;
    QOpenGLBuffer m_vbo{QOpenGLBuffer::VertexBuffer};
    QOpenGLBuffer m_ebo{QOpenGLBuffer::IndexBuffer};
    QOpenGLBuffer m_gridVbo{QOpenGLBuffer::VertexBuffer};
    int m_gridVertexCount = 0;
    float m_maxLineWidth = 1.0f;
    QQuickWindow *m_window = nullptr;
    QElapsedTimer m_clock;

    std::vector<cockpit::Vertex4D> m_cpuVerts;
    std::vector<uint32_t> m_cpuEdges;
    uint64_t m_uploadedGen = 0;
    uint64_t m_compiledShaderGen = 0;
    bool m_gpuDirty = false;
    bool m_shaderDirty = false;
    QString m_pendingVertGlsl;
    QString m_pendingFragGlsl;
    QString m_shaderStatus = QStringLiteral("default");

    QColor m_accent = QColor(QStringLiteral("#FFD60A"));
    QColor m_bg = QColor(QStringLiteral("#0a1020"));
    float m_yaw = 0.52f;
    float m_pitch = 0.30f;
    float m_zoom = 1.0f;
    float m_rotXW = 0.35f;
    float m_rotYW = 0.22f;
    float m_rotZW = 0.10f;
    bool m_autoOrbit = true;
};

}  // namespace

StageGlItem::StageGlItem(QQuickItem *parent) : QQuickFramebufferObject(parent) {
    setMirrorVertically(true);
    setAcceptedMouseButtons(Qt::LeftButton | Qt::RightButton);
}

QQuickFramebufferObject::Renderer *StageGlItem::createRenderer() const {
    return new StageGlRenderer();
}

QObject *StageGlItem::backend() const {
    return m_backend;
}

void StageGlItem::setBackend(QObject *b) {
    auto *typed = qobject_cast<CockpitBackend *>(b);
    if (m_backend == typed) return;
    if (m_backend) {
        disconnect(m_backend, nullptr, this, nullptr);
    }
    m_backend = typed;
    if (m_backend) {
        connect(m_backend, &CockpitBackend::arenaUpdated, this, [this] { refreshStatsFromArena(); update(); });
        connect(m_backend, &CockpitBackend::sceneChanged, this, [this] { update(); });
    }
    refreshStatsFromArena();
    emit backendChanged();
    update();
}

bool StageGlItem::snapshotArenaGeometry(const cockpit::CockpitArena *arena,
                                        std::vector<cockpit::Vertex4D> *verts,
                                        std::vector<uint32_t> *edges) {
    if (!arena || !verts || !edges) return false;
    // Lock-free seqlock read from the POSIX mmap arena.
    for (int tries = 0; tries < 64; ++tries) {
        const uint64_t s0 = arena->seqlock.load(std::memory_order_acquire);
        if (s0 & 1ULL) continue;
        const uint32_t slotIdx = arena->active_geom_slot & 1u;
        const cockpit::GeometrySlot &slot = arena->geom[slotIdx];
        const uint32_t vc = std::min(slot.vertex_count, cockpit::kMaxVertices);
        uint32_t ec = std::min(slot.edge_index_count, cockpit::kMaxEdgeIndices) & ~1u;
        verts->resize(vc);
        edges->resize(ec);
        if (vc > 0) std::memcpy(verts->data(), slot.vertices, static_cast<size_t>(vc) * sizeof(cockpit::Vertex4D));
        if (ec > 0) std::memcpy(edges->data(), slot.edge_indices, static_cast<size_t>(ec) * sizeof(uint32_t));
        const uint64_t s1 = arena->seqlock.load(std::memory_order_acquire);
        if (s0 == s1) {
            // Drop any out-of-range index pairs so the GPU never reads past the VBO.
            size_t w = 0;
            for (size_t i = 0; i + 1 < edges->size(); i += 2) {
                if ((*edges)[i] < vc && (*edges)[i + 1] < vc) {
                    (*edges)[w++] = (*edges)[i];
                    (*edges)[w++] = (*edges)[i + 1];
                }
            }
            edges->resize(w);
            return true;
        }
    }
    return false;
}

void StageGlItem::refreshStatsFromArena() {
    cockpit::CockpitArena *arena = m_backend ? m_backend->arenaPtr() : nullptr;
    if (!arena) return;
    std::vector<cockpit::Vertex4D> v;
    std::vector<uint32_t> e;
    if (snapshotArenaGeometry(arena, &v, &e)) {
        reportRenderStats(static_cast<int>(v.size()), static_cast<int>(e.size() / 2), m_shaderStatus);
    }
}

void StageGlItem::setAccentColor(const QColor &c) {
    if (m_accentColor == c) return;
    m_accentColor = c;
    emit accentColorChanged();
    update();
}

void StageGlItem::setBackgroundColor(const QColor &c) {
    if (m_backgroundColor == c) return;
    m_backgroundColor = c;
    emit backgroundColorChanged();
    update();
}

void StageGlItem::setYaw(float v) {
    m_yaw = v;
    emit cameraChanged();
    update();
}

void StageGlItem::setPitch(float v) {
    m_pitch = std::clamp(v, -1.45f, 1.45f);
    emit cameraChanged();
    update();
}

void StageGlItem::setZoom(float v) {
    m_zoom = std::clamp(v, 0.35f, 3.5f);
    emit cameraChanged();
    update();
}

void StageGlItem::setRotXW(float v) {
    m_rotXW = v;
    emit cameraChanged();
    update();
}

void StageGlItem::setRotYW(float v) {
    m_rotYW = v;
    emit cameraChanged();
    update();
}

void StageGlItem::setRotZW(float v) {
    m_rotZW = v;
    emit cameraChanged();
    update();
}

void StageGlItem::setAutoOrbit(bool v) {
    if (m_autoOrbit == v) return;
    m_autoOrbit = v;
    emit cameraChanged();
    update();
}

void StageGlItem::orbitDelta(float dx, float dy) {
    m_yaw += dx * 0.0085f;
    m_pitch = std::clamp(m_pitch + dy * 0.0085f, -1.45f, 1.45f);
    emit cameraChanged();
    if (m_backend) {
        m_backend->recordTouchTelemetry(cockpit::TELEM_TOUCH_ORBIT, m_yaw, m_pitch, m_rotXW, m_zoom,
                                        QStringLiteral("orbit"), QStringLiteral("touch-drag"));
    }
    update();
}

void StageGlItem::pinchScale(float factor) {
    m_zoom = std::clamp(m_zoom * factor, 0.35f, 3.5f);
    emit cameraChanged();
    if (m_backend) {
        m_backend->recordTouchTelemetry(cockpit::TELEM_PINCH_ZOOM, m_zoom, factor, 0.0f, 0.0f,
                                        QStringLiteral("pinch"), QStringLiteral("touch-pinch"));
    }
    update();
}

void StageGlItem::resetCamera() {
    m_yaw = 0.52f;
    m_pitch = 0.30f;
    m_zoom = 1.0f;
    m_rotXW = 0.35f;
    m_rotYW = 0.22f;
    m_rotZW = 0.10f;
    emit cameraChanged();
    update();
}

void StageGlItem::reportRenderStats(int verts, int edges, const QString &shaderStatus) {
    bool sc = false;
    if (m_vertexCount != verts || m_edgeCount != edges) {
        m_vertexCount = verts;
        m_edgeCount = edges;
        sc = true;
    }
    if (sc) {
        QMetaObject::invokeMethod(this, &StageGlItem::statsChanged, Qt::QueuedConnection);
    }
    if (m_shaderStatus != shaderStatus) {
        m_shaderStatus = shaderStatus;
        QMetaObject::invokeMethod(this, &StageGlItem::shaderStatusChanged, Qt::QueuedConnection);
    }
}

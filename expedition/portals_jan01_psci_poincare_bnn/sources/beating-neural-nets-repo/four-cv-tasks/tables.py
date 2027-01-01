"""A filterable Chinese-language view of results/all.json."""

import csv
import json

names = dict(
    whole="整图原十视图",
    one="单视图合并镜像",
    oriented="单视图保留方向",
    pooled="局部特征平均",
    prior="训练集平均图",
    local="局部 Fisher",
    hog="整图 HOG + 颜色",
    cnn_grid="CNN 输出压至相同网格",
    cnn="CNN",
    with_truth="有真值时的插值参照",
    local_hog="局部 HOG + 颜色",
    ordinary="窗口中心分类，普通 ridge",
    weighted="窗口中心分类，加权 ridge",
    compressed="窗口中心分类，加权并量化",
)


def name(k):
    if k in names:
        return names[k]
    for suf, ch in dict(
        raw="不校准",
        context="加整图上下文",
        swap="打乱位置",
        hard3="加权并量化",
        hard="加权 ridge",
        base="普通 ridge",
        cosine="余弦匹配",
        supervised="在训练字母表上再做监督学习",
    ).items():
        if k.endswith("_" + suf):
            return name(k[: -(len(suf) + 1)]) + "，" + ch
    raise KeyError(k)


measures = {
    "miou": "mIoU（满分 100）",
    "pixel_acc": "有效像素准确率 %",
    "order": "左右排序 %",
    "both": "左右两处类名都对 %",
    "mae": "平均绝对误差 m",
    "rmse": "平均逐图 RMSE m",
    "pooled_rmse": "全像素 RMSE m",
    "absrel": "绝对相对误差",
    "delta": "δ₁（满分 1）",
}


def rows(d):
    for k, label in [("fashion", "服饰分类"), ("omni", "单例手写识别")]:
        task = d[k]
        for model, v in task["methods"].items():
            yield label, "标准测试", name(model), "Top‑1 %", v["accuracy"], task["n"]
    for label, groups in [
        ("CamVid 分割", d["camvid"]),
        ("验证帧补充检查", d["exploratory_val"]),
        ("NYU 深度", {"all": d["nyu"]["all"], **d["nyu"]["by_scene_type"]}),
    ]:
        for group, task in groups.items():
            g = "全部" if group == "all" else group
            for model, summary in task["methods"].items():
                for metric, v in summary.items():
                    if metric in measures:
                        yield label, g, name(model), measures[metric], v, task["n"]
    for model, v in d["timing"].items():
        for metric in ("p50_ms", "p95_ms"):
            yield "单张分割耗时", "预热后", name(model), metric, v[metric], v["n"]


if __name__ == "__main__":
    with open("scores.csv", "x", encoding="utf-8-sig") as f:
        w = csv.writer(f)
        w.writerow(["问题", "图片范围", "怎么做", "指标", "实测值", "图片数"])
        for *keys, n, count in rows(json.load(open("results/all.json"))):
            w.writerow([*keys, round(n, 6), count])

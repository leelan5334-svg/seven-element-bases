# 七元素极值加法基的直径

**Diameters of extremal seven-element integer additive bases** · 2026-12-28 复核版

在整数中取七个不同的数，恰取 $h$ 项相加，允许重复。从 0 开始能连续覆盖最多整数的集合称为极值基。候选集可以有负数，也不强制含 0。

对每个 $h\ge2$，极值集合族及其直径谱都非空且有限。每一个极值基的直径 $D$ 满足

$$
\frac{h^5}{93312}<D\le6h^5 .
$$

特别地，所有极值基都包含在 $[-6h^5,6h^5]$ 中。这个界适用于每一个最优解。各阶的精确最优长度和直径列表仍待确定。

| 阅读目的 | 入口 |
|---|---|
| 看结论和背景 | [中文摘要](RESULTS.md) · [英文研究稿](problems/Nathanson19/output/pdf/seven-bases.pdf) |
| 核对原题 | [独立 Lean 题面与结论](problems/Nathanson19/lean/Specification.lean) · [论文源文件](problems/Nathanson19/paper/seven-bases.tex) |
| 复现 | [本轮复核](VERIFY.md) · [原版复现实验](problems/Nathanson19/README.md) · [数据来源](problems/Nathanson19/SOURCES.md) |
| 继续研究 | [问题边界、下一步和判定标准](RESEARCH.md) |

在仓库根目录执行 `python -B -X utf8 tools/check_package.py` 可离线核对清单与两个 26 阶例子。一般证明使用 Lean 4.36.0，另有 84 项具名声明的检查程序复验。

本工作推进了 [Nathanson 问题 19](https://arxiv.org/abs/2605.26425v3) 的整数版本。既有数据、许可证和改动见 [SOURCES.md](problems/Nathanson19/SOURCES.md)。研究、证明和软件工作有 AI 参与。这里不主张已完成一般情形、通过同行评审或获得首创性认定。

## 使用许可与署名

原创代码和 Lean 证明采用 [Apache-2.0](LICENSE)，原创论文、图表与说明采用 [CC BY 4.0](legal/CC-BY-4.0.txt)。两者都允许商用、修改和再分发。第三方材料沿用原许可。

> [seven-element-bases](https://github.com/leelan5334-svg/seven-element-bases) · 七元素极值加法基的直径 · 未修改

改编时请将“未修改”换成“已修改”并简述改动。参见[署名示例与第三方来源](ATTRIBUTION.md)、[代码署名声明](NOTICE)和[引用信息](CITATION.cff)。

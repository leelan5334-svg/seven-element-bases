# 复核记录与复现

2026-12-28 从原复核版归档的新目录重建。此仓库的 [problems/Nathanson19](problems/Nathanson19) 保持原有 55 个被登记文件及其清单。输入归档的 SHA-256 为 `acd48c15125442e3756a4c26524cb7ff5281856a407c8be5230870ee157eb361`。

| 核对项 | 结果 |
|---|---|
| 编译与题面 | 26 个 Lean 文件，84 项公理报告。独立题面直接给出非空、有限和直径界 |
| 证明导出 | 72,271,350 字节，SHA-256 为 `63a926806c888353bd8c77391fa10f7e531d35fec4aa92740292948eac7c7a45` |
| 正反对照 | 六个程序接受同一份正确导出，六个程序均拒绝临时副本中损坏的定理。原始文件未改动 |
| 表格复算 | 直接读取英文稿 22 行，复算 202 阶、140 组集合与阶数、2,417,347 个次数向量。乘积构造按因子核对 |

[本轮运行摘要](review/checks.txt) · [核验入口](problems/Nathanson19/lean/Specification.lean) · [逐阶数据](problems/Nathanson19/verification/intervals.csv)

## 离线先查

使用 Python 3.11 或更新版本，从仓库根目录运行。前两条只需要标准库。最后一条需要 pypdfium2。

~~~text
python -B -X utf8 tools/check_package.py
cd problems/Nathanson19
python -B -X utf8 tools/check_files.py
python -B -X utf8 tools/review_pdf.py
~~~

## 从源码复验

完整命令与依赖版本见[复现说明](problems/Nathanson19/README.md)。在项目目录准备锁定的 Mathlib 缓存，把 `N19_PROJECT` 指向含 `.lake/packages` 的目录，然后执行 `python -B -X utf8 tools/verify.py`。它将生成独立的 `.build/clean-*` 对象目录。用其实际路径执行说明中的 `check_export.py` 和 `negative_control.py`。

重放程序检查同一份证明项。它们不会自动认定自然语言问题的翻译、文献优先权或最优直径列表。

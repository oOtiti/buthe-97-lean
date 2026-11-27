# 复核要点

- **原命题。** 核对论文式 (7.1) 的半权计数、误差因子和实数定义域。反例由 Teddy Tennant 报告，仓库复核的对象是从这条反例延伸出的精确失效区间。 [原文 §7](https://arxiv.org/html/1410.7015v4#S7) · [反例报告](https://github.com/teorth/IEANTN/issues/284) · [定义对应](PaperIdentity.lean)
- **可独立重跑的核心。** `lake env lean --trust=0 Check.lean` 检查 97 端点，并列出区间分类和最小起点的公理依赖。输出均为 `propext`、`Classical.choice` 和 `Quot.sound`。有限有理数证书和实数区间的单调性分别可在 Lean 源码中查看。 [核验入口](Check.lean) · [端点证书](SharpCertificate.lean) · [区间分类](NearThreshold.lean)
- **推广的依赖。** 分部求和从同一个起点处理更大的实数。完整范围的推导以全局黎曼猜想为条件，当前已构建的 Lean 版本还接收中段估计作为输入。 [推导、前提和构建状态](README.md#目前的结论与-lean-核验)

[返回证明正文](README.md)

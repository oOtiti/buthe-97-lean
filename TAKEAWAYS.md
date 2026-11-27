# 证明的核心与作用

Büthe 2016 年论文的式 (7.1) 把下界写成 $x>59$。Teddy Tennant 在 IEANTN 报告了 $x=96.9$ 的反例。这里的 Lean 证明把反例扩展成一个精确的失败区间，并证明了有效起点的最小性。 [原文 §7](https://arxiv.org/html/1410.7015v4#S7) · [反例报告](https://github.com/teorth/IEANTN/issues/284)

## 为什么精确到 97

在 $89<x<97$ 之间没有素数幂，所以半权计数 $J_0(x)$ 恒为 $413/15$。允许误差带的下沿

$$
L(x)=\operatorname{li}(x)-\frac{\sqrt{x}\log x}{8\pi}
$$

则严格上升。两个有理端点的精确证书和介值定理给出唯一交点 $L(c)=413/15$，其中 $96.28<c<96.30$。

从 $c$ 右侧到 $97$ 之前，计数一直低于误差带。到 $97$ 时，半权计数跳升，界恢复成立。由于反例可以从左边无限靠近 $97$，任意更小的起点都会把反例包含进来。 [Lean 区间证明](NearThreshold.lean)

其余小区间用 Lean 核验素数幂跳点处的有限有理数证书，再用单调性把端点的不等式推广到跳点之间的所有实数。 [端点证书](SharpCertificate.lean)

## 5000 在证明里起什么作用

小参数证明从 $97$ 覆盖到 $5000$。从 $a=5000$ 往后，分部求和用 Chebyshev 函数 $\psi$ 的误差来控制计数误差。令 $K=1/(8\pi)$。当

$$
|\psi(t)-t|\le K\sqrt{t}\log t(\log t-2)
$$

时，端点项至多为 $K\sqrt{x}(\log x-2)$，积分项至多为 $2K(\sqrt{x}-\sqrt a)$。再加上已核验的起点误差 $2K\sqrt a$，三项合成 $K\sqrt x\log x$。中段估计提供的正是这一步所需的输入。 [分部求和的 Lean 代码](PsiSaving.lean)

$5000$ 到 $10^{10}$ 的估计由 RSBounds 已证的 $4\sqrt t/5$ 界推出。因为 $\log t\ge8$，所以 $\log t(\log t-2)\ge48>8\pi$。RSBounds 的界用到了有限区间证书。$10^{10}$ 及以上使用 Schoenfeld 在全局黎曼猜想条件下的显式估计。两个 Lean 工具链的合并构建仍待核验。 [中段源码](middle/MiddleEstimate.lean) · [RSBounds 原证明](https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/RSBounds/PsiFinite/Final.lean) · [核验状态](README.md#lean-code-and-verification)

## 能解决什么

这个结果给原文的误差界提供了精确勘误依据。下游引用者可以查到失败的实数区间、确认 $97$ 这个起点的必要性，并核对把小区间结果用于更大范围时所需的前提。半权定义、计数跳点和跳点之间的实数都在同一份证明里。

# 为什么是 97？Büthe 2016 素数计数界的 Lean 证明

一次 AI 辅助的解析数论复核。从一条已知反例出发，精确找出误差界失效的实数区间，再用 Lean 4 检查修正后的起点。

![陶哲轩在 IPAM 的 AI 与数学研讨会上参与对谈](assets/tao-ipam-2026.jpg)

*陶哲轩在 IPAM 的 AI 与数学研讨会，2026 年 3 月。画面来自 Institute for Pure & Applied Mathematics，按原样使用。* [图源](https://commons.wikimedia.org/wiki/File:Terence_Tao_at_IPAM%27s_Fireside_Chat_2026_%2850m16s%29.jpg) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## 从 AI 证明到一个可以复核的问题

Levent Alpöge 公布的 AI 辅助广义黎曼猜想 Lean 证明引起了我的兴趣。随后的讨论一边核验代码，一边尝试提炼人能读懂的证明。我也想试一次这样的工作方式，于是在陶哲轩发起的 IEANTN 项目里选了一个具体问题。 [证明公告与核验讨论](https://terrytao.wordpress.com/2026/11/24/g-r-h-polymath/) · [IEANTN 项目介绍](https://terrytao.wordpress.com/2026/01/15/the-integrated-explicit-analytic-number-theory-network/)

Büthe 2016 的式 (7.1) 把素数计数误差界的起点写为 $x \gt 59$，原定理同时要求黎曼猜想在高度 $T$ 内成立，且 $4.92\sqrt{x/\log x}\le T$。Teddy Tennant 报告了 $x=96.9$ 的反例，并观察到失败似乎止于 97。这里让 AI 依照论文的计数定义构造证明，确定失效区间，并找出把证明延伸到 97 以后所需的估计。 [论文 §7](https://arxiv.org/html/1410.7015v4#S7) · [IEANTN #284](https://github.com/teorth/IEANTN/issues/284)

## 1. 写清要验证的不等式

设 $p$ 是素数， $k$ 是正整数。论文的半权计数 $J_0(x)$ 在 $p^k \lt x$ 时计入 $1/k$，在 $p^k=x$ 时计入一半。令 $li(x)$ 为对数积分， $B(x)$ 为论文允许的误差。 [Lean 的半权定义](AnalyticTransfer.lean) · [与论文计数的对应证明](PaperIdentity.lean)

$$
J_0(x)=\sum_{p^k \lt x}\frac{1}{k}+\frac{1}{2}\sum_{p^k=x}\frac{1}{k},
\qquad B(x)=\frac{\sqrt{x}\log x}{8\pi}.
$$

要证的是 $\left|J_0(x)-li(x)\right|\le B(x)$。换句话说，计数值要落在误差带的两条边界之间。

$$
L(x)=li(x)-B(x),\qquad U(x)=li(x)+B(x),
\qquad L(x)\le J_0(x)\le U(x).
$$

## 2. 找到交点，并覆盖所有实数

**为什么会失效。** 在 $89 \lt x \lt 97$ 内没有素数幂，计数保持不变。误差带下沿 $L(x)$ 却在上升，所以会穿过这段水平线。Lean 通过有理数上下界核验交点两侧的严格不等式。 [交点证明](NearThreshold.lean) · [有理数上下界](SharpNumerics.lean)

$$
J_0(x)=\frac{413}{15}\quad (89 \lt x \lt 97),
\qquad L(96.28) \lt \frac{413}{15} \lt L(96.30).
$$

$L$ 在 $[59,5000]$ 上连续且严格递增。直观上，对数积分上升得比误差带变宽更快。求导后，可以用 $\log x\le9$、 $\sqrt{x}\ge7$ 和 $\pi \gt 3$ 看出导数为正。

$$
L'(x)=\frac{1}{\log x}-\frac{\log x+2}{16\pi\sqrt{x}} \gt 0
\qquad (59 \lt x \lt 5000).
$$

介值定理给出唯一交点 $c$，满足 $L(c)=413/15$ 和 $96.28 \lt c \lt 96.30$。在 $89 \lt x \lt 97$ 内， $J_0(x)\le li(x)$，所以只需要检查误差带下沿。恰在 $c \lt x \lt 97$ 时， $L(x) \gt J_0(x)$。到达素数 $97$ 时，半权计数加上 $1/2$，并由端点证书验证它回到误差带内。

$$
J_0(97)=\frac{413}{15}+\frac{1}{2}=\frac{841}{30},
\qquad L(97)\le\frac{841}{30}\le U(97).
$$

**如何覆盖其他点。** 以素数幂和范围端点切分 $[59,5000]$，相邻切点 $u,v$ 之间的计数是常数 $C$。除了单独处理的 $(89,97)$，Lean 的有理证书在每一段核验 $L(v)\le C$ 和 $C\le U(u)$，再利用两条边界的单调性得到

$$
L(x)\le L(v)\le C\le U(u)\le U(x)
\qquad (u \lt x \lt v).
$$

各跳点的实际半权值另行核验。有限计算只用于证明端点不等式，端点之间的全部实数由上述推理覆盖。 [证书与单调性](SharpCertificate.lean)

**这一步的精确结论。** 在 $59 \lt x\le5000$ 中，误差界恰好在开区间 $(c,97)$ 失效。它在 $97$ 处和整个 $[97,5000]$ 上成立。任何更小的起点 $b \lt 97$ 都会包含一个满足 $\max(b,c) \lt x \lt 97$ 的反例。因此， $97$ 是让误差界从起点连续成立到 $5000$ 的最小实数。 [区间分类](NearThreshold.lean) · [最小起点](CorrectedRange.lean)

## 3. 从 5000 往后怎样接

### 把素数幂计数误差写成三项

令 $J(x)=\sum_{p^k\le x}1/k$ 为包含完整跳跃的计数， $\psi(t)=\sum_{p^k\le t}\log p$ 为 Chebyshev 函数。设 $a=5000$、 $K=1/(8\pi)$、 $E(t)=\psi(t)-t$。利用 $\log p/\log(p^k)=1/k$ 做分部求和，再减去对数积分，得到 [分部求和恒等式](AnalyticTransfer.lean)

$$
A=J(a)-li(a)-\frac{E(a)}{\log a}.
$$

$$
J(x)-li(x)=A+\frac{E(x)}{\log x}
+\int_a^x\frac{E(t)}{t(\log t)^2}\thinspace dt.
$$

Lean 在固定起点核验了 $|A|\le 2K\sqrt{a}$。如果在 $[a,x]$ 上知道

$$
|E(t)|\le K\sqrt{t}\log t(\log t-2),
$$

那么末端项至多为 $K\sqrt{x}(\log x-2)$，被积函数的绝对值至多为 $K/\sqrt{t}$。把三项合起来，常数部分正好抵消。 [起点和传递估计](PsiSaving.lean)

$$
2K\sqrt{a}+K\sqrt{x}(\log x-2)+2K(\sqrt{x}-\sqrt{a})
=K\sqrt{x}\log x.
$$

对 $x \gt a$，由误差带的连续性，左极限 $J(x^-)$ 和 $J(x)$ 都落在同一条误差带内，所以它们的平均 $J_0(x)$ 也在带内。 $x=a$ 由前一段的端点证书覆盖。 [从完整计数传递到半权计数](AnalyticTransfer.lean)

### 哪些估计供给这三项

- **从 $5000$ 到 $10^{10}$。** RSBounds 的区间定理给出 $|E(t)|\le (4/5)\sqrt{t}$。当 $t\ge5000$ 时， $\log t\ge8$，因此 $\log t(\log t-2)\ge48 \gt 8\pi$，这个界就足够了。这一段的数学推导无需黎曼猜想。 [RSBounds 定理](https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/RSBounds/PsiFinite/Final.lean) · [Lean 比较步骤](middle/MiddleComparison.lean)
- **从 $10^{10}$ 起。** 仓库使用全局黎曼猜想条件下的 Schoenfeld 显式估计。它给出 $\sqrt{t}(K(\log t)^2-0.2985\log t+4.62)$ 作为 $|E(t)|$ 的上界。此时 $\log t\ge22$，从而 $0.2985\log t-4.62\ge 2K\log t$，恰好提供分部求和所需的减量。 [Lean 中的 Schoenfeld 估计](integration/SchoenfeldSaving.lean)

## 目前的结论与 Lean 核验

| 范围 | 数学结论 | 本仓库的核验状态 |
| --- | --- | --- |
| $59 \lt x\le5000$ | 失败区间恰为 $(c,97)$。 $97$ 是连续成立到 5000 的最小起点。 | 已用 Lean 4.36.0 构建并检查公理依赖，包含 $x=97$。 |
| $5000\le x\le10^{10}$ | 引用 RSBounds 的区间定理后，分部求和给出同一个误差界，无需全局黎曼猜想。 | 已提供 Lean 4.35.0 中段代码和衔接源码，完整本地重放及跨工具链合并核验待完成。 |
| 所有 $x\ge97$ | 接上中段后，在全局黎曼猜想条件下，误差界可一路成立。左侧反例仍证明 $97$ 最小。 | 以全局黎曼猜想和中段估计为显式前提的版本已构建。消去中段输入的合并构建待核验。 |

[97 端点和公理检查](Check.lean) · [条件版本](integration/CorrectedGlobalRange.lean) · [中段衔接](integration/SpliceMiddle.lean)

## 这个项目算什么

这是一次 **AI 辅助的数学勘误与形式化验证**。它把已报道的反例转成一条范围精确、机器可核验的更正结论，保留了原论文的系数和半权定义。引用式 (7.1) 时可以核对哪些实数必须排除，也可以把将来得到的 Chebyshev 估计代入同一条分部求和公式。 [核验要点](TAKEAWAYS.md) · [代码来源与许可](NOTICE)

### 复现已构建的部分

在仓库根目录运行下列命令。中段包使用 `middle/lean-toolchain` 指定的 Lean 4.35.0，在 `middle/` 下单独构建。

```sh
lake exe cache get
lake build Buthe97 CorrectedGlobalRange
lake env lean --trust=0 Check.lean
```

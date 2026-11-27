# 为什么是 97？Büthe 2016 素数计数界的 Lean 证明

AI-assisted Lean 4 proof of the sharp cutoff at 97 for Büthe’s 2016 prime-counting bound through 5000.

## 这个项目怎么开始

看到 Levent Alpöge 借助 AI 生成了一份广义黎曼猜想的 Lean 证明，数学家随后开始核验和梳理这份代码，我很震撼，也想亲自试一次。 [陶哲轩的报道](https://terrytao.wordpress.com/2026/11/20/unforced-euler-singularity-unforced-navier-stokes-singularity-and-the-generalized-riemann-hypothesis/) · [后续核验讨论](https://terrytao.wordpress.com/2026/11/24/g-r-h-polymath/)

我从陶哲轩发起的 IEANTN 项目里选了一个公开问题。Jan Büthe 的论文把式 (7.1) 的起始条件写成 $x>59$，Teddy Tennant 在项目里报告了 $x=96.9$ 的反例。我让 AI 从原论文的定义出发直接尝试证明，看看误差界在哪些地方失效，以及从哪里开始能一直成立到 5000，再把结果写成 Lean 交给内核检查。 [IEANTN 项目介绍](https://terrytao.wordpress.com/2026/01/15/the-integrated-explicit-analytic-number-theory-network/) · [论文 §7](https://arxiv.org/html/1410.7015v4#S7) · [反例报告](https://github.com/teorth/IEANTN/issues/284)

## 得到了什么结果

设 $J_0(x)$ 为黎曼素数计数函数。素数幂 $p^k<x$ 计入 $1/k$，恰好等于 $x$ 时计入 $1/(2k)$。论文用对数积分 $li(x)$ 近似它，给出的误差界是

$$
\left|J_0(x)-li(x)\right|\le\frac{\sqrt{x}\log x}{8\pi}.
$$

**Lean 证明了，在 $59<x\le5000$ 内，这个界恰好在 $(c,97)$ 上失效，其中 $96.28<c<96.30$。** 界在 $97$ 处成立，并一直成立到 $5000$。反例可以从左边任意接近 $97$，所以再往左选任何一个起点，都无法让界在该点到 $5000$ 的整个区间成立。 [区间分类](NearThreshold.lean) · [最小起点](CorrectedRange.lean)

## 证明是怎么走的

1. **定位失效的起点。** 在 $89<x<97$ 之间没有素数幂，计数恒为 $413/15$。允许误差的下沿却在上升。Lean 用两个有理端点夹住交点 $c$，再用单调性和介值定理证明交点唯一。在 $c<x<97$ 时，计数落在误差带下面，到 $97$ 处因半权计数跳升而回到带内。 [交点与跳点](NearThreshold.lean)
2. **覆盖其余实数。** Lean 核验素数幂跳点处的有限有理数证书，再用误差带的单调性覆盖相邻跳点之间的整个实数区间。 [端点证书](SharpCertificate.lean)
3. **接到 $5000$ 以上。** 分部求和把 Chebyshev 函数的误差界转成同一个素数计数界。$5000$ 到 $10^{10}$ 的估计使用 RSBounds 已有的有限区间证明，$10^{10}$ 起使用 Schoenfeld 在全局黎曼猜想下的估计。 [推导细节](TAKEAWAYS.md) · [RSBounds 原证明](https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/RSBounds/PsiFinite/Final.lean)

## 这个结果有什么用

它给式 (7.1) 提供了可核验的勘误依据。研究者在引用这个误差界处理 $59<x\le5000$ 的实数时，可以直接核对哪些值必须排除，以及为什么连续使用这个界的最早起点恰好是 $97$。分部求和的代码也可以复用，把满足同一条件的 Chebyshev 估计接到素数计数界上。 [分部求和代码](PsiSaving.lean)

## Lean 代码与核验

- **已构建并检查公理依赖。** $59<x\le5000$ 的区间分类、$97$ 端点及最小性均通过检查。以全局黎曼猜想和中段估计为显式前提的全范围推导也已通过构建。原论文的一般定理使用的是给定高度内的黎曼猜想条件。 [核验入口](Check.lean) · [全范围推导](integration/CorrectedGlobalRange.lean)
- **中段估计与衔接。** 中段代码采用 RSBounds 使用的 Lean 4.35.0，主包采用 Lean 4.36.0。中段依赖的完整本地重放及两者的合并构建仍待核验。 [中段估计](middle/MiddleEstimate.lean) · [衔接源码](integration/SpliceMiddle.lean)

在仓库根目录复现主包的检查。

```sh
lake exe cache get
lake build Buthe97 CorrectedGlobalRange
lake env lean --trust=0 Check.lean
```

中段包可以在 `middle/` 中单独运行 `lake exe cache get` 和 `lake build`。 [代码来源与许可](NOTICE)

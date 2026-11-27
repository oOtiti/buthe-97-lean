# Büthe 2016 and the sharp cutoff at 97 in Lean 4

Lean 4 formalization of Jan Büthe’s prime-counting bound (7.1), the exceptional interval below 97, and the Chebyshev psi estimates used to extend the bound.

[中文 Takeaways](TAKEAWAYS.md) · [Original paper §7](https://arxiv.org/html/1410.7015v4#S7) · [IEANTN issue #284](https://github.com/teorth/IEANTN/issues/284)

## The result

Write $J_0(x)$ for the Riemann prime-counting function, with weight $1/k$ for $p^k<x$ and $1/(2k)$ for $p^k=x$. The coefficient-one bound is

$$
\left|J_0(x)-\operatorname{li}(x)\right|\le\frac{\sqrt{x}\log x}{8\pi}.
$$

On $59<x\le5000$, Lean proves that the bound fails exactly on $(c,97)$ for a crossing $96.28<c<96.30$. The bound holds at $97$, and counterexamples approach it from below. Thus $97$ is the least starting point for the bound to hold throughout the rest of this finite interval.

The crossing follows from monotonicity and the intermediate value theorem. The proof of the rest of the interval uses finite rational certificates at prime-power endpoints and monotonicity between them. The paper's general theorem assumes RH up to a specified zero height. The extension here takes global RH as a hypothesis.

## Lean code and verification

| Code | What it establishes |
| --- | --- |
| [`NearThreshold.lean`](NearThreshold.lean) and [`CorrectedRange.lean`](CorrectedRange.lean) | Exact exceptional interval, the bound on $[97,5000]$, and minimality of the starting point. |
| [`integration/CorrectedGlobalRange.lean`](integration/CorrectedGlobalRange.lean) | Extends the counting argument to all $x\ge97$ with global RH and the middle Chebyshev psi estimate as explicit inputs. The proof uses a checked Schoenfeld estimate from $10^{10}$ onward. |
| [`middle/MiddleEstimate.lean`](middle/MiddleEstimate.lean) | Derives the middle estimate on $[5000,10^{10}]$ by importing the [existing RSBounds proof](https://github.com/Garald1/RSBounds/blob/82d7a55f02e52cd071cd8ed800cc889a23ad3e61/RSBounds/PsiFinite/Final.lean). The upstream proof uses finite interval certificates. Full local replay of this package is pending. |
| [`integration/SpliceMiddle.lean`](integration/SpliceMiddle.lean) | Source for consuming the middle estimate and exporting the bound from 97 and its minimality. The interface was checked separately. A combined build with both projects on one toolchain is pending. |

The root package uses Lean 4.36.0. The standalone [middle package](middle/) uses RSBounds’s Lean 4.35.0 pin.

## Reproduce the root check

```sh
lake exe cache get
lake build
lake env lean --trust=0 Check.lean
```

`lake build CorrectedGlobalRange` builds the conditional extension, including the pinned Schoenfeld dependencies.

To build the standalone middle estimate using its own Lean version, run these commands from the repository root.

```sh
cd middle
lake exe cache get
lake build
```

## Sources

The counterexample was reported in [IEANTN #284](https://github.com/teorth/IEANTN/issues/284). This repository collects the formal classification and verified proof components, with their exact scopes shown above. See [NOTICE](NOTICE) for code provenance and [Takeaways](TAKEAWAYS.md) for the proof idea.

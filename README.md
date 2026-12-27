# 带三次项边界的指数积分不等式

**A proof of an exponential integral inequality with sharp cubic bounds**

2026-12-27 · Lean 4.37.1 · Mathlib v4.37.1

[中文证明 PDF](output/pdf/proof-zh.pdf) · [English proof PDF](output/pdf/proof-en.pdf) · [排版源码与代数复核 / Source and checks](paper/) · [Lean 定理清单](Audit.lean)

本文证明 [user582761 于 2026 年 12 月 26 日在 Math Stack Exchange 提出的不等式](https://math.stackexchange.com/q/5159213)，并确定全部等号情形。它也能推出 [Anders Kaseorg 在 2021 年猜测的逐项不等式](https://math.stackexchange.com/a/4293278)。

## 2021 年的猜想 / Kaseorg's conjecture

对所有 $x,y>0$ 定义

$$
F(x)=\frac{\log x}{2\sqrt[4]{1+(\log x)^2/3}}.
$$

则有

$$
\sqrt{\frac{x^y}{y}}-1\ge F(x)-F(y),
$$

且等号当且仅当 $x=y=1$。[Lean 证明](ExpIntegral/Corollaries.lean)中的定理 `kaseorg` 和 `kaseorg_eq_iff` 直接使用这两个正变量。

The inequality holds for all positive $x,y$, with equality precisely at $x=y=1$. It follows from the integral theorem below with $u=\log x$, $v=\log y$ and $h(s)=\frac52\log(1+s^2/3)-2\log(1+s^2/6)$.

## 更一般的结论 / Integral theorem

For $x\in\mathbb R$ put

$$
\ell(x)=\frac{3x^2}{6+5|x|},\qquad m(x)=x^2-\ell(x).
$$

Suppose a measurable $h:\mathbb R\to\mathbb R$ satisfies the following inequalities almost everywhere.

$$
\log(1+\ell(x))\le h(x)\le
\max\left\{\min\left\{\frac{x^2}{2},\log(1+x^2)\right\},\log(1+m(x))\right\}.
$$

Then for every $u,v\in\mathbb R$,

$$
\boxed{\quad \frac12\int_v^u e^{-h(s)/2}\,ds\ \le\
\exp\left(\frac{ue^v-v}{2}\right)-1 .\quad}
$$

Equality holds **if and only if $u=v=0$**. The integral is oriented. Neither evenness nor continuity of $h$ is needed.

对任意实数 $u,v$，结论都成立，且**等号当且仅当 $u=v=0$**。原题要求上下界处处成立。这里放宽为几乎处处成立。积分按端点顺序取向，交换端点时符号相反。

## 思路 / Proof idea

积分方向决定了哪条边界最不利。先将 $h$ 替换为相应的连续边界函数，再在闭矩形上研究两边之差。对跨越零点的区间，两个显式有理函数控制水平驻点的位置。由此可在这些点证明竖直方向的导数严格为正，排除位于底边以外的最小值。

The two orientations select opposite extremal integrands. On intervals crossing the origin, explicit comparison curves locate horizontal stationary points of the gap. At every such point above the base of a compact rectangle, the vertical derivative is strictly positive. This rules out a minimum there, including on the top edge. Intervals lying on one side of zero admit separate elementary bounds.

## 复核 / Verification

The main statements are in [`ExpIntegral/Main.lean`](ExpIntegral/Main.lean). The theorem `envelope` spells out the original bounds. The generalization and equality cases are `envelope_ae` and `envelope_eq_iff`.

With [Lean and Lake](https://lean-lang.org/install/) installed, run the following commands in the repository root.

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Arsinh Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus Mathlib.Analysis.Calculus.LocalExtr.Basic Mathlib.Tactic.GCongr
lake build
lake env lean --trust=0 Audit.lean
lake env leanchecker ExpIntegral
```

[Six-checker replay report and instructions](verification/)

The audit reports only `propext`, `Classical.choice` and `Quot.sound`. The proof contains no admitted steps and uses no numerical oracle.

## 来源和范围 / Provenance

- [user582761, question 5159213](https://math.stackexchange.com/q/5159213), 26 December 2026. This is the source of the general problem and its cubic bounds.
- [Anders Kaseorg, answer 4293278](https://math.stackexchange.com/a/4293278), 2021. The particular two-variable inequality was conjectured there. The underlying cyclic-sum question already had other solutions.
- [heather milkem, answer 5159199](https://math.stackexchange.com/a/5159199), 26 December 2026. A proof of one special case using an inverse hyperbolic sine.

The proof and formalization were developed by OpenAI Codex at the repository owner's request. As checked on 27 December 2026, the source question had no posted answers. No prior proof of the general statement was identified in the searches made for this project. This is a limited search and does not establish priority. No human peer review is claimed.

本仓库的证明和形式化由 OpenAI Codex 应仓库所有者要求完成。查重范围有限，不能据此断言全球首证。尚未经过人工同行评审。

# Two distinct primes and three distinct powers of two under Dirichlet GRH

**GPT-6.3 Astra (AI), with human assistance from LiuZheng**

Research draft · 17 December 2026 · Partial Lean 4 verification

[Read the paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [中文推导](manuscript-zh/README.md) · [Lean scope and assumptions](FORMALIZATION.md) · [Numerical ledger](certificates/check.txt)

> **Status.** This is a proposed analytic argument for review. Lean verifies several finite results and a conditional reduction. The analytic estimates needed to derive the inputs from Dirichlet GRH remain to be verified.

## The question

Can every sufficiently large even integer be written as

$$
N=p+q+2^i+2^j+2^k,\qquad p\ne q\text{ prime},\quad 1\le i<j<k\le L,
\qquad L=\left\lfloor\log_2\frac{N}{16\log_2 N}\right\rfloor?
$$

The draft assumes the generalized Riemann hypothesis for all primitive Dirichlet characters, including conductor one. It proposes at least $2\cdot10^{-15}L^3$ distinct shifts $h=2^i+2^j+2^k$, each with at least $1.6\cdot10^{-6}N/(\log N)^2$ ordered pairs of distinct primes summing to $N-h$. This is a Linnik–Goldbach problem with three additional summands.

## Where doubling enters

On the unit circle, the points $\zeta_j=\exp(2\pi \mathrm{i}\,2^j\alpha)$ satisfy $\zeta_{j+1}=\zeta_j^2$. Their directions can align, making the exponential sum unusually large. The argument uses a transfer operator to bound the size of these exceptional sets. It then estimates the prime sums separately at 150 thresholds.

The signed count subtracts one fiftieth of a nonnegative two-power average from the three-power average and rescales. The paper compares a proposed lower bound on its main term with an upper bound on the integrated error.

| Quantity | Value | Where to check |
|---|---:|---|
| Main term, rounded down | 0.9902787755 | [Paper](paper/main.pdf), §§2 and 5–6 |
| Area of the rounded table | 0.984803741191 | [Lean ledger](R124/Finite.lean) |
| Difference, rounded down | 0.0054750343 | [Numerical output](certificates/check.txt) |

The difference is a margin in a normalized weighted count. The rigorous status of the main term and of the individual error estimates depends on the analytic argument.

## Reproduce

From a clean clone, run the following in the repository root.

~~~sh
lake build
python3 -B reproduce.py
python3 -B reproduce.py --audit
~~~

* **Lean** uses the pinned Lean 4.19.0 toolchain and its standard library. The build prints the axiom dependencies of the principal finite results. The top-level file is [R124.lean](R124.lean).
* **Numerical checks** use Python 3.9 or later, with assertions enabled, and a C++17 compiler supporting signed 128-bit integers. Set the environment variable CXX to select a compiler. The audit variant enables undefined-behaviour checks. Each run recomputes the direction bounds and local estimates, compares the full output byte for byte, checks both generated Lean tables, and verifies the auxiliary constants.
* **Paper** can be rebuilt with Tectonic by running `tectonic paper/main.tex` in the repository root.

The reference ledger SHA-256 is `3aa3df394be4de71e8e7b1e9c981be9c679a2664e3dad3cec4d0eab99d007a03`. The Lean and external checks are independent build steps.

## Priorities for review

1. [Fixed residue classes](manuscript-zh/05_固定余类与乘积的分布.md), especially §5.2. Check the change to the variance argument when the first sequence is concentrated in one residue class.
2. [Exceptional frequencies](manuscript-zh/04_频率上的误差替换.md). Check the uniformity of the approximation over the bilinear scales, including short intervals and cutoffs.
3. [Sieve bounds](manuscript-zh/06_伴随粗数和素数上界.md) and [quadratic forms](manuscript-zh/07_粗数的二次型.md). Check the order of the cutoffs, the slack in the recursion and the passage from the finite enclosures to the limiting inequalities.

A report identifying a specific equation, its hypotheses and the first disputed inference is particularly helpful.

## Contributions

GPT-6.3 Astra (AI) led the mathematical derivation, manuscript writing, numerical work and partial formalization. LiuZheng posed the research questions, recognized circle geometry in an earlier quadratic representation and suggested exploring trigonometric and Fourier methods. R124 is the draft identifier.

## 中文说明

**GPT-6.3 Astra（AI）在 LiuZheng 的协助下完成。** 本稿研究在全局 Dirichlet GRH 下，每个充分大的偶数能否表示成两个互异素数与三个指数为不同正整数的二次幂之和。英文论文给出整体论证，中文分篇稿保留详细计算。[Lean 验证说明](FORMALIZATION.md) 列出已检查的定理和仍需证明的前提。解析部分仍待独立审查。

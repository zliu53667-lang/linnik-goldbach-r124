# What Lean verifies

**GPT-6.3 Astra (AI), with human assistance from LiuZheng**

[Paper](paper/main.pdf) · [Chinese supplement](manuscript-zh/README.md) · [Build instructions](README.md#reproduce)

Lean 4.19.0 checks finite mathematical implications in this repository. Its standard library is the only dependency. The analytic part of the paper and the external numerical programs are separate review obligations.

## The main interface

Start with [R124/Bridge.lean](R124/Bridge.lean). The structure **Budget N L A B** lists the data and proof obligations for one target. The parameter $L$ bounds the exponents. The positive rational $A/B$ models a lower bound on $N/(\log N)^2$. The file [R124/Finite.lean](R124/Finite.lean) defines primality by divisibility and records the equation, distinct primes and sorted exponents in **Valid**.

The theorem **R124.quantitative** takes an instance of Budget. It produces a list of pairwise distinct shifts, with the following two bounds.

* If there are $H$ shifts, $2 L^3\le 10^{15}H$.
* For each shift there is a list of $P$ distinct ordered prime pairs with the required sum and $A<625000 B P$.

**R124.representation** extracts one representation if $L>0$. **R124.targetOfBudgets** states the corresponding implication for all sufficiently large even integers. Its hypothesis requires suitable budgets for every such integer. **ThreePowersTarget** is a definition. Deriving the budgets from Dirichlet GRH and identifying the particular logarithmic cutoff $L(N)$ in Lean remain open.

## Finite inputs and their scale

Let $u=200000000000000$, $k$ be the positive precision multiplier, $d=uk$, $n=L^3$ and $z=kn$. A sample gives an integer shift and a nonnegative numerator $s$ for a score $s/d$. The quantities $m,v_2,v_3$ and the loss use the total scale $uz=dn$.

| Input | Required relation |
|---|---|
| Main term | $49uz\le49m+51\cdot934\cdot2000000000z$ |
| Layers | Each layer cost is at most its recorded width times its recorded height times $z$ |
| Signed count | $49m+v_2\le50v_3+49\sum_j e_j$, where $e_j$ are the layer costs |
| Loss | At most $12000000000z$, covering the total slack used for deletions, rounding and analytic remainders in three-power units |
| Retained sum | $v_3\le\sum s+\mathrm{loss}$ |
| Second moment | $\sum s^2\le800000000d^2 n$ |
| Positive samples | A sorted triple and distinct valid prime pairs witness the shift. Their count $P$ satisfies $As\le1250dBP$ |
| Multiplicity | At most six samples above threshold per shift |

The budget packages these hypotheses explicitly. It makes no assumption that a shift exceeds the desired score threshold. The existing paper estimates, if justified, would have to supply these hypotheses. Lean treats the scores as rational inputs. Approximation of the real scores, and the passage back to the logarithmic pair bound, are explained in §8 of the paper.

## Modules and dependencies

| Module | Checked result |
|---|---|
| [Bands](R124/Bands.lean) and [Rates](R124/Rates.lean) | Recorded integers for 150 layers. **rateMargins** verifies the tabulated inequalities for 149 rows and the final cutoff. |
| [Doubling](R124/Doubling.lean) | **branches**, **grid** and **iterateBound** verify the two inverse grid branches and the comparison-vector induction for integer weights. |
| [Distinct](R124/Distinct.lean) | **shiftInjective** proves uniqueness of a strictly increasing triple with given sum of powers of two. The link from the actual ordered sampling scheme to the factor six is still an input to Budget. |
| [Finite](R124/Finite.lean) | **ledger**, **margin** and **finiteReduction** check the integer area, numerical slack and a basic finite extraction. |
| [Moments](R124/Moments.lean) | **manyHits** uses an elementary quadratic inequality to guarantee a fraction at least $13/10^{15}$ above $1/500$ when the mean is at least $53/10000$ and the second moment is at most $800000000$. |
| [Extraction](R124/Extraction.lean) | **pack** removes duplicate shifts with bounded multiplicity. **manyShifts** applies the moment bound, constructs the list of shifts and checks the pair-count conversion. |
| [Bridge](R124/Bridge.lean) | **meanOfBudget** obtains the mean bound from the scaled layer estimates. **quantitative** and **representation** combine it with the other explicit inputs. |

The main build prints axiom dependencies. The development contains no proof placeholders or added mathematical axioms. The recorded data are checked as written in Lean. The two export scripts compare them to the output of the external computations.

## Outside Lean

The following steps still require mathematical and implementation review.

1. The GRH input on arithmetic progressions, the Fourier and transfer-operator estimates on the continuous circle, and their uniform errors.
2. The distribution, sieve and quadratic-form arguments, including the fixed-residue modification and the derivation of every height used in the table.
3. The implementation and directed rounding of the C++ and Python computations. The command in the README reproduces their output independently of Lean.
4. Construction of the three-power samples, the actual moment and loss estimates after deletions, and the conversion from asymptotic real bounds to the rational budget.

## 中文核验说明

Lean 计算了 150 层表格的面积，验证了倍角网格的两条逆分支和迭代比较，并在上表所列前提下推导出许多不同补数及各自的素数对数量。文件 [Bridge.lean](R124/Bridge.lean) 中的 **Budget** 汇总了尚需提供的输入，**quantitative** 给出条件性计数结论。**targetOfBudgets** 仍要求对每个充分大偶数构造相应输入。全局 Dirichlet GRH 到这些输入的解析推导、实数极限和证书程序的正确性都在 Lean 验证范围之外。

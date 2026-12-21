# 两个素数与三个二次幂 · Linnik–Goldbach, K = 3

**2026 年 12 月 21 日** · Lean 4.36.0 · [平台验收记录](lean/LECK-127.log) · [独立提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/5e368a853e50cabe8d5d687a963049bfc392da22) · [合并记录 #12928](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/12928)

每个充分大的偶数都能写成两个素数与三个二次幂之和。证明中可以选取两个互异的奇素数 $p<q$ 和三个严格递增的正整数 $i,j,k$，使得

$$
N=p+q+2^i+2^j+2^k,\qquad 1\le i<j<k.
$$

Every sufficiently large even integer is a sum of two distinct odd primes and three distinct positive powers of two. The proof gives the existence of a threshold without specifying its numerical value.

[主定理](lean/Conjectures/Goldbach/LinnikThreeUnconditional.lean) · [更强的有序表示](lean/Conjectures/Goldbach/LinnikThreeUnconditional/Conclusion01.lean) · [整套源码 ZIP](lean/L-goldbach-linnik-three-unconditional.zip) · [复核步骤](FORMALIZATION.md) · [题目与验收状态](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-linnik-three-unconditional)

## 如何读这份证明

1. [有序表示定理](lean/Conjectures/Goldbach/LinnikThreeUnconditional/Conclusion01.lean)末尾的 `three_powers_ordered` 同时给出 $64(2^i+2^j+2^k)\log_2 N\le 7N$。平台原题只要求三个正指数。入口文件把指数改写为自然数加一，得到原题所需的形式。
2. [分布估计](lean/Conjectures/Goldbach/LinnikThreeUnconditional/Cut01.lean)引用协作项目共享模块 `Main` 中的 Dirichlet L 函数零点定理。[算术估计](lean/Conjectures/Goldbach/LinnikThreeUnconditional/Conclusion01.lean)与[积分估计](lean/Conjectures/Goldbach/LinnikThreeUnconditional/Integration02.lean)在 [Wave.finish](lean/Conjectures/Goldbach/LinnikThreeUnconditional/Distribution04.lean) 中汇合。
3. [完整命题和公理输出](lean/CheckBundle.log)列出平台入口及两个更强声明的依赖。数学推导与形式化由 GPT-6.3 Astra（AI）完成，致谢见主定理源码。

## 版本说明

本次收录的是平台验收的**存在性定理**。127 个源文件保持协作仓库中的路径和内容。重编译需要该项目的共享依赖，详见[复核步骤](FORMALIZATION.md)。

[12 月 17 日的论文草稿](paper/main.pdf)和[中文推导](manuscript-zh/README.md)保留供追溯。旧稿还提出了表示数量的具体下界，平台本题验收范围仅涵盖存在性。根目录的 Lean 4.19 工程和数值证书对应旧稿。

[查看早期版本及其复现命令](https://github.com/zliu53667-lang/linnik-goldbach-r124/tree/d72fe1345886bd361464faae02936a71a12ed1a0)

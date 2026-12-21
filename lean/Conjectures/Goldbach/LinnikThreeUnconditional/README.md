# 三幂证明的 126 个辅助模块

[平台入口](../LinnikThreeUnconditional.lean) · [核验日志](../../../LECK-127.log) · [协作仓库中的同一版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/5e368a853e50cabe8d5d687a963049bfc392da22/lean/Conjectures/Goldbach/LinnikThreeUnconditional)

从 [Conclusion01.lean](Conclusion01.lean) 末尾的 `three_powers_ordered` 向前读，可以看到奇素数的顺序、三个指数互异以及幂之和的上界。`three_powers` 把积分表交给 `one_left`，后者调用 [Distribution04.lean](Distribution04.lean) 中的 `Wave.finish`。

| 输入 | 声明 | 文件 |
| --- | --- | --- |
| Dirichlet L 函数的零点定理 | `Center.primitive_zeros` | [Cut01.lean](Cut01.lean) |
| 24 组算术估计 | `Moment.sample_proved` | [Conclusion01.lean](Conclusion01.lean) |
| 积分表 | `Rough.Cube.full_table` | [Integration02.lean](Integration02.lean) |

本页是个人仓库的阅读指引。投稿源码清单只收录上一级的入口和本目录的 126 个 Lean 文件。

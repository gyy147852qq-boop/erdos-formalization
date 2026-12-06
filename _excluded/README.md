# 排除的模块

## N1.lean — Erdős #23 的 n = 1 情形

原证明用 `decide` 对 `∀ (G : SimpleGraph (Fin 5)), G.CliqueFree 3 → ∃ H, ...` 做判定。

迁移到 Lean 4.36 的 module 系统后，Lean 在 `H.IsBipartite` 与
`G.edgeFinset \ H.edgeFinset` 处无法合成类型类实例（`IsBipartite` 没有
可判定的 `Decidable` 实例），`decide` 与 `native_decide` 均失败。

这是 Lean 版本迁移问题，不是数学问题。

### 为什么不影响完整性

#23 的论证只需要两半：

* 上界：`Erdos23/N3Half.lean` — 15 点、|E| ≤ 18 时 τ ≤ 9
* 下界：`Erdos23/Sharp.lean` — C₅ blow-up 对**任意** n 满足 τ ≥ n²，n = 3 时即 τ ≥ 9

两半夹紧即得 n = 3 时的 τ = 9。n = 1 只是更小的特例，不承担论证结构。

## N3Sandwich.lean — C₅ balanced blow-up 的 15 点显式验证

用 `native_decide` 验证 45 条边、以及 2¹⁵ 个割全部 ≤ 36。

在 Lean 4.36 的 module 系统下 `native_decide` 无法访问 Mathlib 的私有实现
（`SimpleGraph.edgeFinset`、`instDecidableRelAdjBetweenOfDecidablePredMemSet` 的 native 实现），
补 `public meta import Mathlib.Combinatorics.SimpleGraph.Finite` 后仍缺 native 符号。
这是工具链限制，不是数学问题。

### 为什么不影响完整性

这条结论由 `Erdos23/Sharp.lean` 以更强的形式覆盖：对任意 n，
C₅ 的 balanced blow-up 满足 τ ≥ n²。取 n = 3 即得 τ ≥ 9，与 `N3Half.lean` 的上界 τ ≤ 9 夹紧。

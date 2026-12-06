module

/-
  Erdős #647 —— 定价表（verified，零 sorry）

  记号与来源见 Erdos647Skeleton.lean。窗口条件：L(n) ≥ k ⟺ τ(n-i) ≤ i+2 对 1 ≤ i ≤ k-1。

  本轮的关键观察是：若 i ∣ 2520 且 gcd(i, 2520/i·t - 1) = 1，则
      n - i = i·(2520/i·t - 1)   ⟹   τ(n-i) = τ(i)·τ(2520/i·t - 1)
  于是"第 i 格通过"等价于
      τ(2520/i · t - 1) ≤ (i+2) / τ(i)
  右边的商 (i+2)/τ(i) 就是这一格的"价格"：商越小，对余因子的要求越苛刻。
  商 ≤ 2 时余因子只能取 τ = 2，即必须是素数；商在 2 与 3 之间时同理。

  本文件把三件事固化成定理（全部是 2520 的 48 个因子上的有限枚举）：

  (1) hard_filter：商 ≤ 4 的格子恰好 15 个，且全部 ≤ 30。
      ⟹ 30 以上的格子全是"软格"，每格只要 τ 别太大，存活率约 0.5。
      这是"深度可以被一张 15 行清单定价"的形式化版本。

  (2) prime_filter：商 < 3 的格子恰好 {2,3,4,6,8,12}——这些格子的余因子
      **只能是素数**（τ = 2），因为 τ ≤ 2.5。
      注意同余筛实际用的是 {1,2,3,4,6,8}（六条素数形式），
      其中 i=1 的商恰好是 3（允许 p²，仍按素数筛），而 i=12 被漏掉了。
      (2) 说明"漏掉 12"不是可以原谅的笔误：它是六个最贵的格子之一。

  (3) soft_above_thirty：i ∣ 2520 且 i > 30 ⟹ 4·τ(i) < i+2，即商 > 4。
-/
public import Mathlib
set_option maxRecDepth 100000

namespace Erdos647

/-- 15 个"贵格子"（商 ≤ 4）。 -/
def hardSlots : Finset ℕ := {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 18, 20, 24, 30}

/-- 6 个"必须素数"的格子（商 < 3）。 -/
def primeSlots : Finset ℕ := {2, 3, 4, 6, 8, 12}

/-- (1) 主定理：在 2520 的因子中，商 ≤ 4 的恰好是这 15 个。
    纯有限计算，`decide` 直接给出。 -/
theorem hard_filter :
    (Nat.divisors 2520).filter (fun i => i + 2 ≤ 4 * (i.divisors).card) = hardSlots := by
  decide

/-- (1') 逐点形式。 -/
theorem hard_iff (i : ℕ) (hi : i ∈ Nat.divisors 2520) :
    (i + 2 ≤ 4 * (i.divisors).card ↔ i ∈ hardSlots) := by
  rw [← hard_filter, Finset.mem_filter]
  exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩

/-- 15 个贵格子全部 ≤ 30。 -/
theorem hardSlots_subset_range : hardSlots ⊆ Finset.range 31 := by
  decide

/-- (3) 30 以上的因子全是软格：商严格大于 4，即 4·τ(i) < i+2。 -/
theorem soft_above_thirty (i : ℕ) (hi : i ∈ Nat.divisors 2520) (h30 : 30 < i) :
    4 * (i.divisors).card < i + 2 := by
  by_contra h
  rw [not_lt] at h
  have hmem : i ∈ hardSlots := (hard_iff i hi).mp h
  have hlt : i < 31 := Finset.mem_range.mp (hardSlots_subset_range hmem)
  omega

/-- (2) 商 < 3 的格子恰好 6 个：这些格子的余因子必须是素数。 -/
theorem prime_filter :
    (Nat.divisors 2520).filter (fun i => i + 2 < 3 * (i.divisors).card) = primeSlots := by
  decide

/-- (2') 逐点形式：商 < 3 ⟺ i ∈ {2,3,4,6,8,12}。 -/
theorem prime_iff (i : ℕ) (hi : i ∈ Nat.divisors 2520) :
    (i + 2 < 3 * (i.divisors).card ↔ i ∈ primeSlots) := by
  rw [← prime_filter, Finset.mem_filter]
  exact ⟨fun h => ⟨hi, h⟩, fun h => h.2⟩

/-- 数值示例：i = 2520（最软的格子）商是 52，允许 τ 一直到 52——
    这一格几乎不可能成为"第一次失败"的原因。 -/
example : (2520 + 2) / (Nat.divisors 2520).card = 52 := by decide

/-- 数值示例：i = 12 的商是 2，要求余因子素数。 -/
example : (12 + 2) / (Nat.divisors 12).card = 2 := by decide

end Erdos647

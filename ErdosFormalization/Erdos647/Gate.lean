module

/-
  Erdős #647 —— 第 18 格是"吸收闸门"（verified，零 sorry）

  记号与来源见 Erdos647Skeleton.lean。窗口条件：
      L(n) ≥ k  ⟺  τ(n-i) ≤ i+2  对 1 ≤ i ≤ k-1。

  所有计算得到的见证都满足 n ≡ 0 (mod 2520)。把 n = 2520t 代入第 18 格：

      n - 18 = 2520t - 18 = 18·(140t - 1)

  而 140t - 1 恒为奇数，所以在 18 与余因子互素时

      τ(n-18) = τ(18)·τ(140t-1) = 6·τ(140t-1)

  于是"第 18 格通过"（τ ≤ 20）等价于"余因子至多有 3 个约数"，
  也就是余因子必须是素数（或素数平方、或 1）。

  这就是为什么阶梯停在 18：第 17 格的数 n-17 ≡ -17 (mod 2520) 与 2520 互素，
  没有强制因子，几乎不设防；而第 18 格被强制分解出 18，判据立刻变严。
  任何 L ≥ 19 的见证都必须先满足这里的形式化必要条件。

  注：`Nat.Coprime 18 (140t-1)` 不是自动的——它等价于 2∤m 且 3∤m；
  前者恒真（m 是奇数），后者仅在 t ≡ 2 (mod 3) 时失效（约三分之一的 t）。
  失效时 τ 的乘法公式要按 3 的指数重叠修正，本文件不覆盖那种情形。
-/
public import Mathlib
set_option maxRecDepth 100000

namespace Erdos647

/-- 代数分解：n = 2520t 时，第 18 槽位的数恒为 18 乘以一个奇数余因子。 -/
theorem gate18_decomp (t : ℕ) (ht : 1 ≤ t) :
    2520 * t - 18 = 18 * (140 * t - 1) := by
  omega

/-- 互素时约数个数乘性：τ(18·(140t-1)) = 6·τ(140t-1)。 -/
theorem gate18_tau (t : ℕ) (ht : 1 ≤ t) (hc : Nat.Coprime 18 (140 * t - 1)) :
    (2520 * t - 18).divisors.card = 6 * (140 * t - 1).divisors.card := by
  rw [gate18_decomp t ht, hc.card_divisors_mul]
  have h18 : (Nat.divisors 18).card = 6 := by decide
  rw [h18]

/-- **闸门定理**：第 18 格通过 ⟺ 余因子至多有 3 个约数。
    判据 τ(n-18) ≤ 20 在乘性分解下退化为 τ(140t-1) ≤ 3。 -/
theorem gate18_pass (t : ℕ) (ht : 1 ≤ t) (hc : Nat.Coprime 18 (140 * t - 1)) :
    (2520 * t - 18).divisors.card ≤ 20 ↔ (140 * t - 1).divisors.card ≤ 3 := by
  rw [gate18_tau t ht hc]
  omega

/-- 必要条件（用于上界推理）：只要第 18 格过了，余因子就必须是素数型。 -/
theorem gate18_necessary (t : ℕ) (ht : 1 ≤ t) (hc : Nat.Coprime 18 (140 * t - 1))
    (hpass : (2520 * t - 18).divisors.card ≤ 20) :
    (140 * t - 1).divisors.card ≤ 3 :=
  (gate18_pass t ht hc).mp hpass

/-- 反向：余因子只要有 4 个以上约数（例如两个不同素因子相乘），第 18 格必崩。 -/
theorem gate18_fail_of_card (t : ℕ) (ht : 1 ≤ t) (hc : Nat.Coprime 18 (140 * t - 1))
    (h4 : 4 ≤ (140 * t - 1).divisors.card) :
    20 < (2520 * t - 18).divisors.card := by
  rw [gate18_tau t ht hc]
  omega

/-- 余因子是素数 ⇒ 第 18 格必过（τ = 2，6·2 = 12 ≤ 20）。
    这就是"97.6% 的见证死在第 18 格、只有素数余因子能活"的形式化一半；
    另一半（素数密度 ≈ 1/ln n）不是本文件能证的。 -/
theorem gate18_pass_of_prime (t p : ℕ) (ht : 1 ≤ t) (hp : p.Prime)
    (hc : Nat.Coprime 18 (140 * t - 1)) (h : 140 * t - 1 = p) :
    (2520 * t - 18).divisors.card ≤ 20 := by
  rw [gate18_pass t ht hc, h]
  have h2 : (Nat.divisors p).card = 2 := by
    rw [hp.divisors]
    exact Finset.card_pair (by have := hp.two_le; omega)
  rw [h2]
  norm_num

/-- 数值锚点：t = 1 时 n = 2520，余因子 139 是素数，第 18 格 τ = 12 通过。 -/
example : (2520 * 1 - 18).divisors.card = 12 := by decide

/-- 数值锚点：t = 1 的余因子确实是素数，且满足互素条件。 -/
example : (140 * 1 - 1) = 139 ∧ Nat.Coprime 18 139 := by decide

end Erdos647

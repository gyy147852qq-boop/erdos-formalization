module

public import Mathlib
/-!
# Erdős #23 的紧性：C₅ blow-up 的关键不等式

对 `a₁ … a₅ ∈ [0, n]`，证明

  `a₁(n−a₂) + a₂(n−a₃) + a₃(n−a₄) + a₄(n−a₅) + a₅(n−a₁) ≤ 2n²`

把 C₅ 的每个顶点换成 `n` 个独立点后，任意一个割若在第 `i` 部分切出 `aᵢ` 个点，
这个割跨过的边数正好是 `2 ·` 上式左侧。所以这个不等式等价于
**任意割最多 `4n²` 条边**，而总边数是 `5n²`，于是 `tau ≥ n²` ——
即 Erdős #23 里 `n²` 这条界对**每个** `n` 都是紧的，不只是 `n = 3`。

证明思路：上式对每个 `aᵢ` 单独是**仿射**的（`aᵢ` 的系数只含其他变量），
所以把 `aᵢ` 往端点 `0` 或 `n` 推不会让左边变小。连推五次，
只需检查 `aᵢ ∈ {0, n}` 的 32 种情形。
-/

namespace Erdos23Sharp

set_option maxHeartbeats 4000000

/-- 单变量仿射函数在区间端点取到上界（二选一的形式）。 -/
lemma affine_le_endpoint (n t A B : ℤ) (h0 : 0 ≤ t) (h1 : t ≤ n) :
    A * t + B ≤ A * 0 + B ∨ A * t + B ≤ A * n + B := by
  by_cases h : A ≤ 0
  · left
    have hle : A * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h h0
    linarith
  · push_neg at h
    right
    have hle : A * t ≤ A * n := mul_le_mul_of_nonneg_left h1 (le_of_lt h)
    linarith

/-- 核心不等式。 -/
theorem five_le (n : ℤ) (hn : 0 ≤ n) (a1 a2 a3 a4 a5 : ℤ)
    (h1 : 0 ≤ a1) (h1' : a1 ≤ n) (h2 : 0 ≤ a2) (h2' : a2 ≤ n)
    (h3 : 0 ≤ a3) (h3' : a3 ≤ n) (h4 : 0 ≤ a4) (h4' : a4 ≤ n)
    (h5 : 0 ≤ a5) (h5' : a5 ≤ n) :
    a1 * (n - a2) + a2 * (n - a3) + a3 * (n - a4) + a4 * (n - a5) + a5 * (n - a1)
      ≤ 2 * n * n := by
  -- 第一步：把 a1 推到端点（系数是 n - a2 - a5）
  obtain ⟨b1, hb1m, hb1⟩ : ∃ b : ℤ, (b = 0 ∨ b = n) ∧
      a1 * (n - a2) + a2 * (n - a3) + a3 * (n - a4) + a4 * (n - a5) + a5 * (n - a1)
      ≤ b * (n - a2) + a2 * (n - a3) + a3 * (n - a4) + a4 * (n - a5) + a5 * (n - b) := by
    rcases affine_le_endpoint n a1 (n - a2 - a5) 0 h1 h1' with h | h
    · exact ⟨0, Or.inl rfl, by nlinarith⟩
    · exact ⟨n, Or.inr rfl, by nlinarith⟩
  -- 第二步：把 a2 推到端点（系数是 n - a3 - b1）
  obtain ⟨b2, hb2m, hb2⟩ : ∃ b : ℤ, (b = 0 ∨ b = n) ∧
      b1 * (n - a2) + a2 * (n - a3) + a3 * (n - a4) + a4 * (n - a5) + a5 * (n - b1)
      ≤ b1 * (n - b) + b * (n - a3) + a3 * (n - a4) + a4 * (n - a5) + a5 * (n - b1) := by
    rcases affine_le_endpoint n a2 (n - a3 - b1) 0 h2 h2' with h | h
    · exact ⟨0, Or.inl rfl, by nlinarith⟩
    · exact ⟨n, Or.inr rfl, by nlinarith⟩
  -- 第三步：把 a3 推到端点（系数是 n - a4 - b2）
  obtain ⟨b3, hb3m, hb3⟩ : ∃ b : ℤ, (b = 0 ∨ b = n) ∧
      b1 * (n - b2) + b2 * (n - a3) + a3 * (n - a4) + a4 * (n - a5) + a5 * (n - b1)
      ≤ b1 * (n - b2) + b2 * (n - b) + b * (n - a4) + a4 * (n - a5) + a5 * (n - b1) := by
    rcases affine_le_endpoint n a3 (n - a4 - b2) 0 h3 h3' with h | h
    · exact ⟨0, Or.inl rfl, by nlinarith⟩
    · exact ⟨n, Or.inr rfl, by nlinarith⟩
  -- 第四步：把 a4 推到端点（系数是 n - a5 - b3）
  obtain ⟨b4, hb4m, hb4⟩ : ∃ b : ℤ, (b = 0 ∨ b = n) ∧
      b1 * (n - b2) + b2 * (n - b3) + b3 * (n - a4) + a4 * (n - a5) + a5 * (n - b1)
      ≤ b1 * (n - b2) + b2 * (n - b3) + b3 * (n - b) + b * (n - a5) + a5 * (n - b1) := by
    rcases affine_le_endpoint n a4 (n - a5 - b3) 0 h4 h4' with h | h
    · exact ⟨0, Or.inl rfl, by nlinarith⟩
    · exact ⟨n, Or.inr rfl, by nlinarith⟩
  -- 第五步：把 a5 推到端点（系数是 n - b1 - b4）
  obtain ⟨b5, hb5m, hb5⟩ : ∃ b : ℤ, (b = 0 ∨ b = n) ∧
      b1 * (n - b2) + b2 * (n - b3) + b3 * (n - b4) + b4 * (n - a5) + a5 * (n - b1)
      ≤ b1 * (n - b2) + b2 * (n - b3) + b3 * (n - b4) + b4 * (n - b) + b * (n - b1) := by
    rcases affine_le_endpoint n a5 (n - b1 - b4) 0 h5 h5' with h | h
    · exact ⟨0, Or.inl rfl, by nlinarith⟩
    · exact ⟨n, Or.inr rfl, by nlinarith⟩
  -- 现在五个变量都落在 {0, n}，32 种情形
  have hfin : b1 * (n - b2) + b2 * (n - b3) + b3 * (n - b4) + b4 * (n - b5) + b5 * (n - b1)
      ≤ 2 * n * n := by
    obtain rfl | rfl := hb1m <;>
    obtain rfl | rfl := hb2m <;>
    obtain rfl | rfl := hb3m <;>
    obtain rfl | rfl := hb4m <;>
    obtain rfl | rfl := hb5m <;>
    nlinarith [mul_nonneg hn hn]
  linarith

end Erdos23Sharp

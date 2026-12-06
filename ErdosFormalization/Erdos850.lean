module

/-
# #850 的近失配族：一条可证的定理

## 背景

Erdős #850 问：是否存在 `x ≠ y`，使得三个连续整数的**素因子集合**（radical）
逐位相同：

  `rad x = rad y`，`rad (x+1) = rad (y+1)`，`rad (x+2) = rad (y+2)`。

对 `x, y ≤ 5×10⁸` 的穷举（C# 筛，见 `erdos-analysis/cs/p850.cs`）找到 14 对
「前两个坐标相同」的配对，其中 13 对落在同一个族里：

  `y = x (x + 2)`  且  `rad (x+2) ⊆ rad x`。

（剩下那一对是 `(75, 1215)`，靠 `y+1 = 2⁴ (x+1)` 凑出第二坐标，不属于本族。）

本文件证明这条经验观察的两半都是定理：

* **完整性**：`rad (x+2) ⊆ rad x` 强迫 `x+2` 是 `2` 的幂
  （因为 `p ∣ x` 且 `p ∣ x+2` 迫使 `p ∣ 2`，故唯一的素因子是 `2`）。
  所以该族恰好是 `x = 2^m - 2`，穷举找到的 13 个成员之外不可能还有别的。
* **必败性**：对族中每个 `x`，第三坐标必然不同：
  `rad (x+2) = 2` 但 `rad (y+2) ≠ 2`（`y+2 ≡ 2 mod 4` 且 `y+2 > 2`）。

于是「`y = x(x+2)` 型近失配」不是巧合，而是唯一可能的形状，并且注定失败。
-/
public import Mathlib
open UniqueFactorizationMonoid

namespace Erdos850

/-! ## 一、幂的基本估计 -/

lemma two_le_two_pow {m : ℕ} (hm : 1 ≤ m) : 2 ≤ 2 ^ m := by
  calc (2 : ℕ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ m := pow_le_pow_right' (by norm_num) hm

lemma four_le_two_pow {m : ℕ} (hm : 2 ≤ m) : 4 ≤ 2 ^ m := by
  calc (4 : ℕ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ m := pow_le_pow_right' (by norm_num) hm

/-! ## 二、核心结构引理：相差 2 的两个数只有公共素因子 2 -/

/-- 若素数 `p` 同时整除 `x` 与 `x+2`，则 `p = 2`。 -/
theorem prime_dvd_two_of_dvd_of_dvd_add_two {x p : ℕ} (hp : p.Prime)
    (hx : p ∣ x) (hx2 : p ∣ x + 2) : p = 2 := by
  have h2 : p ∣ 2 := by
    have h := Nat.dvd_sub hx2 hx
    simpa using h
  have hp2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
  have hp2' : 2 ≤ p := hp.two_le
  omega

/-- **完整性**：若 `x+2` 的每个素因子都整除 `x`，则 `x+2` 是 `2` 的幂。 -/
theorem eq_two_pow_of_forall_prime_dvd {x : ℕ}
    (h : ∀ p, p.Prime → p ∣ x + 2 → p ∣ x) : ∃ m, x + 2 = 2 ^ m := by
  have hne : x + 2 ≠ 0 := by omega
  refine ⟨(x + 2).primeFactorsList.length, ?_⟩
  exact Nat.eq_prime_pow_of_unique_prime_dvd hne
    (fun {d} hp hpd => prime_dvd_two_of_dvd_of_dvd_add_two hp (h d hp hpd) hpd)

/-- 用素因子集合表述的完整性：`rad (x+2) ⊆ rad x ⟹ x+2 = 2^m`。 -/
theorem eq_two_pow_of_primeFactors_subset {x : ℕ} (hx : 2 ≤ x)
    (h : (x + 2).primeFactors ⊆ x.primeFactors) : ∃ m, x + 2 = 2 ^ m := by
  apply eq_two_pow_of_forall_prime_dvd
  intro p hp hpd
  have hx2ne : x + 2 ≠ 0 := by omega
  have hxne : x ≠ 0 := by omega
  have hmem : p ∈ (x + 2).primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hx2ne).mpr ⟨hp, hpd⟩
  exact (Nat.mem_primeFactors_of_ne_zero hxne).mp (h hmem) |>.2

/-! ## 三、`rad = 2` 等价于 `2` 的正幂 -/

/-- `2` 的幂的 radical 就是 `2`。 -/
theorem radical_two_pow {m : ℕ} (hm : m ≠ 0) : radical (2 ^ m) = 2 := by
  have h2 : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors (by norm_num)
  rw [Nat.radical_eq_prod_primeFactors, Nat.primeFactors_pow 2 hm, h2]
  simp

/-- **判据**：`rad n = 2` 当且仅当 `n` 是 `2` 的正幂。 -/
theorem radical_eq_two_iff {n : ℕ} (hn : n ≠ 0) :
    radical n = 2 ↔ ∃ j, 1 ≤ j ∧ n = 2 ^ j := by
  constructor
  · intro h
    have hpf : n.primeFactors = {2} := by
      have h2 : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors (by norm_num)
      rw [← Nat.primeFactors_radical, h, h2]
    have huniq : ∀ p, p.Prime → p ∣ n → p = 2 := by
      intro p hp hpd
      have hmem : p ∈ n.primeFactors :=
        (Nat.mem_primeFactors_of_ne_zero hn).mpr ⟨hp, hpd⟩
      rw [hpf] at hmem
      simpa using hmem
    have hj : n = 2 ^ n.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd hn (fun {d} hp hpd => huniq d hp hpd)
    have hlen : 1 ≤ n.primeFactorsList.length := by
      rcases Nat.eq_zero_or_pos n.primeFactorsList.length with h0 | hpos
      · exfalso
        have h1 : n = 1 := by rw [hj, h0]; simp
        rw [h1] at hpf
        simp at hpf
      · exact hpos
    exact ⟨_, hlen, hj⟩
  · rintro ⟨j, hj1, rfl⟩
    exact radical_two_pow (by omega)

/-! ## 四、族内三个坐标的计算 -/

/-- 族内第一坐标：`2 ∣ x` 使 `rad (x (x+2)) = rad x`（因为 `x+2` 的素因子只有 `2`）。 -/
theorem primeFactors_mul_add_two {x m : ℕ} (hm : 2 ≤ m) (hx2 : x + 2 = 2 ^ m) :
    (x * (x + 2)).primeFactors = x.primeFactors := by
  have hx0 : x ≠ 0 := by
    have h2 : 4 ≤ x + 2 := by rw [hx2]; exact four_le_two_pow hm
    omega
  have h2m : (2 : ℕ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2pf : (2 ^ m).primeFactors = {2} := by
    rw [Nat.primeFactors_pow 2 (by omega), Nat.Prime.primeFactors (by norm_num)]
  have h2x : 2 ∣ x := by
    have h1 : 2 ∣ x + 2 := by rw [hx2]; exact dvd_pow_self 2 (by omega)
    have h := Nat.dvd_sub h1 (dvd_refl 2)
    simpa using h
  have hmem : 2 ∈ x.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hx0).mpr ⟨by norm_num, h2x⟩
  rw [hx2, Nat.primeFactors_mul hx0 h2m, h2pf, Finset.union_singleton,
    Finset.insert_eq_of_mem hmem]

/-- 族内第一坐标（radical 形式）。 -/
theorem radical_mul_add_two {x m : ℕ} (hm : 2 ≤ m) (hx2 : x + 2 = 2 ^ m) :
    radical x = radical (x * (x + 2)) := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors,
    primeFactors_mul_add_two hm hx2]

/-- 族内第二坐标：`y + 1 = (x+1)²`，平方不改变素因子集合。 -/
theorem radical_add_one (x : ℕ) :
    radical (x + 1) = radical (x * (x + 2) + 1) := by
  have h : x * (x + 2) + 1 = (x + 1) ^ 2 := by ring
  rw [h, Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors,
    Nat.primeFactors_pow (x + 1) (by norm_num : (2 : ℕ) ≠ 0)]

/-- 族内第三坐标：必然不同。 -/
theorem radical_add_two_ne {x m : ℕ} (hm : 2 ≤ m) (hx2 : x + 2 = 2 ^ m) :
    radical (x + 2) ≠ radical (x * (x + 2) + 2) := by
  -- 左边是 2
  have hL : radical (x + 2) = 2 := by
    rw [hx2]
    exact radical_two_pow (by omega)
  intro h
  rw [hL] at h
  -- 右边也是 2，于是 y+2 必须是 2 的幂
  have hR : radical (x * (x + 2) + 2) = 2 := h.symm
  have hN0 : x * (x + 2) + 2 ≠ 0 := by positivity
  obtain ⟨j, hj1, hj⟩ := (radical_eq_two_iff hN0).mp hR
  -- 但 y+2 = 2 + 4(k²+k) 恒为 2 mod 4，且大于 2
  have h2x : 2 ∣ x := by
    have h1 : 2 ∣ x + 2 := by rw [hx2]; exact dvd_pow_self 2 (by omega)
    have h := Nat.dvd_sub h1 (dvd_refl 2)
    simpa using h
  obtain ⟨k, rfl⟩ := h2x
  have hmod : (2 * k * (2 * k + 2) + 2) % 4 = 2 := by
    have h1 : 2 * k * (2 * k + 2) + 2 = 4 * (k * k + k) + 2 := by ring
    rw [h1, show 4 * (k * k + k) + 2 = 2 + 4 * (k * k + k) by ring,
      Nat.add_mul_mod_self_left]
  have hge : 10 ≤ 2 * k * (2 * k + 2) + 2 := by
    have : 4 ≤ 2 * k + 2 := by
      have : 4 ≤ 2 ^ m := four_le_two_pow hm
      omega
    nlinarith
  have hj4 : 4 ≤ j := by
    rcases Nat.lt_or_ge j 4 with hlt | hge4
    · have hle : 2 ^ j ≤ 2 ^ 3 := pow_le_pow_right' (by norm_num) (by omega : j ≤ 3)
      norm_num at hle
      omega
    · exact hge4
  have hdvd : 4 ∣ 2 * k * (2 * k + 2) + 2 := by
    rw [hj]
    have : (2 : ℕ) ^ 2 ∣ 2 ^ j := pow_dvd_pow 2 (by omega)
    simpa using this
  have hzero : (2 * k * (2 * k + 2) + 2) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [hzero] at hmod
  norm_num at hmod

/-! ## 五、主定理 -/

/-- **#850 近失配族定理**。若 `x + 2 = 2^m`（`m ≥ 2`），令 `y = x(x+2)`，则

* `rad x = rad y`，
* `rad (x+1) = rad (y+1)`，
* `rad (x+2) ≠ rad (y+2)`。

即：这一族把前两个坐标做到完全一致，却在第三个坐标上必然失败。 -/
theorem family_third_coord_ne {x m : ℕ} (hm : 2 ≤ m) (hx2 : x + 2 = 2 ^ m) :
    radical x = radical (x * (x + 2)) ∧
    radical (x + 1) = radical (x * (x + 2) + 1) ∧
    radical (x + 2) ≠ radical (x * (x + 2) + 2) :=
  ⟨radical_mul_add_two hm hx2, radical_add_one x, radical_add_two_ne hm hx2⟩

/-- **完整性（逆向）**：若 `y = x(x+2)` 使前两个坐标相同，则 `x+2` 必是 `2` 的幂。
    这是「穷举找到的 13 个成员之外没有别的」的依据。 -/
theorem family_complete {x : ℕ} (hx : 2 ≤ x)
    (h : radical x = radical (x * (x + 2))) : ∃ m, x + 2 = 2 ^ m := by
  apply eq_two_pow_of_primeFactors_subset hx
  have hpf : x.primeFactors = (x * (x + 2)).primeFactors := by
    have := congrArg Nat.primeFactors h
    rwa [Nat.primeFactors_radical, Nat.primeFactors_radical] at this
  intro p hp
  rw [hpf, Nat.primeFactors_mul (by omega : x ≠ 0) (by omega : x + 2 ≠ 0)]
  exact Finset.mem_union_right _ hp

/-- **推论**：不存在 `x ≥ 2` 使 `y = x(x+2)` 给出 #850 的三坐标全等。
    即：这一形状对 #850 完全无效，不需要任何搜索。 -/
theorem no_solution_mul_add_two {x : ℕ} (hx : 2 ≤ x)
    (h1 : radical x = radical (x * (x + 2))) :
    radical (x + 2) ≠ radical (x * (x + 2) + 2) := by
  obtain ⟨m, hm⟩ := family_complete hx h1
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · have hle : 2 ^ m ≤ 2 ^ 1 := pow_le_pow_right' (by norm_num) (by omega : m ≤ 1)
      norm_num at hle
      omega
    · exact h
  exact radical_add_two_ne hm2 hm

end Erdos850

module

/-
  Erdős #647 —— 窗口条件的骨架（verified）

  #647 的第三条开放陈述 variants.infinite 说的是：
    对每个 k，集合 { n | ∀ m ∈ (n-k, n), m + τ(m) ≤ n+2 } 无限。
  令 i = n - m，条件即 τ(n-i) ≤ i+2 对 1 ≤ i ≤ k-1 成立。

  把 10^11 以内的全部"深窗口"见证（L(n) ≥ 9 的 36 个）拆开后发现同一个骨架：
  除 n ∈ {10,12,24} 外，**全部 33 个都被 2520 整除**，且 n-i = i·p_i（p_i 素数）。

  本文件把这条骨架背后的两件算术事实固化成定理：

  (1) two_mul_card_divisors_le : 2·τ(i) ≤ i+2 对一切 i 成立。
      有了它，"n ≡ 0 mod lcm(1..k-1) 且 n/i - 1 是素数" 就**足以**推出
      τ(n-i) = 2·τ(i) ≤ i+2 对一切 i ≤ k-1 成立，从而 L(n) ≥ k。
      也就是说窗口条件被归约成一组独立的多重素数条件（prime k-tuple），
      这正是它按 (ln X)^-(k-1) 衰减的原因。

  (2) three_dvd_of_triple_prime : 若 m ≥ 5 且 m-1, 2m-1 都是素数，则 3 ∣ m。
      这是"为什么是 24 而不是 8"的那一块：n = 8m 时
        n-1 = 8m-1,  n-2 = 2(4m-1),  n-4 = 4(2m-1),  n-8 = 8(m-1)，
      要求后三个的约化因子都是素数；其中两条 mod 3 互相排斥，只剩 m ≡ 0 (mod 3)。
      注意：这只解释 3，**不**解释 5 和 7。5 另有退化论证，
      7 目前只有经验富集（L≥6 时 49% vs 基线 14%），没有推导。
-/
public import Mathlib
namespace Erdos647

/-- τ(i) 的记号：#i.divisors。 -/
noncomputable def tau (i : ℕ) : ℕ := (i.divisors).card

/-- 关键计数引理：2·τ(i) ≤ i + 2。
    证明：i 的真因子都 ≤ i/2（因为 i = d·k 且 k ≥ 2 ⇒ i ≥ 2d），
    故 τ(i) - 1 ≤ i/2。 -/
theorem two_mul_card_divisors_le (i : ℕ) : 2 * (i.divisors).card ≤ i + 2 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · have hmem : i ∈ i.divisors := Nat.mem_divisors_self i hi.ne'
    have hsub : (i.divisors).erase i ⊆ Finset.Icc 1 (i / 2) := by
      intro d hd
      rw [Finset.mem_erase] at hd
      obtain ⟨hne, hdvd⟩ := hd
      rw [Nat.mem_divisors] at hdvd
      obtain ⟨hdvd, -⟩ := hdvd
      obtain ⟨k, hk⟩ := hdvd
      have hk2 : 2 ≤ k := by
        rcases Nat.lt_or_ge k 2 with h | h
        · interval_cases k
          · omega
          · omega
        · exact h
      have hd1 : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · subst h; omega
        · exact h
      rw [Finset.mem_Icc]
      refine ⟨hd1, ?_⟩
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
      nlinarith [hk]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem, Nat.card_Icc] at hcard
    simp only [Nat.add_sub_cancel] at hcard
    have h1 : (i.divisors).card ≤ i / 2 + 1 := by omega
    have h2 : 2 * (i / 2) ≤ i := Nat.mul_div_le i 2
    omega

/-- 若 m ≥ 5 且 m-1, 2m-1 都是素数，则 3 ∣ m。 -/
theorem three_dvd_of_triple_prime {m : ℕ}
    (hm : 5 ≤ m) (h1 : (m - 1).Prime) (h2 : (2 * m - 1).Prime) : 3 ∣ m := by
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h | h | h
  · exact Nat.dvd_of_mod_eq_zero h
  · exfalso
    have hdvd : 3 ∣ m - 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    have := h1.eq_one_or_self_of_dvd 3 hdvd
    omega
  · exfalso
    have hdvd : 3 ∣ 2 * m - 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    have := h2.eq_one_or_self_of_dvd 3 hdvd
    omega

/-- `i = 7` 那一格能容忍半素数的精确形式：
    若 7 ∤ k 且 τ(k) ≤ 4，则 τ(7k) = 2·τ(k) ≤ 8 ≤ 9。

    注意它的地位：这**不是** `7 ∣ n` 的推导（那个来自六个剩余类逐类判死，
    见 SCREEN.md §5b-4），而是说明 `m ≡ 0 (mod 7)` 这一类为什么能"长得松"——
    33 个大见证里 28 个的 (n-7)/7 恰是半素数，正是靠这一格放行。 -/
theorem tau_seven_mul_le {k : ℕ} (hk : ¬ 7 ∣ k) (h : (k.divisors).card ≤ 4) :
    ((7 * k).divisors).card ≤ 9 := by
  have hp : Nat.Prime 7 := by norm_num
  have hcop : Nat.Coprime 7 k := hp.coprime_iff_not_dvd.mpr hk
  rw [hcop.card_divisors_mul]
  have h7 : (Nat.divisors 7).card = 2 := by decide
  rw [h7]
  omega

/-- mod 7 六类判死的算术核心。对 `r = 1..6`：
    `7r ∣ n − r` 时 `n − r = 7r·u`，只要 `u > 1` 就有 `τ(n−r) > r+2`（该槽的上界）。

    这条不等式就是"六类各在自己那一格 `i = r` 上死掉"的全部数值内容——
    `2·τ(7r)` 对 `r=1..6` 是 `4, 8, 8, 12, 8, 16`，都严格大于 `r+2 = 3, 4, 5, 6, 7, 8`。 -/
theorem seven_r_tight (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ 6) :
    r + 2 < 2 * (7 * r).divisors.card := by
  interval_cases r <;> decide

end Erdos647


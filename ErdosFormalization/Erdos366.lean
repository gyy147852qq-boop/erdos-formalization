module

/-
  Erdős #366 —— 搜索判据的精确性（verified checker）

  #366 的两条开放陈述是
      erdos_366          : ∃ n > 0, (2).Full n ∧ (3).Full (n+1)
      erdos_366.weaker   : ∃ n > 0, (3).Full n ∧ (3).Full (n+1)
  其中 (k).Full n := ∀ p, p.Prime → p ∣ n → p^k ∣ n。

  穷举程序 p366.cs 的做法：
    1. 生成所有 3-full 数 m（DFS，每个素因子指数 ≥ 3）；
    2. 对 n = m - 1 判定是否 2-full：只试除到 10^5，余因子 r 若能写成平方或立方则判为 2-full。

  第 2 步不是显然的，本文件证明它在这里是**精确**的：
  若 0 < n < B^4 且 n 的所有素因子都 > B，则
      2-full n  ⟺  n = 1 或 n 是完全平方 或 n 是完全立方。
  取 B = 10^5 即 B^4 = 10^20 > 2^64，正好覆盖程序的整个搜索范围。

  于是「试除到 10^5 + 余因子平方/立方判定」与「2-full」严格等价，
  该穷举的结论不依赖任何未经验证的数论直觉。
-/
public import Mathlib
namespace Erdos366

/-- n 是 k-full：每个整除 n 的素数 p 都满足 p^k ∣ n。 -/
def Full (k n : ℕ) : Prop := ∀ p, p.Prime → p ∣ n → p ^ k ∣ n

theorem full_two_one : Full 2 1 := by
  intro p hp hdvd
  exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one

theorem full_two_of_sq (a : ℕ) : Full 2 (a ^ 2) := by
  intro p hp hdvd
  have hpa : p ∣ a := hp.dvd_of_dvd_pow hdvd
  obtain ⟨c, rfl⟩ := hpa
  exact ⟨c ^ 2, by ring⟩

theorem full_two_of_cube (a : ℕ) : Full 2 (a ^ 3) := by
  intro p hp hdvd
  have hpa : p ∣ a := hp.dvd_of_dvd_pow hdvd
  obtain ⟨c, rfl⟩ := hpa
  exact ⟨p * c ^ 3, by ring⟩

/-- 核心引理：在两条结构假设下，2-full 只能是 1、平方或立方。 -/
theorem full_two_eq_one_or_sq_or_cube {B n : ℕ} (hB : 0 < B) (hn0 : 0 < n)
    (hnB : n < B ^ 4) (hfac : ∀ p, p.Prime → p ∣ n → B < p) (hfull : Full 2 n) :
    n = 1 ∨ (∃ a, n = a ^ 2) ∨ (∃ a, n = a ^ 3) := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · -- n = 1
    exact Or.inl (by omega)
  · right
    set S := n.primeFactors with hS
    have hne : n ≠ 0 := hn0.ne'
    have hprod : ∏ p ∈ S, p ^ n.factorization p = n :=
      (Nat.prod_primeFactors_pow_factorization hne).symm
    have hmem : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hdvd : ∀ p ∈ S, p ∣ n := fun p hp => Nat.dvd_of_mem_primeFactors hp
    have hBlt : ∀ p ∈ S, B < p := fun p hp => hfac p (hmem p hp) (hdvd p hp)
    have hexp : ∀ p ∈ S, 2 ≤ n.factorization p := by
      intro p hp
      exact (hmem p hp).pow_dvd_iff_le_factorization hne |>.mp (hfull p (hmem p hp) (hdvd p hp))
    by_cases hcard : 1 < S.card
    · -- 两个不同素因子 p ≠ q：则 p^2 q^2 ∣ n，但 p^2 q^2 > B^4 > n，矛盾
      exfalso
      obtain ⟨p, hpS, q, hqS, hpq⟩ := Finset.one_lt_card.mp hcard
      have hpp : p.Prime := hmem p hpS
      have hqp : q.Prime := hmem q hqS
      have hp2 : p ^ 2 ∣ n := hfull p hpp (hdvd p hpS)
      have hq2 : q ^ 2 ∣ n := hfull q hqp (hdvd q hqS)
      have hcop : Nat.Coprime (p ^ 2) (q ^ 2) := Nat.coprime_pow_primes 2 2 hpp hqp hpq
      have hdvd4 : p ^ 2 * q ^ 2 ∣ n := hcop.mul_dvd_of_dvd_of_dvd hp2 hq2
      have hle : p ^ 2 * q ^ 2 ≤ n := Nat.le_of_dvd hn0 hdvd4
      have hBp : B < p := hBlt p hpS
      have hBq : B < q := hBlt q hqS
      have hgt : B ^ 4 < p ^ 2 * q ^ 2 := by
        calc B ^ 4 = B ^ 2 * B ^ 2 := by ring
          _ < p ^ 2 * q ^ 2 := by gcongr
      omega
    · -- 至多一个素因子：n = p ^ a
      have hle1 : S.card ≤ 1 := by omega
      have huniq : ∀ a ∈ S, ∀ b ∈ S, a = b := Finset.card_le_one.mp hle1
      rcases Finset.eq_empty_or_nonempty S with hemp | ⟨p, hpS⟩
      · rw [hemp] at hprod
        simp at hprod
        omega
      · have hsingle : S = {p} := by
          refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hpS, ?_⟩
          intro b hb
          exact huniq b hb p hpS
        rw [hsingle] at hprod
        simp only [Finset.prod_singleton] at hprod
        have hpp : p.Prime := hmem p hpS
        have hp2 : 2 ≤ p := hpp.two_le
        have hBp : B < p := hBlt p hpS
        have ha2 : 2 ≤ n.factorization p := hexp p hpS
        have ha3 : n.factorization p ≤ 3 := by
          by_contra hcon
          push Not at hcon
          have hge : p ^ 4 ≤ p ^ n.factorization p :=
            Nat.pow_le_pow_right (by omega) hcon
          have hlt : n < p ^ 4 := by
            have hB4 : B ^ 4 < p ^ 4 := by gcongr
            omega
          omega
        have hcases : n.factorization p = 2 ∨ n.factorization p = 3 := by omega
        rcases hcases with hc | hc
        · left
          exact ⟨p, by rw [← hprod, hc]⟩
        · right
          exact ⟨p, by rw [← hprod, hc]⟩

/-- 判据的精确性：`2-full` 与「1 或平方或立方」在搜索范围内等价。 -/
theorem full_two_iff {B n : ℕ} (hB : 0 < B) (hn0 : 0 < n) (hnB : n < B ^ 4)
    (hfac : ∀ p, p.Prime → p ∣ n → B < p) :
    Full 2 n ↔ n = 1 ∨ (∃ a, n = a ^ 2) ∨ (∃ a, n = a ^ 3) := by
  constructor
  · exact full_two_eq_one_or_sq_or_cube hB hn0 hnB hfac
  · rintro (rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact full_two_one
    · exact full_two_of_sq a
    · exact full_two_of_cube a

/-- 程序实际使用的实例：B = 10^5，覆盖 n < 10^20 > 2^64。
即：试除到 10^5 后，余因子是完全平方或完全立方 ⟺ n 是 2-full。 -/
theorem checker_10_5 {n : ℕ} (hn0 : 0 < n) (hnB : n < 100000 ^ 4)
    (hfac : ∀ p, p.Prime → p ∣ n → 100000 < p) :
    Full 2 n ↔ n = 1 ∨ (∃ a, n = a ^ 2) ∨ (∃ a, n = a ^ 3) :=
  full_two_iff (by norm_num) hn0 hnB hfac

end Erdos366

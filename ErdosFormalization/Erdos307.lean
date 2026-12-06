module

/-
# Erdős #307：解的代数结构

## 问题

Barbeau (1976) 问：是否存在两个有限素数集 `P`, `Q`，使

  `(∑_{p∈P} 1/p) · (∑_{q∈Q} 1/q) = 1` ?

## 本文件证明的结构定理

记 `den P = ∏_{p∈P} p`，`num P = ∑_{p∈P} ∏_{p'∈P, p'≠p} p'`，则

  `∑_{p∈P} 1/p = num P / den P`，且 `gcd (num P) (den P) = 1`。

**主定理**：若 `(∑1/p)(∑1/q) = 1`，则必有

  `num P = den Q`  且  `num Q = den P`。

于是 **`Q` 被 `P` 唯一决定**（`Q` 恰为 `num P` 的素因子集合），
二维搜索塌缩成一维；`P` 与 `Q` 还自动不交（因为 `den P ∣ num Q` 且 `gcd (num Q) (den Q) = 1`）。

## 证明的骨架

1. `p ∈ P` 是素数 ⟹ `p ∤ num P`：把 `num P` 按 `p` 那一项拆开，
   其余每项都被 `p` 整除，故 `num P ≡ ∏_{p'≠p} p' (mod p)`，而后者不被 `p` 整除。
2. 由 `num P · num Q = den P · den Q`，对每个 `p ∈ P` 有 `p ∣ num Q`
   （`p ∣ den P`，且 `p ∤ num P`，用 Euclid 引理）；素因子互素 ⟹ `den P ∣ num Q`。
   对称地 `den Q ∣ num P`。
3. 写成 `num Q = den P · u`、`num P = den Q · v`，代回得 `(den P · den Q) · (u·v) = den P · den Q`，
   消去得 `u·v = 1`，故 `u = v = 1`。
-/
public import Mathlib
namespace Erdos307

open Finset

/-- 分母：素数集之积。 -/
def den (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

/-- 分子：`∑_p ∏_{p'≠p} p'`，即 `den P · ∑ 1/p`。 -/
def num (P : Finset ℕ) : ℕ := ∑ p ∈ P, ∏ p' ∈ P.erase p, p'

lemma den_ne_zero {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : den P ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact (hP p hp).ne_zero

/-- **核心引理**：`p ∈ P` 为素数时，`p` 不整除 `num P`。 -/
theorem not_dvd_num {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hp : p ∈ P) :
    ¬ p ∣ num P := by
  classical
  have hpp : p.Prime := hP p hp
  -- 把 num P 拆成「p 那一项」+「其余项」
  have hsplit : num P =
      (∏ p' ∈ P.erase p, p') + ∑ p' ∈ P.erase p, ∏ q ∈ P.erase p', q := by
    rw [num]
    exact (Finset.add_sum_erase P (fun x => ∏ q ∈ P.erase x, q) hp).symm
  rw [hsplit]
  intro hcon
  -- 其余每一项都被 p 整除
  have hS : p ∣ ∑ p' ∈ P.erase p, ∏ q ∈ P.erase p', q := by
    apply Finset.dvd_sum
    intro p' hp'
    apply Finset.dvd_prod_of_mem (f := id)
    rw [Finset.mem_erase]
    exact ⟨(Finset.mem_erase.mp hp').1.symm, hp⟩
  have hA : p ∣ ∏ p' ∈ P.erase p, p' := by
    have h := Nat.dvd_sub hcon hS
    simpa using h
  -- 但 p 与这个乘积互素
  have hcop : Nat.Coprime p (∏ p' ∈ P.erase p, p') := by
    apply Nat.Coprime.prod_right
    intro q hq
    have hqne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hqp : q.Prime := hP q (Finset.mem_of_mem_erase hq)
    exact (Nat.coprime_primes hpp hqp).mpr (fun heq => hqne heq.symm)
  have h1 : p ∣ 1 := by
    have : p ∣ p.gcd (∏ p' ∈ P.erase p, p') := Nat.dvd_gcd (dvd_refl p) hA
    rwa [hcop] at this
  have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) h1
  have h2 : 2 ≤ p := hpp.two_le
  omega

/-- 互不相同的素数之积整除 `n`，若每个素数都整除 `n`。 -/
theorem prod_dvd_of_forall {n : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (h : ∀ p ∈ S, p ∣ n) : (∏ p ∈ S, p) ∣ n := by
  classical
  revert hS h
  refine Finset.induction
    (motive := fun S => (∀ p ∈ S, p.Prime) → (∀ p ∈ S, p ∣ n) → (∏ p ∈ S, p) ∣ n) ?_ ?_ S
  · intro _ _
    simp
  · intro a s ha ih hS h
    rw [Finset.prod_insert ha]
    have ha' : a.Prime := hS a (Finset.mem_insert_self a s)
    have hSs : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hs : ∀ p ∈ s, p ∣ n := fun p hp => h p (Finset.mem_insert_of_mem hp)
    have h1 : a ∣ n := h a (Finset.mem_insert_self a s)
    have h2 : (∏ p ∈ s, p) ∣ n := ih hSs hs
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp' : p.Prime := hSs p hp
      have hne : p ≠ a := by
        intro he
        rw [he] at hp
        exact ha hp
      exact (Nat.coprime_primes ha' hp').mpr (fun heq => hne heq.symm)
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

/-- 由乘积等式推出 `den P ∣ num Q`。 -/
theorem den_dvd_num {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (_hQ : ∀ q ∈ Q, q.Prime)
    (h : num P * num Q = den P * den Q) : den P ∣ num Q := by
  apply prod_dvd_of_forall P hP
  intro p hp
  have hpp : p.Prime := hP p hp
  have hd : p ∣ den P := by
    rw [den]
    exact Finset.dvd_prod_of_mem id hp
  have hdvd : p ∣ num P * num Q := by
    rw [h]
    exact hd.mul_right (den Q)
  rcases hpp.dvd_mul.mp hdvd with hc | hc
  · exact absurd hc (not_dvd_num hP hp)
  · exact hc

/-- **#307 结构定理**：若 `(∑1/p)(∑1/q) = 1`，则 `num P = den Q` 且 `num Q = den P`。 -/
theorem main {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h : num P * num Q = den P * den Q) : num P = den Q ∧ num Q = den P := by
  classical
  have h1 : den P ∣ num Q := den_dvd_num hP hQ h
  have h2 : den Q ∣ num P := by
    have h' : num Q * num P = den Q * den P := by
      rw [mul_comm (num Q) (num P), mul_comm (den Q) (den P)]
      exact h
    exact den_dvd_num hQ hP h'
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  have hne : den P * den Q ≠ 0 :=
    mul_ne_zero (den_ne_zero hP) (den_ne_zero hQ)
  have h4 : den P * den Q * (u * v) = den P * den Q * 1 := by
    rw [mul_one]
    calc den P * den Q * (u * v) = (den Q * v) * (den P * u) := by ring
      _ = num P * num Q := by rw [hv, hu]
      _ = den P * den Q := h
  have h5 : u * v = 1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne) h4
  have hu1 : u = 1 := Nat.eq_one_of_dvd_one ⟨v, h5.symm⟩
  have hv1 : v = 1 := Nat.eq_one_of_dvd_one ⟨u, by rw [mul_comm]; exact h5.symm⟩
  constructor
  · rw [hv, hv1, mul_one]
  · rw [hu, hu1, mul_one]

/-- 推论：`P` 与 `Q` 不交。 -/
theorem disjoint {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h : num P * num Q = den P * den Q) : Disjoint P Q := by
  classical
  obtain ⟨hPeq, -⟩ := main hP hQ h
  rw [Finset.disjoint_left]
  intro p hpP hpQ
  have hdvd : p ∣ den Q := Finset.dvd_prod_of_mem (f := id) hpQ
  rw [← hPeq] at hdvd
  exact not_dvd_num hP hpP hdvd

/-- 桥：`∑_{p∈P} 1/p = num P / den P`（在 ℚ 中）。 -/
theorem sum_recip (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ p ∈ P, (1 : ℚ) / p = (num P : ℚ) / (den P : ℚ) := by
  classical
  have hden : (den P : ℚ) ≠ 0 := by exact_mod_cast den_ne_zero hP
  have hterm : ∀ p ∈ P, (den P : ℚ) * ((1 : ℚ) / p) = ((∏ p' ∈ P.erase p, p' : ℕ) : ℚ) := by
    intro p hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
    have hprod_nat : (∏ p' ∈ P.erase p, p') * p = den P := by
      rw [den]
      simpa using Finset.prod_erase_mul P id hp
    have hprod : ((∏ p' ∈ P.erase p, p' : ℕ) : ℚ) * (p : ℚ) = (den P : ℚ) := by
      rw [← Nat.cast_mul, hprod_nat]
    rw [← hprod]
    field_simp
  have key : (den P : ℚ) * (∑ p ∈ P, (1 : ℚ) / p) = (num P : ℚ) := by
    rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm]
    rw [← Nat.cast_sum, num]
  rw [eq_div_iff hden, mul_comm]
  exact key

/-- **#307 结构定理（原式版本）**：
若 `(∑_{p∈P} 1/p)·(∑_{q∈Q} 1/q) = 1`，则 `num P = den Q` 且 `num Q = den P`。 -/
theorem main' {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (h : (∑ p ∈ P, (1 : ℚ) / p) * (∑ q ∈ Q, (1 : ℚ) / q) = 1) :
    num P = den Q ∧ num Q = den P := by
  classical
  rw [sum_recip P hP, sum_recip Q hQ] at h
  have hdenP : (den P : ℚ) ≠ 0 := by exact_mod_cast den_ne_zero hP
  have hdenQ : (den Q : ℚ) ≠ 0 := by exact_mod_cast den_ne_zero hQ
  have hcast : ((num P * num Q : ℕ) : ℚ) = ((den P * den Q : ℕ) : ℚ) := by
    push_cast
    field_simp at h
    linarith
  exact main hP hQ (Nat.cast_injective hcast)

/-- **完整刻画**：原式 `(∑1/p)(∑1/q) = 1` 与整数结构等式 `num P = den Q ∧ num Q = den P`
互为充要条件。左推右是 `main'`，右推左一次代入即可。 -/
theorem structure_iff {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime) :
    (∑ p ∈ P, (1 : ℚ) / p) * (∑ q ∈ Q, (1 : ℚ) / q) = 1 ↔
      (num P = den Q ∧ num Q = den P) := by
  constructor
  · intro h
    exact main' hP hQ h
  · rintro ⟨h1, h2⟩
    have hP0 : (den P : ℚ) ≠ 0 := by exact_mod_cast den_ne_zero hP
    have hQ0 : (den Q : ℚ) ≠ 0 := by exact_mod_cast den_ne_zero hQ
    rw [sum_recip P hP, sum_recip Q hQ, h1, h2]
    field_simp

end Erdos307

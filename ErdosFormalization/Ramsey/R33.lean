module

public import Mathlib
open Finset

namespace Ramsey33S

/-- K₆ 的任意 2-边着色必含单色三角形。

    这是 R(3,3)=6 上界的**结构性证明**（鸽巢 + 分情况），
    不是穷举 —— 不依赖 decide / native_decide，纯逻辑推导。 -/
theorem mono_triangle_six (c : Fin 6 → Fin 6 → Bool)
    (hsym : ∀ i j, c i j = c j i) :
    ∃ a b d : Fin 6, a ≠ b ∧ b ≠ d ∧ a ≠ d ∧
      ((c a b = true ∧ c b d = true ∧ c a d = true) ∨
       (c a b = false ∧ c b d = false ∧ c a d = false)) := by
  classical
  -- 顶点 0 的五个非零邻居
  let S : Finset (Fin 6) := univ.erase 0
  have hS : S.card = 5 := by simp [S]
  -- 按 c 0 · 的颜色二分
  let T : Finset (Fin 6) := S.filter (fun x => c 0 x = true)
  let U : Finset (Fin 6) := S.filter (fun x => c 0 x = false)
  have hTU : T ∪ U = S := by
    ext x
    simp only [T, U, mem_union, mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases hc : c 0 x = true
      · exact Or.inl ⟨hx, hc⟩
      · exact Or.inr ⟨hx, by cases hv : c 0 x <;> simp_all⟩
  have hdisj : Disjoint T U := by
    rw [disjoint_left]
    intro x hxT hxU
    simp only [T, U, mem_filter] at hxT hxU
    rw [hxT.2] at hxU
    exact absurd hxU.2 (by simp)
  have hcard : T.card + U.card = 5 := by
    rw [← card_union_of_disjoint hdisj, hTU, hS]
  have h3 : 3 ≤ T.card ∨ 3 ≤ U.card := by omega

  -- 红色一侧：A ⊆ T 三个点
  have key : ∀ A : Finset (Fin 6), A.card = 3 → A ⊆ T →
      ∃ a b d : Fin 6, a ≠ b ∧ b ≠ d ∧ a ≠ d ∧
        ((c a b = true ∧ c b d = true ∧ c a d = true) ∨
         (c a b = false ∧ c b d = false ∧ c a d = false)) := by
    intro A hAc hAT
    rw [card_eq_three] at hAc
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := hAc
    have haT : a ∈ T := hAT (by simp)
    have hbT : b ∈ T := hAT (by simp)
    have hdT : d ∈ T := hAT (by simp)
    have ha : c 0 a = true := (mem_filter.mp haT).2
    have hb : c 0 b = true := (mem_filter.mp hbT).2
    have hd : c 0 d = true := (mem_filter.mp hdT).2
    have h0a : 0 ≠ a := by
      have h : a ∈ S := (mem_filter.mp haT).1
      simp [S] at h
      exact Ne.symm h
    have h0b : 0 ≠ b := by
      have h : b ∈ S := (mem_filter.mp hbT).1
      simp [S] at h
      exact Ne.symm h
    have h0d : 0 ≠ d := by
      have h : d ∈ S := (mem_filter.mp hdT).1
      simp [S] at h
      exact Ne.symm h
    by_cases hab' : c a b = true
    · exact ⟨0, a, b, h0a, hab, h0b, Or.inl ⟨ha, hab', hb⟩⟩
    · have hab'' : c a b = false := by
        cases hv : c a b
        · rfl
        · exact absurd hv hab'
      by_cases hbd' : c b d = true
      · exact ⟨0, b, d, h0b, hbd, h0d, Or.inl ⟨hb, hbd', hd⟩⟩
      · have hbd'' : c b d = false := by
          cases hv : c b d
          · rfl
          · exact absurd hv hbd'
        by_cases had' : c a d = true
        · exact ⟨0, a, d, h0a, had, h0d, Or.inl ⟨ha, had', hd⟩⟩
        · have had'' : c a d = false := by
            cases hv : c a d
            · rfl
            · exact absurd hv had'
          exact ⟨a, b, d, hab, hbd, had, Or.inr ⟨hab'', hbd'', had''⟩⟩

  -- 蓝色一侧：对称
  have keyU : ∀ A : Finset (Fin 6), A.card = 3 → A ⊆ U →
      ∃ a b d : Fin 6, a ≠ b ∧ b ≠ d ∧ a ≠ d ∧
        ((c a b = true ∧ c b d = true ∧ c a d = true) ∨
         (c a b = false ∧ c b d = false ∧ c a d = false)) := by
    intro A hAc hAU
    rw [card_eq_three] at hAc
    obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := hAc
    have haU : a ∈ U := hAU (by simp)
    have hbU : b ∈ U := hAU (by simp)
    have hdU : d ∈ U := hAU (by simp)
    have ha : c 0 a = false := (mem_filter.mp haU).2
    have hb : c 0 b = false := (mem_filter.mp hbU).2
    have hd : c 0 d = false := (mem_filter.mp hdU).2
    have h0a : 0 ≠ a := by
      have h : a ∈ S := (mem_filter.mp haU).1
      simp [S] at h
      exact Ne.symm h
    have h0b : 0 ≠ b := by
      have h : b ∈ S := (mem_filter.mp hbU).1
      simp [S] at h
      exact Ne.symm h
    have h0d : 0 ≠ d := by
      have h : d ∈ S := (mem_filter.mp hdU).1
      simp [S] at h
      exact Ne.symm h
    by_cases hab' : c a b = false
    · exact ⟨0, a, b, h0a, hab, h0b, Or.inr ⟨ha, hab', hb⟩⟩
    · have hab'' : c a b = true := by
        cases hv : c a b
        · exact absurd hv hab'
        · rfl
      by_cases hbd' : c b d = false
      · exact ⟨0, b, d, h0b, hbd, h0d, Or.inr ⟨hb, hbd', hd⟩⟩
      · have hbd'' : c b d = true := by
          cases hv : c b d
          · exact absurd hv hbd'
          · rfl
        by_cases had' : c a d = false
        · exact ⟨0, a, d, h0a, had, h0d, Or.inr ⟨ha, had', hd⟩⟩
        · have had'' : c a d = true := by
            cases hv : c a d
            · exact absurd hv had'
            · rfl
          exact ⟨a, b, d, hab, hbd, had, Or.inl ⟨hab'', hbd'', had''⟩⟩

  rcases h3 with hT3 | hU3
  · obtain ⟨A, hA_sub, hA_card⟩ := exists_subset_card_eq hT3
    exact key A hA_card hA_sub
  · obtain ⟨A, hA_sub, hA_card⟩ := exists_subset_card_eq hU3
    exact keyU A hA_card hA_sub

#print axioms mono_triangle_six

end Ramsey33S

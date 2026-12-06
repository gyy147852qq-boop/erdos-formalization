module

public import Mathlib
/-!
# Erdős #23, n = 3 的前半段：边数少时 tau ≤ 9

## 目标

对 15 个顶点的图 G（**不需要三角形-free**），若 |E| ≤ 18，则存在二部子图 H ≤ G
使得 |E(G) \ E(H)| ≤ 9。

## 路线

`tau G = |E| - maxcut G`。取**最大割** (s, sᶜ)。局部最优性给：对每个 v，
它在同侧的邻居数 ≤ 它在跨侧的邻居数。两侧求和即得 `2 * cut ≥ m`，于是
`tau ≤ m - m/2 = m/2`，m ≤ 18 时 `tau ≤ 9`。

## 与 Mathlib 的关系

Mathlib 有 `SimpleGraph.between s t`（连接 s 与 t 的边组成的子图）、
`between_le`（它是 G 的子图）、`between_isBipartite`（s、t 不交时它是二部的）。
缺的是「最大割」这个概念本身，所以这里补一个。
-/

open Finset

namespace Erdos23N3

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- 割 (s, sᶜ) 的跨边数：即 `G.between s sᶜ` 的边数。 -/
def cutSize (s : Finset V) : ℕ :=
  (G.between (↑s : Set V) (↑sᶜ : Set V)).edgeFinset.card

/-- `v` 在 `s` 内的邻居（不含 v 自己）的个数。 -/
def degIn (v : V) (s : Finset V) : ℕ := (G.neighborFinset v ∩ s.erase v).card

/-- `v` 在 `s` 外的邻居的个数。 -/
def degOut (v : V) (s : Finset V) : ℕ := (G.neighborFinset v ∩ sᶜ).card

/-- `v ∈ s` 时，between 图里 v 的邻居就是 v 在 `G` 中且在 `sᶜ` 里的那些邻居。 -/
lemma neighborFinset_between_eq {v : V} {s : Finset V} (hv : v ∈ s) :
    (G.between (↑s : Set V) (↑sᶜ : Set V)).neighborFinset v
      = G.neighborFinset v ∩ sᶜ := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, SimpleGraph.between_adj, mem_inter,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨hadj, hcase⟩
    refine ⟨hadj, ?_⟩
    rcases hcase with ⟨_, hw⟩ | ⟨hv', _⟩
    · simpa using hw
    · exact absurd hv (by simpa using hv')
  · rintro ⟨hadj, hw⟩
    refine ⟨hadj, Or.inl ⟨hv, ?_⟩⟩
    simpa using hw

/-- 关键恒等式：`v ∈ s` 时，它到 `sᶜ` 的邻居数恰好等于它在 between 图里的度数。 -/
lemma deg_between_eq_degOut {v : V} {s : Finset V} (hv : v ∈ s) :
    (G.between (↑s : Set V) (↑sᶜ : Set V)).degree v = degOut G v s := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_between_eq G hv]
  rfl

/-- 握手：`cutSize` 等于 `s` 一侧所有点到对面的邻居数之和。 -/
lemma cutSize_eq_sum_degOut (s : Finset V) :
    cutSize G s = ∑ v ∈ s, degOut G v s := by
  have hbip : (G.between (↑s : Set V) (↑sᶜ : Set V)).IsBipartiteWith
      (↑s : Set V) (↑sᶜ : Set V) := by
    have hcoe : (↑sᶜ : Set V) = (↑s : Set V)ᶜ := by
      ext v
      simp
    rw [hcoe]
    exact SimpleGraph.between_isBipartiteWith disjoint_compl_right
  have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip
  rw [cutSize, ← hsum]
  refine Finset.sum_congr rfl fun v hv => ?_
  exact deg_between_eq_degOut G (by simpa using hv)

/-- 把 `v ∈ s` 挪到对面后，`v` 自己的跨侧邻居数不变（`v` 不是自己的邻居）。 -/
lemma degOut_erase_self {v : V} {s : Finset V} (_hv : v ∈ s) :
    degOut G v (s.erase v) = degOut G v s := by
  unfold degOut
  have h : (s.erase v)ᶜ = sᶜ ∪ {v} := by
    ext w
    simp only [mem_compl, mem_erase, mem_union, mem_singleton]
    tauto
  rw [h, inter_union_distrib_left]
  have hnot : v ∉ G.neighborFinset v := by
    simp [SimpleGraph.mem_neighborFinset]
  rw [inter_singleton, if_neg hnot, union_empty]

/-- 把 `v ∈ s` 挪到对面后，其他点的跨侧邻居数各自多算了「是否与 v 相邻」。 -/
lemma degOut_erase {u v : V} {s : Finset V} (hv : v ∈ s) (_hu : u ∈ s.erase v) :
    degOut G u (s.erase v) = degOut G u s + (if G.Adj u v then 1 else 0) := by
  unfold degOut
  have h : (s.erase v)ᶜ = sᶜ ∪ {v} := by
    ext w
    simp only [mem_compl, mem_erase, mem_union, mem_singleton]
    tauto
  rw [h, inter_union_distrib_left]
  by_cases hadj : G.Adj u v
  · have hmem : v ∈ G.neighborFinset u := by simpa using hadj
    rw [if_pos hadj, inter_singleton, if_pos hmem, Finset.card_union_of_disjoint]
    · simp
    · rw [Finset.disjoint_singleton_right, Finset.mem_inter, not_and]
      intro _ hcompl
      exact (Finset.mem_compl.mp hcompl) hv
  · have hmem : v ∉ G.neighborFinset u := by simpa using hadj
    rw [if_neg hadj, inter_singleton, if_neg hmem, union_empty]
    simp

/-- `v` 在 `s` 内部的邻居数等于它在 `s.erase v` 里与其他点相邻的个数。 -/
lemma degIn_eq_sum_indicator (s : Finset V) (v : V) :
    degIn G v s = ∑ u ∈ s.erase v, (if G.Adj v u then 1 else 0) := by
  unfold degIn
  rw [card_eq_sum_ones, ← sum_filter]
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset, and_comm]

/-- 关键：把 `v ∈ s` 挪到对面，割边数的变化。 -/
lemma cutSize_erase {v : V} {s : Finset V} (hv : v ∈ s) :
    cutSize G (s.erase v) = cutSize G s - degOut G v s + degIn G v s := by
  rw [cutSize_eq_sum_degOut G, cutSize_eq_sum_degOut G]
  have hstep : ∑ u ∈ s.erase v, degOut G u (s.erase v)
      = ∑ u ∈ s.erase v, (degOut G u s + (if G.Adj u v then 1 else 0)) :=
    Finset.sum_congr rfl fun u hu => degOut_erase G hv hu
  rw [hstep, Finset.sum_add_distrib, ← Finset.sum_erase_add _ _ hv,
    degIn_eq_sum_indicator]
  rw [← degIn_eq_sum_indicator]
  have hsymm : ∑ u ∈ s.erase v, (if G.Adj u v then 1 else 0)
      = ∑ u ∈ s.erase v, (if G.Adj v u then 1 else 0) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [SimpleGraph.adj_comm]
  rw [hsymm, degIn_eq_sum_indicator G s v, Nat.add_sub_cancel]

/-- `v ∈ s` 时，`G` 中 `v` 的度数按「同侧 / 跨侧」拆分。 -/
lemma degree_eq_degIn_add_degOut {v : V} {s : Finset V} (hv : v ∈ s) :
    G.degree v = degIn G v s + degOut G v s := by
  unfold degIn degOut
  have h : (G.neighborFinset v ∩ s.erase v) ∪ (G.neighborFinset v ∩ sᶜ)
      = G.neighborFinset v := by
    ext w
    simp only [mem_inter, mem_union, mem_erase, mem_compl]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      by_cases hws : w ∈ s
      · exact Or.inl ⟨hw, fun hwv => by rw [hwv] at hw; exact G.irrefl (v := v) (by simpa using hw), hws⟩
      · exact Or.inr ⟨hw, hws⟩
  have hdisj : Disjoint (G.neighborFinset v ∩ s.erase v) (G.neighborFinset v ∩ sᶜ) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_inter] at hw1 hw2
    rw [Finset.mem_erase] at hw1
    exact (Finset.mem_compl.mp hw2.2) hw1.2.2
  calc G.degree v = #(G.neighborFinset v) := (SimpleGraph.card_neighborFinset_eq_degree G v).symm
    _ = #((G.neighborFinset v ∩ s.erase v) ∪ (G.neighborFinset v ∩ sᶜ)) := by rw [h]
    _ = #(G.neighborFinset v ∩ s.erase v) + #(G.neighborFinset v ∩ sᶜ) :=
        Finset.card_union_of_disjoint hdisj

/-- `degOut` 展开成对另一侧的指示函数求和。 -/
lemma degOut_eq_sum_indicator (v : V) (s : Finset V) :
    degOut G v s = ∑ w ∈ sᶜ, (if G.Adj v w then 1 else 0) := by
  unfold degOut
  rw [card_eq_sum_ones, ← sum_filter]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset, and_comm]

/-- `cutSize` 关于两侧对称（双计数：`s × sᶜ` 中的相邻对）。 -/
lemma cutSize_comm (s : Finset V) : cutSize G s = cutSize G sᶜ := by
  rw [cutSize_eq_sum_degOut G, cutSize_eq_sum_degOut G]
  have h1 : ∀ v, degOut G v s = ∑ w ∈ sᶜ, (if G.Adj v w then 1 else 0) :=
    fun v => degOut_eq_sum_indicator G v s
  have h2 : ∀ v, degOut G v sᶜ = ∑ w ∈ s, (if G.Adj v w then 1 else 0) := by
    intro v
    rw [degOut_eq_sum_indicator G v sᶜ]
    simp
  simp only [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  simp [SimpleGraph.adj_comm]

/-- 最大割存在。 -/
lemma exists_max_cut : ∃ s : Finset V, ∀ t : Finset V, cutSize G t ≤ cutSize G s := by
  obtain ⟨s, -, hs⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Finset V)) (cutSize G) ⟨∅, Finset.mem_univ _⟩
  exact ⟨s, fun t => hs t (Finset.mem_univ t)⟩

/-- 最大割的局部最优性：`v` 在 `s` 内的邻居不多于跨侧的邻居。 -/
lemma degIn_le_degOut_of_max {s : Finset V} (hs : ∀ t : Finset V, cutSize G t ≤ cutSize G s)
    {v : V} (hv : v ∈ s) : degIn G v s ≤ degOut G v s := by
  have hle : degOut G v s ≤ cutSize G s := by
    rw [cutSize_eq_sum_degOut G]
    exact Finset.single_le_sum (f := fun u => degOut G u s) (fun i _ => Nat.zero_le _) hv
  have h := hs (s.erase v)
  rw [cutSize_erase G hv] at h
  omega

/-- **主定理**：最大割的跨边数至少是边数的一半。

    证明用局部最优性：对每个 `v ∈ s`，同侧邻居不超过跨侧邻居，于是把两侧所有点的
    `degree ≤ 2 * 跨侧邻居数` 相加，再用握手指认右端就是 `2 * cutSize`。 -/
theorem edgeFinset_card_le_two_mul_cutSize {s : Finset V}
    (hs : ∀ t : Finset V, cutSize G t ≤ cutSize G s) :
    G.edgeFinset.card ≤ 2 * cutSize G s := by
  have hdeg : 2 * G.edgeFinset.card = ∑ v, G.degree v :=
    (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
  have hsplit : ∑ v, G.degree v = ∑ v ∈ s, G.degree v + ∑ v ∈ sᶜ, G.degree v := by
    have hdisj : Disjoint s (sᶜ : Finset V) := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      exact (Finset.mem_compl.mp hv') hv
    rw [← Finset.sum_union hdisj]
    congr 1
    ext v
    simp
  have hleft : ∑ v ∈ s, G.degree v ≤ 2 * cutSize G s := by
    calc ∑ v ∈ s, G.degree v
        = ∑ v ∈ s, (degIn G v s + degOut G v s) :=
          Finset.sum_congr rfl fun v hv => degree_eq_degIn_add_degOut G hv
      _ ≤ ∑ v ∈ s, (degOut G v s + degOut G v s) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hle := degIn_le_degOut_of_max G hs hv
          omega
      _ = 2 * cutSize G s := by
          rw [cutSize_eq_sum_degOut G, Finset.sum_add_distrib, two_mul]
  have hright : ∑ v ∈ sᶜ, G.degree v ≤ 2 * cutSize G s := by
    have hsc : ∀ t : Finset V, cutSize G t ≤ cutSize G sᶜ := by
      intro t
      rw [← cutSize_comm G s]
      exact hs t
    calc ∑ v ∈ sᶜ, G.degree v
        = ∑ v ∈ sᶜ, (degIn G v sᶜ + degOut G v sᶜ) :=
          Finset.sum_congr rfl fun v hv => degree_eq_degIn_add_degOut G hv
      _ ≤ ∑ v ∈ sᶜ, (degOut G v sᶜ + degOut G v sᶜ) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hle := degIn_le_degOut_of_max G hsc (by simpa using hv)
          omega
      _ = 2 * cutSize G sᶜ := by
          rw [cutSize_eq_sum_degOut G, Finset.sum_add_distrib, two_mul]
      _ = 2 * cutSize G s := by rw [cutSize_comm G s]
  rw [hsplit] at hdeg
  omega

/-- **n = 3 的前半段（边数 ≤ 18）**：

    任意 15 个顶点的图（**连三角形-free 都不需要**），只要边数 ≤ 18，就存在一个二部
    子图 `H ≤ G`，使得删掉 `G \ H` 用不超过 9 条边。

    这正是 Erdős #23 在 n = 3 时「删 ≤ n² = 9 条边」的要求，覆盖了边数不超过 18 的情形。
    加上 Edwards–Erdős 界可以把 18 提到 26，但那一步尚未形式化。 -/
theorem erdos23_n3_small (hV : Fintype.card V = 15)
    (hm : G.edgeFinset.card ≤ 18) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ 9 := by
  obtain ⟨s, hs⟩ := exists_max_cut G
  have hdisj : Disjoint (↑s : Set V) (↑sᶜ : Set V) := by
    rw [Set.disjoint_left]
    intro v hv hv'
    exact (Finset.mem_compl.mp hv') hv
  refine ⟨G.between (↑s : Set V) (↑sᶜ : Set V), inferInstance, ?_, ?_, ?_⟩
  · exact SimpleGraph.between_le
  · exact SimpleGraph.between_isBipartite (G := G) (s := (↑s : Set V)) (t := (↑sᶜ : Set V)) hdisj
  · have hsub : (G.between (↑s : Set V) (↑sᶜ : Set V)).edgeFinset ⊆ G.edgeFinset := by
      intro e he
      exact SimpleGraph.edgeFinset_mono SimpleGraph.between_le he
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have hcut : (G.between (↑s : Set V) (↑sᶜ : Set V)).edgeFinset.card = cutSize G s := rfl
    rw [hcut]
    have hmain := edgeFinset_card_le_two_mul_cutSize G hs
    omega

/-- 奇度顶点的个数。 -/
def oddCount : ℕ := (Finset.univ.filter (fun v => Odd (G.degree v))).card

/-- 单侧的精细版本。

    对 `v ∈ side`，局部最优性给 `degIn ≤ degOut`，于是
    `degree = degIn + degOut = 2 * degOut - (degOut - degIn)`。
    而 `degOut - degIn` 与 `degOut + degIn = degree` 同奇偶，
    所以当 `degree` 是奇数时它至少是 1 —— 这就是比 `degree ≤ 2 * degOut` 多出来的那一点。

    结论：`∑_{v∈side} degree v + #{v ∈ side : degree v 奇} ≤ 2 * ∑_{v∈side} degOut v side`。 -/
lemma sum_degree_add_odd_card_le_two_mul_sum_degOut (side : Finset V)
    (hmax : ∀ t : Finset V, cutSize G t ≤ cutSize G side) :
    ∑ v ∈ side, G.degree v + (side.filter (fun v => Odd (G.degree v))).card
      ≤ 2 * ∑ v ∈ side, degOut G v side := by
  classical
  have hpt : ∀ v ∈ side,
      G.degree v + (if Odd (G.degree v) then 1 else 0) ≤ 2 * degOut G v side := by
    intro v hv
    have h1 : degIn G v side ≤ degOut G v side := degIn_le_degOut_of_max G hmax hv
    have h2 : G.degree v = degIn G v side + degOut G v side := degree_eq_degIn_add_degOut G hv
    by_cases ho : Odd (G.degree v)
    · have hpos : 1 ≤ degOut G v side - degIn G v side := by
        obtain ⟨t, ht⟩ := ho
        omega
      simp only [ho, if_true]
      omega
    · simp only [ho, if_false, Nat.add_zero]
      omega
  calc ∑ v ∈ side, G.degree v + (side.filter (fun v => Odd (G.degree v))).card
      = ∑ v ∈ side, (G.degree v + (if Odd (G.degree v) then 1 else 0)) := by
        rw [Finset.sum_add_distrib, Finset.card_filter]
    _ ≤ ∑ v ∈ side, 2 * degOut G v side := Finset.sum_le_sum hpt
    _ = 2 * ∑ v ∈ side, degOut G v side := by rw [Finset.mul_sum]

/-- **主定理的精细版**：`2m + #奇度点 ≤ 4 · 最大割`。

    比 `m ≤ 2 · 最大割` 强了 `#奇度点 / 2`。等价地
    `tau = m - 最大割 ≤ m/2 - #奇度点/4`，
    也就是只要 `m ≤ 18 + #奇度点/2`，就能删 ≤ 9 条边变成二部图。 -/
theorem edgeFinset_card_add_oddCount_le_four_mul_cutSize {s : Finset V}
    (hs : ∀ t : Finset V, cutSize G t ≤ cutSize G s) :
    2 * G.edgeFinset.card + oddCount G ≤ 4 * cutSize G s := by
  classical
  have hs' : ∀ t : Finset V, cutSize G t ≤ cutSize G sᶜ := by
    intro t
    rw [← cutSize_comm G s]
    exact hs t
  have hleft := sum_degree_add_odd_card_le_two_mul_sum_degOut G s hs
  have hright := sum_degree_add_odd_card_le_two_mul_sum_degOut G sᶜ hs'
  rw [← cutSize_eq_sum_degOut G s] at hleft
  rw [← cutSize_eq_sum_degOut G sᶜ] at hright
  have hdeg : 2 * G.edgeFinset.card = ∑ v, G.degree v :=
    (SimpleGraph.sum_degrees_eq_twice_card_edges G).symm
  have hsplit : ∑ v, G.degree v = ∑ v ∈ s, G.degree v + ∑ v ∈ sᶜ, G.degree v := by
    have hdisj : Disjoint s (sᶜ : Finset V) := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      exact (Finset.mem_compl.mp hv') hv
    rw [← Finset.sum_union hdisj]
    congr 1
    ext v
    simp
  have hodd : oddCount G = (s.filter (fun v => Odd (G.degree v))).card
      + (sᶜ.filter (fun v => Odd (G.degree v))).card := by
    unfold oddCount
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_compl, Finset.mem_univ,
        true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [Finset.mem_filter, Finset.mem_compl] at hv hv'
      exact hv'.1 hv.1
  have hcs : cutSize G sᶜ = cutSize G s := (cutSize_comm G s).symm
  rw [hdeg, hsplit, hodd]
  omega

/-- **n = 3 的精细版上界**：只要 `2m ≤ 36 + #奇度点`，就能删 ≤ 9 条边变成二部图。

    取 `#奇度点 = 0` 即退化回 `m ≤ 18` 的 `erdos23_n3_small`；
    `#奇度点 = 14` 时覆盖到 `m ≤ 25`。 -/
theorem erdos23_n3_odd (hV : Fintype.card V = 15)
    (hm : 2 * G.edgeFinset.card ≤ 36 + oddCount G) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ 9 := by
  obtain ⟨s, hs⟩ := exists_max_cut G
  have hdisj : Disjoint (↑s : Set V) (↑sᶜ : Set V) := by
    rw [Set.disjoint_left]
    intro v hv hv'
    exact (Finset.mem_compl.mp hv') hv
  refine ⟨G.between (↑s : Set V) (↑sᶜ : Set V), inferInstance, ?_, ?_, ?_⟩
  · exact SimpleGraph.between_le
  · exact SimpleGraph.between_isBipartite (G := G) (s := (↑s : Set V)) (t := (↑sᶜ : Set V)) hdisj
  · have hsub : (G.between (↑s : Set V) (↑sᶜ : Set V)).edgeFinset ⊆ G.edgeFinset := by
      intro e he
      exact SimpleGraph.edgeFinset_mono SimpleGraph.between_le he
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have hcut : (G.between (↑s : Set V) (↑sᶜ : Set V)).edgeFinset.card = cutSize G s := rfl
    rw [hcut]
    have hmain := edgeFinset_card_add_oddCount_le_four_mul_cutSize G hs
    omega

/-- **生成树给出一条更强的割**：连通图的顶点集存在一个割，切掉的边不少于 `n - 1`。

    取一棵生成树 `T ≤ G`。树是无环图，因而是二部图，设 `f` 是它的 2-着色；
    树边 `T.Adj u v` 满足 `f u ≠ f v`，所以 `T` 的**每一条边都横跨** `f` 定出的割。
    而树恰好有 `n - 1` 条边 —— 这个割在 `G` 里至少切掉这么多。

    注：这条界与 `m/2` 各管一段 —— 边少于 `2(n-1)` 时它更强。 -/
lemma exists_cutSize_ge_card_sub_one (hconn : G.Connected) :
    ∃ s : Finset V, Fintype.card V - 1 ≤ cutSize G s := by
  classical
  obtain ⟨T, hTle, hT⟩ := hconn.exists_isTree_le
  have hTcard : T.edgeFinset.card = Fintype.card V - 1 := by
    have := hT.card_edgeFinset
    omega
  obtain ⟨f, hf⟩ := hT.colorable_two
  set S : Finset V := Finset.univ.filter (fun v => f v = 0) with hS
  have hmemS : ∀ v, v ∈ S ↔ f v = 0 := by
    intro v
    simp [hS]
  have hTle' : T ≤ G.between (↑S : Set V) (↑Sᶜ : Set V) := by
    intro u v huv
    refine ⟨hTle huv, ?_⟩
    have hne : f u ≠ f v := hf huv
    by_cases hu : f u = 0
    · have hv : f v ≠ 0 := fun h => hne (by rw [hu, h])
      exact Or.inl ⟨(hmemS u).mpr hu, by simp [hmemS, hv]⟩
    · have hv : f v = 0 := by omega
      exact Or.inr ⟨by simp [hmemS, hu], (hmemS v).mpr hv⟩
  refine ⟨S, ?_⟩
  calc Fintype.card V - 1 = T.edgeFinset.card := hTcard.symm
    _ ≤ (G.between (↑S : Set V) (↑Sᶜ : Set V)).edgeFinset.card :=
        Finset.card_le_card (SimpleGraph.edgeFinset_mono hTle')
    _ = cutSize G S := rfl

/-- **连通 + 边数 ≤ 23**：15 点图（仍然不需要三角形-free）总能删 ≤ 9 条边变二部图。

    这是 `erdos23_n3_small`（`m ≤ 18`）的加强：当 `m` 在 `19..23` 之间时，
    `m/2` 只有 `9.5..11.5`，不敷使用，但生成树那条 `n - 1 = 14` 仍然够。 -/
theorem erdos23_n3_conn (hV : Fintype.card V = 15) (hconn : G.Connected)
    (hm : G.edgeFinset.card ≤ 23) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj), H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ 9 := by
  obtain ⟨s, hs⟩ := exists_cutSize_ge_card_sub_one G hconn
  have hdisj : Disjoint (↑s : Set V) (↑sᶜ : Set V) := by
    rw [Set.disjoint_left]
    intro v hv hv'
    exact (Finset.mem_compl.mp hv') hv
  refine ⟨G.between (↑s : Set V) (↑sᶜ : Set V), inferInstance, ?_, ?_, ?_⟩
  · exact SimpleGraph.between_le
  · exact SimpleGraph.between_isBipartite (G := G) (s := (↑s : Set V)) (t := (↑sᶜ : Set V)) hdisj
  · have hsub : (G.between (↑s : Set V) (↑sᶜ : Set V)).edgeFinset ⊆ G.edgeFinset := by
      intro e he
      exact SimpleGraph.edgeFinset_mono SimpleGraph.between_le he
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have hcut : (G.between (↑s : Set V) (↑sᶜ : Set V)).edgeFinset.card = cutSize G s := rfl
    rw [hcut]
    omega

end Erdos23N3

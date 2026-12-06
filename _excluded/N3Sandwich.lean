module

public import Mathlib
-- `native_decide` 生成的代码需要访问 `SimpleGraph.fintypeEdgeSet`，
-- 在 module 系统下必须显式 `public meta import` 才能导出给 native 编译器。
public meta import Mathlib.Combinatorics.SimpleGraph.Basic
/-!
# Erdős #23, n = 3：C₅ blow-up 的 Mathlib 侧表述

## 目的

上一份 `Erdos23N3Half.lean` 证了**上界方向**：任意 15 点图只要边数 ≤ 18，就存在二部子图
`H ≤ G` 使 `|E \ H| ≤ 9`（Lean L1）。

这里补**下界方向**，并把它写成和上界同一套语言（`SimpleGraph` + `cutSize`），
这样两半可以直接合成一条陈述：

* `c5G`：C₅ 的 balanced blow-up，15 点、45 边、无三角形；
* `c5G_max_cut`：它的每一个割都不超过 36 条边，于是 `tau = 45 − 36 = 9`。

## 构造

把 5-圈的每个顶点换成 3 点独立集：`3i, 3i+1, 3i+2` 是第 `i` 部分，
每点连到相邻两部分（模 5）的全部 3 个点。
-/

namespace Erdos23N3

/-- C₅ balanced blow-up：两个顶点相邻当且仅当它们位于**相邻**的 3 点部分，
且不是同一个顶点。 -/
def c5G : SimpleGraph (Fin 15) where
  Adj u v := u ≠ v ∧ (u.val / 3 + 1) % 5 = v.val / 3 ∨ u ≠ v ∧ (v.val / 3 + 1) % 5 = u.val / 3
  symm := ⟨by
    intro u v h
    rcases h with ⟨hne, hadj⟩ | ⟨hne, hadj⟩
    · exact Or.inr ⟨hne.symm, hadj⟩
    · exact Or.inl ⟨hne.symm, hadj⟩⟩
  loopless := ⟨by
    intro u
    rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h rfl⟩

instance : DecidableRel c5G.Adj := fun u v => by
  dsimp only [c5G]
  infer_instance

/-- 割 `(s, sᶜ)` 的跨边数。 -/
def cutSize {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) : ℕ :=
  (G.between (↑s : Set V) (↑sᶜ : Set V)).edgeFinset.card

/-- C₅ blow-up 恰有 45 条边。 -/
theorem c5G_card : c5G.edgeFinset.card = 45 := by
  native_decide

/-- **下界**：C₅ blow-up 的每一个割都不超过 36 条边。

    因为每条边要么跨割要么不跨，`cutSize ≤ 36` 等价于「任何 2-着色都至少有 9 条同色边」，
    也即 `tau = 45 − 36 = 9`。 -/
theorem c5G_max_cut : ∀ s : Finset (Fin 15), cutSize c5G s ≤ 36 := by
  native_decide

/-- 显式的「是否含三角形」判定，避开 `CliqueFree` 的实例缺口。

    不要求 `a < b < c` 的顺序 —— `Finset` 的元素本来就无序，
    强制排序只会给下游证明添麻烦。 -/
def hasTriangle (G : SimpleGraph (Fin 15)) [DecidableRel G.Adj] : Bool :=
  (List.finRange 15).any fun a =>
    (List.finRange 15).any fun b =>
      (List.finRange 15).any fun c =>
        a ≠ b && b ≠ c && a ≠ c &&
          decide (G.Adj a b) && decide (G.Adj b c) && decide (G.Adj a c)

/-- C₅ blow-up 不含三角形（显式判定版）。 -/
theorem c5G_no_tri : hasTriangle c5G = false := by
  native_decide

/-- C₅ blow-up 不含三角形（`CliqueFree` 版）。 -/
theorem c5G_cliqueFree : c5G.CliqueFree 3 := by
  intro t ht
  obtain ⟨hclique, hcard⟩ := ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  have h1 : c5G.Adj a b := hclique (by simp) (by simp) (by simpa using hab)
  have h2 : c5G.Adj b c := hclique (by simp) (by simp) (by simpa using hbc)
  have h3 : c5G.Adj a c := hclique (by simp) (by simp) (by simpa using hac)
  have htri : hasTriangle c5G = true := by
    simp only [hasTriangle, List.any_eq_true]
    exact ⟨a, by simp, b, by simp, c, by simp, by simp [hab, hac, hbc, h1, h2, h3]⟩
  rw [c5G_no_tri] at htri
  exact Bool.false_ne_true htri

/-- **下界（Erdős #23 的形式）**：C₅ blow-up 的任意二部子图都至多 36 条边，

    于是要把它变成二部图，至少得删 `45 − 36 = 9 = n²` 条边。

    论证：二部子图 `H` 给出一个 2-着色，`H` 的边全部落在某个割里；
    而 `c5G` 的每个割都不超过 36 条边。 -/
theorem c5G_tau_ge_nine :
    ∀ (H : SimpleGraph (Fin 15)) [Fintype ↑H.edgeSet],
      H ≤ c5G → H.IsBipartite → H.edgeFinset.card ≤ 36 := by
  intro H _ hHG hbip
  classical
  obtain ⟨f, hf⟩ := hbip
  set S : Finset (Fin 15) := Finset.univ.filter (fun v => f v = 0) with hS
  have hmemS : ∀ v, v ∈ S ↔ f v = 0 := by
    intro v
    simp [hS]
  have hHle : H ≤ c5G.between (↑S : Set (Fin 15)) (↑Sᶜ : Set (Fin 15)) := by
    intro u v huv
    have hc : c5G.Adj u v := hHG huv
    have hne : f u ≠ f v := hf huv
    refine ⟨hc, ?_⟩
    by_cases hu : f u = 0
    · have hv : f v ≠ 0 := fun h => hne (by rw [hu, h])
      exact Or.inl ⟨(hmemS u).mpr hu, by simp [hmemS, hv]⟩
    · have hv : f v = 0 := by omega
      exact Or.inr ⟨by simp [hmemS, hu], (hmemS v).mpr hv⟩
  have hsub : H.edgeFinset ⊆ (c5G.between (↑S : Set (Fin 15)) (↑Sᶜ : Set (Fin 15))).edgeFinset :=
    SimpleGraph.edgeFinset_mono hHle
  calc H.edgeFinset.card
      ≤ (c5G.between (↑S : Set (Fin 15)) (↑Sᶜ : Set (Fin 15))).edgeFinset.card :=
        Finset.card_le_card hsub
    _ ≤ 36 := c5G_max_cut S

/-- **下界（#23 陈述的直接形式）**：从 C₅ blow-up 变成任何二部图，都至少删 `9 = n²` 条边。

    这正是 Erdős #23 的下界那一半：`n = 3` 时 `n² = 9` 是**躲不掉**的。 -/
theorem c5G_requires_nine :
    ∀ (H : SimpleGraph (Fin 15)) [Fintype ↑H.edgeSet],
      H ≤ c5G → H.IsBipartite → 9 ≤ (c5G.edgeFinset \ H.edgeFinset).card := by
  intro H _ hHG hbip
  have hsub : H.edgeFinset ⊆ c5G.edgeFinset := SimpleGraph.edgeFinset_mono hHG
  have hcard : H.edgeFinset.card ≤ 36 := c5G_tau_ge_nine H hHG hbip
  have hsd : (c5G.edgeFinset \ H.edgeFinset).card
      = c5G.edgeFinset.card - (H.edgeFinset ∩ c5G.edgeFinset).card := Finset.card_sdiff
  rw [hsd, Finset.inter_eq_left.mpr hsub, c5G_card]
  omega

end Erdos23N3

module

public import Mathlib
-- 供 `native_decide` 生成的代码访问 Mathlib 的 private 定义（module 系统要求显式公开）
public meta import Mathlib.Combinatorics.SimpleGraph.Basic

open SimpleGraph

namespace Erdos23N1

/-- Erdős #23 的 n = 1 情形：
    任意 5 个顶点的三角形-free 图，删去至多 1 条边后可变成二部图。 -/
theorem n1 :
    ∀ (G : SimpleGraph (Fin 5)), G.CliqueFree 3 → ∃ (H : SimpleGraph (Fin 5)),
        H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 1 := by
  native_decide

end Erdos23N1

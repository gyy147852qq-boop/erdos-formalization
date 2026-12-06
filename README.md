# Erdős Problems — Lean 4 Formalization Portfolio

![Lean](https://img.shields.io/badge/Lean-4.36.0-blue)
![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-9cf)
![sorry](https://img.shields.io/badge/sorry-0-brightgreen)

Machine-checked proofs for several Erdős problems, written against **Mathlib**.
Every theorem in this repository compiles with **Lean 4.36.0** and uses **zero `sorry`**.

This is not a collection of textbook exercises. Each file formalizes a structural result
that was either (a) discovered by computation first and then proved, or (b) needed to
close a specific gap in an existing argument.

## About

This repository is maintained by an undergraduate in aircraft maintenance engineering who
taught himself Lean 4 and Mathlib outside of any mathematics programme.

It started from one question: can a general-purpose agent running on a single desktop
contribute to open mathematics? The answer so far is narrow but real — not by cracking the
famous conjectures, but by proving the structural lemmas that explain *why* a computational
search behaves the way it does. `Erdos647/Gate.lean` is the clearest example: every computed
staircase stopped at slot 18, and the proof says exactly why.

Open to remote work on Lean 4 formalization, mathematical data annotation, and the
evaluation of AI-generated proofs.

---

## Contents

### Erdős #647 — divisor windows

**Problem.** For each `k`, are there infinitely many `n` such that
`τ(n − i) ≤ i + 2` for all `1 ≤ i < k`?  (Equivalently: `m + τ(m) ≤ n + 2` on `(n−k, n)`.)

| File | Result |
|---|---|
| `ErdosFormalization/Erdos647/Skeleton.lean` | Reduces the window condition to a prime k-tuple condition: proves `2·τ(i) ≤ i + 2` for all `i`, so that `n ≡ 0 mod lcm(1..k−1)` together with `n/i − 1` prime *suffices* for `L(n) ≥ k`. Also proves `three_dvd_of_triple_prime`: if `m ≥ 5` and both `m−1, 2m−1` are prime then `3 ∣ m`. |
| `ErdosFormalization/Erdos647/Gate.lean` | **The 18th slot is an absorption gate.** If `n = 2520t` then `n − 18 = 18·(140t − 1)`, and when `gcd(18, 140t−1) = 1`, `τ(n−18) = 6·τ(140t−1)`. Hence passing slot 18 is *equivalent* to `τ(140t−1) ≤ 3`, i.e. the cofactor must be prime (or a prime square, or 1). This is why computed staircases stop at 18. |
| `ErdosFormalization/Erdos647/Pricing.lean` | **Pricing table.** Over the 48 divisors of 2520, exactly 15 slots have quotient `(i+2)/τ(i) ≤ 4` (all of them `≤ 30`), and exactly 6 slots — `{2,3,4,6,8,12}` — force a prime cofactor. Hence every slot above 30 is "soft". |

### Erdős #23 — triangle-free graphs, bipartite subgraphs

**Problem.** How many edges must be deleted from a triangle-free graph on `n` vertices
to make it bipartite?  (`τ(G) = |E| − maxcut(G)`.)

| File | Result |
|---|---|
| `ErdosFormalization/Erdos23/N3Half.lean` | The upper bound for `n = 3`: any graph on 15 vertices with at most 18 edges has `τ ≤ 9`. Proved via maximal cuts — the local optimality of a max cut gives `2·cut ≥ m`, hence `τ ≤ m/2`. |
| `ErdosFormalization/Erdos23/Sharp.lean` | **Sharpness for every `n`**, not just `n = 3`: proves `a₁(n−a₂) + … + a₅(n−a₁) ≤ 2n²` for `aᵢ ∈ [0,n]`, which says every cut of the `C₅` blow-up has at most `4n²` edges out of `5n²`. Proof by pushing each variable to an endpoint (affine in each variable), then checking 32 cases. Taking `n = 3` gives `τ ≥ 9`, meeting the upper bound above. |

### Erdős #307 — products of reciprocal prime sums

**Problem (Barbeau, 1976).** Do there exist finite prime sets `P, Q` with
`(∑_{p∈P} 1/p)·(∑_{q∈Q} 1/q) = 1` ?

`ErdosFormalization/Erdos307.lean` proves the **structure theorem**: writing
`den P = ∏ p` and `num P = ∑_p ∏_{p'≠p} p'`, any solution must satisfy

```
num P = den Q    and    num Q = den P
```

so `Q` is uniquely determined by `P` (it is exactly the set of prime factors of `num P`),
and `P, Q` are automatically disjoint. A two-dimensional search collapses to one dimension.

### Erdős #366 — consecutive `k`-full numbers

`ErdosFormalization/Erdos366.lean` defines `Full k n : Prop := ∀ p, p.Prime → p ∣ n → p^k ∣ n`
and proves the classification of 2-full numbers below `B⁴`:
`Full 2 n` holds exactly when `n` is `1`, a square, or a cube.
Includes a reusable checker instantiated at `B = 10⁵`.

### Erdős #850 — radicals of consecutive integers

**Problem.** Are there `x ≠ y` with `rad x = rad y`, `rad(x+1) = rad(y+1)`,
`rad(x+2) = rad(y+2)`?

Exhaustive search up to `5×10⁸` found 14 pairs matching on the first two coordinates,
13 of which lie in one family: `y = x(x+2)` with `rad(x+2) ⊆ rad x`.
`ErdosFormalization/Erdos850.lean` proves that this family is not a coincidence:

* **Completeness** — `rad(x+2) ⊆ rad x` forces `x + 2` to be a power of 2, so the family is exactly `x = 2^m − 2`.
* **Failure** — for every member, the third coordinate necessarily differs.

So the near-miss family has exactly one possible shape, and that shape is doomed.

### Ramsey

`ErdosFormalization/Ramsey/R33.lean` — a **structural** proof that every 2-colouring of
`K₆` contains a monochromatic triangle (`R(3,3) = 6`). Pure pigeonhole and case analysis;
no `decide`, no `native_decide`, no exhaustive search.

---

## Why this repository

* **Zero `sorry`.** No `axiom` declarations, no `admit`. Everything is checked by the kernel.
* **Structural, not computational.** Where a computation suggested a pattern, the pattern is
  then *proved* — see `Erdos647/Gate.lean` (why staircases stop at 18) and
  `Erdos850.lean` (why the near-miss family has only one shape).
* **Reusable API.** Max-cut machinery, divisor-count bounds, and the `Full k n` predicate are
  stated generally, not specialized to one numeric instance.
* **Honest scope.** Each file states in its header what it proves and what it does **not**
  prove. Where a claim depends on computation outside Lean, the header says so.

## Building

Requires `elan` and a Mathlib-capable toolchain.

```bash
git clone https://github.com/gyy147852qq-boop/erdos-formalization
cd erdos-formalization
lake exe cache get     # fetch prebuilt Mathlib oleans
lake build
```

Verified with:

```
Lean 4.36.0
Mathlib v4.36.0
```

A single file can be checked with `lake env lean ErdosFormalization/Erdos647/Gate.lean`.

### Last full verification

Run on Windows 11, i7-14650HX, 32 GB RAM, Mathlib oleans prebuilt:

```
modules: 9
theorems/lemmas: 67
definitions:     9
sorries: 0

building (sequential)...
  OK   ErdosFormalization.Erdos23.N3Half               113s
  OK   ErdosFormalization.Erdos23.Sharp                108s
  OK   ErdosFormalization.Erdos307                      80s
  OK   ErdosFormalization.Erdos366                     114s
  OK   ErdosFormalization.Erdos647.Gate                 34s
  OK   ErdosFormalization.Erdos647.Pricing             106s
  OK   ErdosFormalization.Erdos647.Skeleton            122s
  OK   ErdosFormalization.Erdos850                      88s
  OK   ErdosFormalization.Ramsey.R33                   139s

OK: 9 modules compile, zero sorry.
```

`verify.ps1` reproduces this: it counts theorems, scans for `sorry` outside comments,
then builds every module one at a time.

### Note on the module system

Every file starts with `module` and uses `public import Mathlib`. Lean 4.36's module
system requires this: without it, importing Mathlib fails with
`failed to read file '....olean.private'`.

### Note on parallel builds

On a machine with limited RAM, building all modules concurrently can fail with
intermittent `failed to read file '....olean'` errors — this is resource contention
(each `lean` process maps the full Mathlib olean set), not a broken proof.
Building modules one at a time always succeeds:

```bash
lake build ErdosFormalization.Erdos647.Gate
```

## Layout

```
erdos-formalization/
├── lakefile.toml
├── lean-toolchain
└── ErdosFormalization/
    ├── Erdos647/{Skeleton,Gate,Pricing}.lean
    ├── Erdos23/{N3Half,Sharp}.lean
    ├── Ramsey/R33.lean
    ├── Erdos307.lean
    ├── Erdos366.lean
    └── Erdos850.lean
```

---

## 中文说明

这是一个 Lean 4 / Mathlib 形式化作品集，收录 9 个文件、全部零 `sorry`、全部通过内核检查。

作者是飞机机电设备维修专业的本科生，Lean 4 与 Mathlib 全部自学。出发点是：一台普通桌面上的通用 agent，能不能对开放数学真的做出贡献？目前的答案是「能，但方式很窄」——不是去攻那些著名猜想，而是证明「计算搜索为什么呈现这种结构」的那类引理。#647 的闸门定理就是最典型的例子：所有算出来的阶梯都停在 18，证明给出了确切原因。

内容不是教学练习，而是三类真实工作：

1. **把计算结果反推成结构定理** —— #647 的「第 18 格闸门」解释了为什么计算出的阶梯全部停在 18；#850 证明了穷举发现的「近失配族」只有一种形状且必然失败。
2. **补上原论证缺的那一块** —— #23 的上下界在 `n = 3` 处夹紧，并推广到任意 `n` 的 `n²` 界。
3. **一般化的可复用引理** —— 最大割、约数计数上界、`k`-full 谓词，都是通用陈述，不是针对某个数值的特例。

源文件内的注释为中文，定理陈述与证明项本身与语言无关。每个文件头部都写明了「证了什么」和「没证什么」。

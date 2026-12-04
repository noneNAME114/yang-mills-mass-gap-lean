# Vendored 文件出处

本工程根目录的三个 `.lean` 文件是 OpenAI 提交的**公开陈述层**的逐字节副本
（上游 lakefile 中库名 `WilsonPublic`，roots = PublicTheory / PublicWilson /
ChallengeSpec）：

| 文件 | SHA-256 |
|---|---|
| `PublicTheory.lean` | `94111ad258b4218a263fcc0a7136446d5a6eff0e090809b72036fb3a7aecfff8` |
| `PublicWilson.lean` | `c1542c816cd42d23448b66b4cb021c7f3bdad64b64f1c643dde27147ce0c3233` |
| `ChallengeSpec.lean` | `e48b0be2b72d16b9b87c6c1923b3ae814270387bf9312b5cb0661dfa3e243749` |

- 来源仓库：`yang-mills-group/OpenAI-YM-20261028`（2026-10-28 提交），
  经评估仓 `yang-mills-group/YM`（克隆 HEAD `319ecd5`）内的镜像副本
  `submissions/openai-20261028/submission/` 取回，2026-12-04 核对一致。
- 上游钉版：Lean `leanprover/lean4:v4.32.0`，Mathlib
  `81a5d257c8e410db227a6665ed08f64fea08e997`——本工程沿用同一钉版。
- 未 vendored：`Challenge.lean`（6 行挑战桩，其参考定理在上游即以
  `by sorry` 占位；本工程红线为零 sorry，且砖 0 只需 WilsonPublic 三文件），
  以及构造内层全部文件（9,470 模块，本工程不重建、不复验——那是专家组
  已完成的工作，不是本线的增量）。
- 本方新增代码只有 `Gap/` 目录（参考陈述）与工程配置文件。

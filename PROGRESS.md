# 质量间隙认证边界 · 砖 0（陈述工程）进度

> 本工程是 Yang–Mills 质量间隙的**认证边界／参考陈述**工程：为 OpenAI 构造
> （Gross 专家组 2026-11-10 背书的存在性构造）写下质量间隙谓词的严格陈述。
> 它不证明质量间隙，也不声称向证明推进；它把「间隙对这个构造到底是什么意思」
> 冻结为机器可核对的公共靶子。路线与分砖见
> `~/workspace/yang-mills-mass-gap/ym_mass_gap_survey.md` §7.2 与
> `~/workspace/goals/yang-mills-mass-gap-boundary-map-bricks-0-4/GOAL.md`。

## 当前状态

**砖 0 骨架＋第一稿陈述完成（2026-12-04）；本地构建未验完，待 CI。**

- 工具链 `leanprover/lean4:v4.32.0` 已在本机装好；`lake exe cache get`
  成功：9 个依赖包按 manifest 钉版克隆（mathlib 实测 checkout 在
  `81a5d257`），Mathlib 缓存 8,639 个文件全部下载解压，`.lake` 共 7.8G。
- **本地 `lake build` 未完成**：`PublicTheory` 一模在本 VM 上展开 20 分钟
  未竟——lean 进程存活且持续读盘（累计读 40 GB），但共享 CPU＋页缓存被
  其他线挤占导致 mmap 页反复换入换出（RSS 不升反降），属本机资源形态
  问题、非代码错误信号。已主动终止，未得出任何文件级结论。
- 因此本工程当前状态是**可推送 CI 验证**：钉版、manifest、vendored 副本
  与陈述文件齐备；首次全量验证应在 GitHub runner（4 vCPU／16 GB）上跑
  `lake build`＋`lake env lean Audit.lean`（建仓与 CI 由主线另行处理）。
- 红线自检：全仓 `grep sorry / native_decide / axiom` 零命中
  （vendored 三文件与 `Gap/Statement.lean` 均 0）。

## 工程结构

- 钉版：`lean-toolchain` = `leanprover/lean4:v4.32.0`；Mathlib 钉
  `81a5d257c8e410db227a6665ed08f64fea08e997`（与提交原件一致，取自其
  `lake-manifest.json` 实测全哈希）。`lake-manifest.json` 由提交原件的
  manifest 适配（仅改包名），9 个依赖包版本全同。**绝不 `lake update`。**
- 引用方式：**vendored**（见 `PROVENANCE.md`）——公开层三文件
  `PublicTheory.lean` / `PublicWilson.lean` / `ChallengeSpec.lean` 逐字节
  复制进工程根目录，沿用上游库名 `WilsonPublic` 与相同 roots。
  理由：三文件只依赖 Mathlib（`PublicWilson` 只 import `PublicTheory`、
  `ChallengeSpec` 只 import `PublicWilson`），vendored 后工程自包含、
  CI 只需本仓＋Mathlib 缓存即可模块级构建；若改走相对路径依赖，则要把
  9,470 模块的提交整仓拖进 CI，正是勘察 §7.3 要避免的全量重建。
  `Challenge.lean` 不 vendored：其参考定理在上游即 `by sorry` 占位，
  与本工程零 sorry 红线冲突，且砖 0 不需要它。
- 本方代码：`Gap/Statement.lean`（三副面孔），`Gap.lean` 为根模块，
  `Audit.lean` 为公理审计入口（不入默认目标，手动 `lake env lean Audit.lean`）。

## 已写陈述清单

均在 `Gap/Statement.lean`、命名空间 `YangMills`；全部是陈述（`def : Prop`），
等价性证明不在砖 0 范围。

1. **PVM 形（直接引用公开层真实对象）**
   - `MassGapPVMWith theory Δ`：`0 < Δ ∧ theory.energyMomentum.projection
     {p | 0 < time p ∧ time p < Δ} = 0`。载体 = `WightmanTheory` 的
     `EnergyMomentumMeasure.projection`；与 `W0.positiveEnergy`（正能量）、
     `W0.uniqueVacuum`（真空唯一）合读即曾文定义 1.2 的
     `σ(H) ⊆ {0} ∪ [Δ, ∞)`。
   - `MassGapPVM theory`：`∃ Δ, MassGapPVMWith theory Δ`。
   - `MassGapPVMWith.toMassGapPVM`（已证，平凡见证引理，供公理审计）。
2. **半群／转移矩阵形 (MG2′′)**（对抽象接口 `TransferSystem` 陈述）
   - `TransferSystem C`：接口结构——每 `(N, p)` 一个有限体积 Hilbert 空间、
     单位真空、固定真空的转移算子（曾文命题 10.26(1) 的 (B-a) 所预设的数据）。
   - `UniformTransferGapWith T ε₀`：`∀ N p, ∀ ψ ⊥ Ω_{N,p},
     ‖T_{N,p} ψ‖ ≤ e^{-(mesh N · ε₀)} ‖ψ‖`，其中 `mesh N` 是公开层真实对象
     `WilsonFamily.mesh`。
   - `UniformTransferGap T`：`∃ ε₀, UniformTransferGapWith T ε₀`。
     出处：曾文定理 10.17 的假设 (MG2′′)。
   - `UniformTransferGapWith.toUniformTransferGap`（已证）。
3. **速率形 (MG)**（对抽象接口 `VolumeCorrelations` 陈述）
   - `VolumeCorrelations Labels`：接口结构——标号词 `Word`、拼接、
     共轭词、时间平移、固定体积关联泛函 `corr p = S_p`。
   - `UniformRateMGWith S ε₀`：`∀ A, ∃ C_A ≥ 0, ∀ s ≥ 0, ∀ p,
     ‖S_p(A* A_s) − ‖S_p(A)‖²‖ ≤ C_A e^{-ε₀ s}`（`ε₀` 对全部体积与
     全部标号词一致）。出处：曾文命题 10.26 的 (MG)。
   - `UniformRateMG S`：`∃ ε₀, UniformRateMGWith S ε₀`。
   - `UniformRateMGWith.toUniformRateMG`（已证）。

## 缺口与阻塞登记

- **G-1（转移算子无公开对象）**：公开层不导出 `T_{N,p}`；OS 半群对象在
  提交内层 `YM/OS/` 等文件，未 vendored（整仓 9,470 模块不在砖 0 范围）。
  故 (MG2′′) 只对抽象接口 `TransferSystem` 陈述；把内层转移算子实例化为
  该接口是后续砖（砖 2 桥层 II）的工作，需要服务器级算力重建内层模块。
- **G-2（(MG2′′) 的谱测度形未写）**：曾文原形 `μ^ψ_{N,p}(0, ε₀) = 0` 需要
  转移算子的谱测度（PVM）接口；Mathlib 无无界／有界自伴算子谱测度
  （勘察 §3），本砖只写算子范数形。两者等价性待砖 1 谱表示工具包。
- **G-3（`S_p` 无公开对象）**：`WilsonFamily.Converges` 把固定体积极限
  `row p` 存在量化，不导出为函数；`Hierarchy.correlation` 是体积极限
  之后的对象。故 (MG) 只对抽象接口 `VolumeCorrelations` 陈述；实例化
  需要把构造的固定体积关联提升为命名对象（砖 1／2 的接口工作）。
- **G-4（三副面孔等价性未证，按设计不在砖 0）**：PVM 形 ⟺ 谱形需要
  Stone／SNAG 定理，Mathlib 为零（勘察 §3）；速率形 ⟺ 谱形是曾文
  命题 10.19 的纸面证明，内核化是砖 1。本砖只冻结陈述，不主张等价。
- **G-5（哈密顿量本身无对象）**：公开层 `WightmanTheory` 没有 `H_ξ`
  对象（只有平移作用与能量-动量 PVM），故定义 1.2 的字面形
  `σ(H) ⊆ {0} ∪ [Δ, ∞)` 无法直接写；PVM 形即其在公开层上的等价替身
  （依据见勘察 §2 第 1 条）。

## 下一步

1. 主线建 GitHub 仓并接同款 CI（build＋公理审计、sorryAx 失败门），
   首次运行即完成本砖的构建验证；若 CI 报陈述文件展开错误，按错误逐条
   修 `Gap/Statement.lean`（陈述本身已按上游可编译惯用法写成，预期至多
   是命名空间／记号层面的小修）。
2. CI 绿后：砖 0 收尾——把三副面孔与专家组 Comparator 工作流对齐
   （独立参考陈述的冻结方式参考其合并接受定理先例，勘察 §2 第 3 条）。
3. 砖 1（桥层 I）：谱表示工具包＋曾文命题 10.19 内核化；同时处理
   G-2／G-3 的接口提升（转移算子 PVM、`S_p` 命名对象）。

# 质量间隙认证边界 · 砖 0–1 进度

> 本工程是 Yang–Mills 质量间隙的**认证边界／参考陈述**工程：为 OpenAI 构造
> （Gross 专家组 2026-11-10 背书的存在性构造）写下质量间隙谓词的严格陈述。
> 它不证明质量间隙，也不声称向证明推进；它把「间隙对这个构造到底是什么意思」
> 冻结为机器可核对的公共靶子。路线与分砖见
> `~/workspace/yang-mills-mass-gap/ym_mass_gap_survey.md` §7.2 与
> `~/workspace/goals/yang-mills-mass-gap-boundary-map-bricks-0-4/GOAL.md`。

## 当前状态

**砖 0 完成并经 CI 核验（2026-12-04）。** 仓库 github.com/noneNAME114/yang-mills-mass-gap-lean 首跑（提交 636691b）全绿：构建通过、三条见证引理公理恰为三条标准公理、无 sorryAx。本地构建未跑完属本机资源问题，已由 CI 结论 supersede。

**砖 1 已写完；CI 首验失败后修复轮 1 已完成，待主线推送复验
（2026-12-04）。** 内容清单见下「砖 1 已落内容」。CI 首验
（run 47277991302）报错全部集中在 `Gap/Bridge.lean`，共三处真错误：
(i) `LimitSpectralData.corr` 漏写 `{H : HilbertSpace}` 绑定符，
`H` 未绑定（70 行）；(ii) 123 行 `(1 : ℝ≥0∞)` 的 `ℝ≥0∞` 记号
未在本文件作用域内（无 `open scoped ENNReal`），解析失败并连带
`hle1` 证明块及其后续目标（110／116 行 unsolved goals）——第 85 行
的 `declaration uses 'sorry'` 警告是 (i) 引发的合成 sorry 假象，
非文件中存在字面 sorry（grep 已确认零命中）。修复轮 1 改动：
`corr` 补绑定符；`(1 : ℝ≥0∞)` 改写为 `(1 : ENNReal)`；
`hle1` 内 `hx.le` 改为更稳健的 `le_of_lt (Set.mem_Ioi.mp hx)`。
另逐字核对钉版 Mathlib 中 `ENNReal.le_ofReal_iff_toReal_le`、
`ENNReal.ofReal_mul`、`ENNReal.toReal_mono`、`ae_restrict_mem`、
`setLIntegral_const` 的签名，与文件中用法一致；反向方向最后一步
（`ENNReal.ofReal_mul` 补齐 `ofReal (C * e^{-ε₀ t})` 与
`ofReal C * ofReal (e^{-ε₀ t})` 之差）原本就在位，系被 (ii) 的
解析错误掩盖。因本 VM 产不出公共层 oleans，另以**桩件本地验证**
补强：以与公开层同构的桩 `HilbertSpace`（载体＋三实例字段＋
`attribute [instance]` 桥，与 `PublicTheory.lean` 原文一致）替换
`H`，把 `Gap/Laplace.lean` 原文与修复后的 Bridge Part A 全文拼成
单个文件，用钉版工具链（Lean 4.32.0＋Mathlib 81a5d257）完整
展开——**零错误、零 sorry 警告**。Part B 在 CI 首验中未报任何
错误且本轮未动。`Gap/Laplace.lean` 本身只依赖 Mathlib，已在本
VM 上以 `lake env lean` **完整编译零错误**（引理 10.1 全量内核化
成立）。红线自检：`grep sorry / native_decide / axiom` 零命中。

- 工具链 `leanprover/lean4:v4.32.0` 已在本机装好；`lake exe cache get`
  成功：9 个依赖包按 manifest 钉版克隆（mathlib 实测 checkout 在
  `81a5d257`），Mathlib 缓存 8,639 个文件全部下载解压，`.lake` 共 7.8G。
- **本地 `lake build` 未完成**：`PublicTheory` 一模在本 VM 上展开 20 分钟
  未竟——lean 进程存活且持续读盘（累计读 40 GB），但共享 CPU＋页缓存被
  其他线挤占导致 mmap 页反复换入换出（RSS 不升反降），属本机资源形态
  问题、非代码错误信号。已主动终止，未得出任何文件级结论。
- （砖 0 时的「可推送 CI 验证」状态已由上述 CI 全绿结论 supersede；
  本地构建在本 VM 上仍不可行，验证一律以 CI 为准绳。）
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
- 本方代码：`Gap/Statement.lean`（砖 0：三副面孔）、`Gap/Laplace.lean`
  （砖 1：曾文引理 10.1 工具包）、`Gap/Bridge.lean`（砖 1：命题 10.19
  对角形＋(MG2′′) 谱形式），`Gap.lean` 为根模块，`Audit.lean` 为公理
  审计入口（不入默认目标，手动 `lake env lean Audit.lean`）。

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

## 砖 1 已落内容（桥层 I，2026-12-04）

1. **`Gap/Laplace.lean`（已本地内核验证，零错误）**——曾文引理 10.1
   全量：对有限正测度 `μ` 与 `m > 0`，
   `μ((0, m)) = 0 ⟺ ∃ K ≠ ⊤, ∀ τ ≥ 0, laplaceTail μ τ ≤ K e^{-mτ}`，
   其中 `laplaceTail μ τ = ∫⁻_{(0,∞)} e^{-τλ} dμ`（`ℝ≥0∞` 线积分，
   绕开 Bochner 可积性旁条件）。构件：正向界 `laplaceTail_le_exp_mul`
   （支撑形）与其 `[0,∞)` 版 `lintegral_Ici_exp_le_exp_mul`（多一个
   `μ{0} = 0` 假设，供转移算子谱表示直接消费）；反向 per-δ 步
   `eq_zero_of_laplaceTail_le_of_lt`（曾文 `a e^{δτ} ≤ K` 矛盾论证，
   取 `τ₀ = (K+1)/(a(m-δ))`）；反向主定理 `eq_zero_of_laplaceTail_le`
   （沿 `δₙ = m - m/(n+1) ↑ m` 用测度自下连续性组装）；组装 iff
   `laplace_support_iff`。
2. **`Gap/Bridge.lean` Part A（命题 10.19 对角形）**——接口
   `LimitSpectralData`（公开层 `HilbertSpace` 上的真空＋已减真空谱
   测度族，测度有限、支撑于 `[0, ∞)`、原点无原子）；谓词
   `SpectralSupportGap`／`UniformRateClustering`；定理
   `spectralSupportGap_iff_uniformRateClustering`（逐测度套引理 10.1：
   (1)⇒(2) 即引理 10.2 的对角内容，(2)⇒(1) 只用对角，与曾文证法
   一致）＋显式常数推论 `LimitSpectralData.corr_le_of_spectralSupportGap`
   （`C_ψ = μ_ψ(ℝ)`）。
3. **`Gap/Bridge.lean` Part B（(MG2′′) 谱形式，G-2 接口半部）**——
   接口 `SpectralTransferSystem extends TransferSystem`：每 `(N, p, ψ)`
   一个有限谱测度 `μ^ψ_{N,p}`，原点原子 `= |⟨Ω, ψ⟩|²`、总质量
   `= ‖ψ‖²`、谱表示 `‖T_{N,p} ψ‖² = ∫_{[0,∞)} e^{-2 a_N λ} dμ^ψ`；
   谓词 `UniformSpectralGapWith`（谱测度在 `(0, ε₀)` 上为零，对
   `N, p, ψ` 一致）；定理
   `UniformSpectralGapWith.toUniformTransferGapWith`：谱形式 ⟹ 砖 0
   的算子范数形式（`ψ ⊥ Ω` 时原点原子亦为零，套
   `lintegral_Ici_exp_le_exp_mul` 得平方界，再开方）。

## 缺口与阻塞登记

- **G-1（转移算子无公开对象）**：公开层不导出 `T_{N,p}`；OS 半群对象在
  提交内层 `YM/OS/` 等文件，未 vendored（整仓 9,470 模块不在砖 0 范围）。
  故 (MG2′′) 只对抽象接口 `TransferSystem` 陈述；把内层转移算子实例化为
  该接口是后续砖（砖 2 桥层 II）的工作，需要服务器级算力重建内层模块。
- **G-2（(MG2′′) 的谱测度形——砖 1 部分解除）**：谱形式已在砖 1
  Part B 写出（接口 `SpectralTransferSystem`＋谓词
  `UniformSpectralGapWith`），且谱形式 ⟹ 算子范数形式已证
  （`UniformSpectralGapWith.toUniformTransferGapWith`）。仍开：反向
  （范数形 ⟹ 谱形）等价于对每个 `T_{N,p}` 构造谱测度，Mathlib 无
  有界自伴算子谱定理（勘察 §3）；且接口本身无实例——实例化依赖
  G-1／G-6 的解除。
- **G-3（`S_p` 无公开对象——砖 1 复核后维持并写明理由）**：公开层
  无法诚实实例化 `VolumeCorrelations`：`WilsonFamily.Converges` 把
  固定体积行 `row p` 存在量化、不给命名函数；公开层的标号类型
  `FieldLabels.carrier` 上也没有词代数结构（拼接／共轭／时间平移
  在内层），硬凑实例等于伪造对象。故 (MG) 维持抽象接口陈述，
  实例化留待内层对象可得之时（与 G-1 同门）。
- **G-4（三副面孔等价性未证，按设计不在砖 0）**：PVM 形 ⟺ 谱形需要
  Stone／SNAG 定理，Mathlib 为零（勘察 §3）；速率形 ⟺ 谱形是曾文
  命题 10.19 的纸面证明，内核化是砖 1。本砖只冻结陈述，不主张等价。
- **G-5（哈密顿量本身无对象）**：公开层 `WightmanTheory` 没有 `H_ξ`
  对象（只有平移作用与能量-动量 PVM），故定义 1.2 的字面形
  `σ(H) ⊆ {0} ∪ [Δ, ∞)` 无法直接写；PVM 形即其在公开层上的等价替身
  （依据见勘察 §2 第 1 条）。
- **G-6（Stone／SNAG 缺位，砖 1 新登记）**：`LimitSpectralData` 的谱
  测度无法从真实的 `WightmanTheory` 构造——把其能量-动量 PVM 沿
  `p ↦ p⁰` 推前并做 OS 重构得到 `[0, ∞)` 上的谱测度，需要
  Stone／SNAG 型谱机器，Mathlib 为零（勘察 §3）。故 Part A 的等价
  定理是对接口的定理，不是该构造的定理；接口与构造的接合留待
  谱机器出现或内层对象开放。
- **G-7（命题 10.3 的稠密性识别未内核化，砖 1 新登记）**：曾文以
  命题 10.3（Urysohn＋场词定义域稠密）把「对一切 `ψ` 的支撑陈述」
  提升为「`σ(H) ⊆ {0} ∪ [ε₀, ∞)`」；本砖的 `SpectralSupportGap`
  停留在逐 `ψ` 形式。提升需要 `H` 算子对象（同 G-5）与公开层上
  的场词稠密性，均不可得。
- **G-8（非对角形式未内核化，砖 1 新登记）**：命题 10.19 的 (2) 在
  曾文中对一切 `ψ, χ ∈ D` 陈述；其 (1)⇒(2) 经引理 10.2 的极化／
  复测度 Cauchy–Schwarz 步。本砖只证对角形（曾文 (2)⇒(1) 实际
  只消费对角，故等价定理不受影响）；非对角形需要复谱测度
  `μ_{ψ,χ}` 与全变差估计，Mathlib 无此基础设施。

## 下一步

1. 主线推送砖 1 修复轮 1 并跑 CI 复验（build＋公理审计）：
   `Gap/Laplace.lean` 已本地验证；`Gap/Bridge.lean` Part A 已以
   桩件在钉版工具链下本地完整展开验证（见「当前状态」），Part B
   以 CI 为准绳。CI 若仍报 Bridge 错误，按错误逐条修，砖 0 陈述
   口径不动。
2. 砖 2（桥层 II）：曾文定理 10.17（点态 Laplace 收敛＋(MG2′′) ⟹
   连续谱间隙）与命题 10.26 的条件架构内核化，(B-a)/(B-b)/(B-c)
   分解，(B-c) 登记为公开假设；PVM 面孔与谱面孔的接合点在此砖
   以接口定理形式给出（实质等价仍受 G-6 制约）。
3. 砖 3（反例层）：命题 10.5／10.7 的广义自由场反例族内核化
   （「已登记输入包不蕴含间隙」的内核证书）。

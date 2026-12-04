# 质量间隙认证边界 · 砖 0–3 进度

> 本工程是 Yang–Mills 质量间隙的**认证边界／参考陈述**工程：为 OpenAI 构造
> （Gross 专家组 2026-11-10 背书的存在性构造）写下质量间隙谓词的严格陈述。
> 它不证明质量间隙，也不声称向证明推进；它把「间隙对这个构造到底是什么意思」
> 冻结为机器可核对的公共靶子。路线与分砖见
> `~/workspace/yang-mills-mass-gap/ym_mass_gap_survey.md` §7.2 与
> `~/workspace/goals/yang-mills-mass-gap-boundary-map-bricks-0-4/GOAL.md`。

## 当前状态

**砖 0 完成并经 CI 核验（2026-12-04）。** 仓库 github.com/noneNAME114/yang-mills-mass-gap-lean 首跑（提交 636691b）全绿：构建通过、三条见证引理公理恰为三条标准公理、无 sorryAx。本地构建未跑完属本机资源问题，已由 CI 结论 supersede。

**砖 1 完成并经 CI 核验（2026-12-04）。** CI 复验（run
47279672870，提交 8a0785d）全绿：总耗时 4 分 46 秒，Build 与
Axiom audit 两步均通过，审计覆盖 11 条声明、公理恰为三条标准
公理、无 sorryAx。内容清单见下「砖 1 已落内容」。CI 首验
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

**砖 3 完成并经 CI 核验（2026-12-04）。** CI run 47300735430
（提交 ae1d4d4）SUCCESS（4m10s）：构建全绿，公理审计 44 条全部
打印且每条恰为 [propext, Classical.choice, Quot.sound]，全日志
零 Unknown constant、零真 error。内容清单见下「砖 3 已落内容」。验证方式沿砖 1 桩件法：
桩件 `~/workspace/yang-mills-mass-gap/stubcheck/stub4.lean`＝同构桩
`HilbertSpace`＋`Gap/Laplace.lean` 原文＋Bridge Part A＋Bridge2 §1
（`LimitSpectralData` 接口与砖 3 所消费的桥定理签名逐字与正式文件
一致），砖 3 全文（`Gap/Counterexample.lean`，501 行）逐节拼入后以
钉版工具链完整展开——**零错误、零 sorry 警告**。正文与桩件的差别
仅在 import 链与 `open` 集合（已逐项对齐 Laplace.lean 口径，含
`open ENNReal`——`ℝ≥0∞` 记号的作用域，砖 1 有过同类事故），最终
结论以 CI 为准绳。审计名单新增 25 条（`Audit.lean`，全部带
`YangMills.` 前缀），总审计覆盖达 44 条；CI 审计步骤已加固（日志
含 error 即判红），不会重演砖 2 的静默跳过。砖 0–2 已核验陈述
口径未动；本砖未 `git push`（按分工由主线统一推送）。

**砖 4 完成并经 CI 核验（2026-12-04）；砖 0–4 计划全部完成。**
主线推送提交 2706b58 后 CI run 47309722624（run #11）全绿
（6m10s）：构建通过、审计 72/72 条全部打印且恰为三条标准
公理、零 Unknown constant、无 sorryAx。内容清单见下「砖 4
已落内容」。本地验证方式沿砖 1–3 桩件法：
桩件 `~/workspace/yang-mills-mass-gap/stubcheck/stub5.lean`＝
`HilbertSpace` 全文桩（与 `PublicTheory.lean` 原文一致）＋
`GaugeGroup`／`WilsonFamily` 缩减桩（只留砖 4 消费的 `n`／
`denominator` 字段）＋`mesh` 逐字＋`TransferSystem`／
`UniformTransferGapWith` 逐字副本，砖 4 全文
（`Gap/PartII.lean`，1063 行）逐节拼入后以钉版工具链完整
展开——**零错误、零警告**；正式文件正文与桩件正文逐行多重集
比对一致（仅节序按 §1–§9 重排）。28 条新声明在桩件上
`#print axioms` 全部恰为三条标准公理（日志
`stubcheck/stub5_audit.log`）。审计名单新增 28 条（全部带
`YangMills.` 前缀），总审计覆盖达 72 条。红线自检：全仓
`grep sorry / native_decide / axiom` 零命中。砖 0–3 已核验
陈述口径未动；本砖未 `git push`（按分工由主线统一推送）。
**砖 0–4 至此全部落砖并经 CI 核验——勘察 §7.2 的验证形
子目标计划收官。此后本线转入待命：砖 5（为 (MG) 寻找真正
的新红外输入）是研究形工作，无排期；缺口台账 G-1…G-19 为
边界地图的正式组成部分。**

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
  对角形＋(MG2′′) 谱形式）、`Gap/Bridge2.lean`（砖 2：定理 10.17＋
  PVM 接合点＋命题 10.26 条件架构）、`Gap/Counterexample.lean`
  （砖 3：反例层），`Gap.lean` 为根模块，`Audit.lean`
  为公理审计入口（不入默认目标，手动 `lake env lean Audit.lean`）。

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

**砖 2 完成并经 CI 核验（2026-12-04）。** CI run 47294538407
（提交 fa113a0）SUCCESS（5m00s）：构建全绿（8663 任务），公理
审计 19 条全部打印且每条恰为 [propext, Classical.choice,
Quot.sound]，全日志零 Unknown constant、零 sorryAx。内容清单见下
「砖 2 已落内容」。本 VM 产不出公共层 oleans，沿用砖 1 桩件法做
本地验证：三个拼接文件（存 `~/workspace/yang-mills-mass-gap/stubcheck/`）
分别覆盖三节——桩 `HilbertSpace`／`FieldLabels`／
`EnergyMomentumMeasure`／`Spacetime`／`time` 逐字取自公开层原文，
缩减桩三处并如实登记：`WightmanTheory` 只保留 `energyMomentum`
字段（Gap 文件唯一用到的字段）、`GaugeGroup` 只保留 `n`、
`WilsonFamily` 只保留 `denominator` 字段与逐字 `mesh` 定义；
拼入的 `Gap/Laplace.lean`、`Gap/Statement.lean`、`Gap/Bridge.lean`
相关段落与 `Gap/Bridge2.lean` 三节均为原文逐字。三件均以钉版
工具链（Lean 4.32.0＋Mathlib 81a5d257）完整展开——**零错误、零
sorry 警告**。（全量 `import Mathlib` 的桩件编译在本 VM 上重演
mmap 抖动，已改用定向导入集；导入集差异不影响声明本身，真实
构建经 `Gap.Bridge → … → PublicTheory` 全量导入。）桩件验证抓到
并已修复两处真错误：(i) 定理 10.17 证明中 `hτ.le`（`hτ : 0 ≤ τ`
无此投影）改为 `hpos.le`；(ii) 第二节两处
`ENNReal.toReal_eq_zero_iff` 的裸点投影 `.mpr`／`.mp` 不成立
（该引理带显式参数），改带括号
`(ENNReal.toReal_eq_zero_iff _).mpr`／`.mp` 并在用处先以
`Measure.real_def` 展开 `.real`。`Audit.lean` 已补入砖 2 的 8 条
声明（审计覆盖 11 → 19 条），待 CI 随砖 2 一并核验。红线自检：
全仓 `grep sorry / native_decide / axiom` 零命中。
CI 修复第 1 轮（2026-12-04）：CI run 47291617853（提交 daac7f8）
失败，`Gap/Bridge2.lean` 第 172、191 行解析错误 `expected token`
——文件头未 `open scoped ENNReal`，两处 `∃ K : ℝ≥0∞` 的记号不在
作用域内（与砖 1 `Bridge.lean` 的同名故障同根）。修法照砖 1 先例：
两处 `ℝ≥0∞` 改全拼 `ENNReal`，不加 `open scoped`；桩件
`stubcheck/stub1.lean` 对应两行同步改后重新展开验证，零错误、零
sorry 警告（日志 `stubcheck/stub1_fix1.log`），待主线推送 CI 复验。

## 砖 2 已落内容（桥层 II，2026-12-04）

文件 `Gap/Bridge2.lean`（`import Gap.Bridge`），三节：

1. **定理 10.17（§1）**——接口 `VolumeSpectralApproximation`
   （沿子列的有限体积已减真空谱测度 `μ̃^ψ_p`：有限性、体积一致
   质量界 `μ̃^ψ_p(ℝ) ≤ ‖ψ‖²`（曾文常数 `C_ψ = ‖ψ‖²`，与体积
   无关）、极限测度自身的质量界、约化 Laplace 变换在每个
   `t > 0` 的点态收敛（曾文定理 6.4 的结论、注 10.18 的口径）；
   有限体积向量与极限向量的识别（场词字典）打包进接口、不从
   公开层构造（G-6／G-9）。主定理
   `VolumeSpectralApproximation.spectralSupportGap`：近似列谱
   测度在 `(0, ε₀)` 上为零（(MG2′′) 的谱形式）⟹ 极限理论谱
   支撑间隙（同一 `ε₀`，对一切子列极限成立——曾文的子列无关
   性）；证法即曾文：引理 10.1 正向界逐体积（常数 `‖ψ‖²`）、
   在界中取极限（`t > 0`）、`t = 0` 用质量界、引理 10.1 反向。
   推论 `uniformRateClustering`（经砖 1 的命题 10.19 对角形）。
   (B-b) 转换步 `approxSupportGap_of_laplaceRate`（一致 Laplace
   速率 ⟹ 逐体积支撑间隙，引理 10.1 反向逐体积）与命题
   10.26(2) 的桥形 `spectralSupportGap_of_laplaceRate`（两者复合）。
   命题 10.3 的提升不在陈述内（G-7）。
2. **PVM 接合点（§2）**——假设结构 `PVMSpectralJunction`
   （slab 相容性：极限谱测度在能量 slab `(0, Δ)` 上的值 = 理论
   自身对角测度在时空 slab `{0 < p⁰ < Δ}` 上的值）；算子代数
   引理 `EnergyMomentumMeasure.projection_eq_zero_of_diagonal_eq_zero`
   （`diagonalIdentity`＋自伴＋幂等 ⟹ `‖E(s)ψ‖² = ⟨ψ, E(s)ψ⟩ = 0`）；
   接口定理
   `PVMSpectralJunction.spectralSupportGap_iff_massGapPVMWith`：
   接合假设下谱支撑间隙 ⟺ 砖 0 的 PVM 面孔（同一宽度 `Δ`）。
   接合假设本身即 Stone／SNAG 的落点，登记为假设、不证（G-6）。
3. **命题 10.26(1) 条件架构（§3）**——(B-a) 作数据
   `GapTransportData`（固定体积哈密顿量间隙 `Δ_p`、转移速率
   `Δ_{N,p}`、谱实现字段 `realized`）；(B-c) 登记为命名公开
   假设结构 `BridgeHypothesisBc`（一致下界 `Δ_p ≥ ε₀` 输运到
   `Δ_{N,p} ≥ ε₀`；曾文命题 10.14 表明无已登记输入提供之，
   **未证、不得冒充已证**）；输运步定理
   `GapTransportData.uniformSpectralGapWith_of_transport`
   （(B-a)＋一致速率界 ⟹ 一致谱形式 (MG2′′)）；架构定理
   `GapTransportData.uniformTransferGapWith_of_MG`：(MG) 经
   (B-b) 的结论（以假设 `hBb` 形式给出，其转换内容已在 §1 证明、
   识别半部登记为 G-9）与 (B-c) 假设，组装出算子范数形式
   (MG2′′)（经砖 1 的
   `UniformSpectralGapWith.toUniformTransferGapWith`）。架构定理
   证明的是分解完备性，不是任何开放输入成立。

## 砖 3 已落内容（反例层，2026-12-04）

`Gap/Counterexample.lean`——曾文命题 10.5／10.7 的广义自由场反例族。
内核化层级＝砖 1 的 `LimitSpectralData` 接口，即已登记输入包的谱
面孔（有限正测度、支撑于 `[0, ∞)`、0 处无原子——砖 1–2 一切桥定理
所消费的全部输入）。模型：检验空间取 ℂ，谱测度
`ψ ↦ ‖ψ‖² • ρ̃`。

1. **§1 原子测度**：`ρ̃ = ∑' k, 2^{-(k+1)} • δ_{2^{-(k+1)}}`（曾文
   `∑_{k≥1} 2^{-k} δ_{2^{-k}}` 的重标）。测度值公式、总质量 1
   （有限测度实例）、`ρ̃ (Iio 0) = ρ̃ {0} = 0`、每条带 `(0, ε)` 质量
   为正（原子列在 0 凝聚）。
2. **§2 模型即数据**：`gffData : LimitSpectralData gffSpace`，
   接口每条字段逐项验证成立。
3. **§3 主定理（10.5(c)(d)）**：`not_spectralSupportGap_gffData`
   （任意宽度无支撑间隙）；`exists_limitSpectralData_no_gap`
   （∃ 满足输入包全部条款的谱数据而无间隙——「已登记输入包不
   蕴含间隙」的内核证书）；`not_uniformRateClustering_gffData`
   （经砖 1 命题 10.19 的 iff，连一致指数聚类速率也不可导出）。
4. **§4 关联函数（10.5(a)＋(b) 下半）**：`gffData_corr`
   （`corr ψ t = ‖ψ‖² · G̃(t)`，经 `laplaceTail` 对 `ρ̃` 的逐项
   求和恒等式）；`gffCorr_tendsto_zero`（E4 无速率聚类，支配
   收敛）；`gffCorr_lower_bound`：`t ≥ 2` 时 `e⁻¹/(2t) ≤ G̃(t)`
   （夹心原子 `exists_atom_sandwich`：`(1/(2t), 1/t]` 内必有
   原子）。**10.5(b) 的上界** `G̃(t) ≤ C/t`（曾文 (10.4)，
   `C = 2 / log 2`）**未内核化**——需要全尾的二进分块求和，
   反例证书不依赖它；仅在此登记，不冒充已证。
5. **§5 紫外完备化（10.7 的红外内容）**：`gffDataUV ν`——对任意
   有限正测度 `ν`（支撑于 `[0, ∞)`、0 处无原子；支撑于
   `[1, ∞)` 的紫外类经 `gffDataUV_hypotheses_of_support` 满足
   假设），`not_spectralSupportGap_gffDataUV`：完备化后的模型
   仍无间隙。10.7 的字面短距渐近未内核化（G-10）；高斯／Wick
   实现为公开层 `WightmanTheory` 实例未构造（G-11）。

## 砖 4 已落内容（Part II 条件层，2026-12-04）

`Gap/PartII.lean`（1063 行）。曾文 Part II 是一条**条件路线**：
(COH)＋(TUN)＋(SPEC) ⟹ 定理 14.1。本砖按砖 1–3 的同一纪律
内核化：曾文证的我们证，曾文设的登记为命名假设，接口够不着的
登记为缺口。本文件不无条件地证明 (MG) 中的任何一条。

1. **§1 调度与匹配恒等式（全证）**：`TunnelingSchedule`
   （b0／cK／Bstar／βbar 及正性）与派生定义 `κstar`
   （κ* := (2b₀cKB*)⁻¹）、`A`（:= e^{−β̄/(2b₀)}）、`β`
   （β(a) := β̄ − 2b₀·log a）、`κ`（κ(a) := β(a)·κ*）。
   `cK_mul_κ_mul_Bstar`：cK·κ(a)·B* = β(a)/(2b₀)；
   **`matching_identity`：(11.2) e^{−cK·κ(a)·B*} = A·a（a > 0）**，
   纯调度代数全证。另 `mesh_pos`／`mesh_le_one`（0 < a_N ≤ 1）
   与 `κ_mesh_pos`（κ_N > 0：log a_N ≤ 0 ⟹ β_N ≥ β̄ > 0）。
2. **§2 (TUN) 登记为命名假设＋(13.6) 全证**：`HypothesisTUN`
   只记录 §13–14 实际消费的定量内容——势垒恒等式
   Δ_p = cK·B*（以速率指数 cK·κ_N·B* 的写法消费）、Morse
   曲率 μ_p／ω_p 的一致双边界、c♯ ∈ [1/8, 8]。几何条款
   （双阱、输运路径、叶状结构、作用量分离 (11.4)、C⁴ 界、
   双 Lipschitz Jacobian）是曾文 Remark 11.2 明言的与间隙
   等强的微观内容（其 (O3)），文档字符串如实标注：
   **未证、未冒充**。`prefactor`（Λ(p)，(13.5)）与
   `prefactorLo`／`prefactorHi`；**`prefactor_bounds`：
   (13.6) Λ⁻ ≤ Λ(p) ≤ Λ⁺ 全证**，`prefactorLo_pos`。
3. **§3 速率包＋(SPEC)＋定理 14.1**：`TunnelingRateData`
   （Prop 13.4 的下界形：Λ(p) 以 Λ⁻ 代入——由 (13.6) 辩护；
   相对误差常数 C₁；粗层一致速率，即 Lemma 10.11 点态
   正性的一致形）。Prop 13.4 自身的推导（Lemma 13.1 的
   Laplace 渐近＋coarea (13.1)＋Lemma 12.1 纤维间隙）登记
   为 G-12。`err_factor_ge`（κ_N ≥ (2C₁)² 时相对误差因子
   ≥ 1/2）、`rate_fine`（细层 (13.4)＋(11.2) ⟹
   ρ ≥ (Λ⁻A/2)·a_N）、**`rate_uniform`（全层一致界
   ρ_latt(N, p) ≥ ε₀'·a_N，ε₀' := min (Λ⁻A/2) 粗层速率）**。
   `HypothesisSPEC`：（SPEC) 的可消费内容——Ω^⊥ 上一步
   收缩 e^{−ρ_latt}（Lemma B.1 的时间 Dirichlet 形式读法与
   空间键形式的等同属谱侧，登记为假设）。
   **`theorem_14_1`：速率包＋(SPEC) ⟹ 砖 0 的
   `UniformTransferGapWith T ε₀`（算子范数 (MG2′′)）**，
   证明即曾文证明（一致速率界经 (SPEC) 输运）。
   **未断言曾文 (14.2)**：由算子范数形到砖 2 定理 10.17
   的谱测度输入需要范数 ⟹ 谱方向（一步收缩不够，须全部
   幂次），仍属 G-2 余项。
4. **§4 (COH)＋B.10 归约步**：`HypothesisCOH`（可消费
   内容：E[B_N] ≤ B* 一致界——固定调度 B* 与势垒 cK·B*
   者）；`CohAssemblyData`（Lemma B.7 的装配数据：
   respC／c4／muHarm 及正性、(B.6) 界 `b7_bound`、
   `Bstar_eq : B* = C²c₄/(8μ_harm)`）；
   **`CohAssemblyData.toCOH`：B.10 的归约步已证**——附录 B
   条款以 B.7 装配形给出后 (COH) 随之成立。B.7 自身的
   证明登记 G-15；B.10 的另一余项登记 G-16。
5. **§5 B.2 代数核（全证）**：`matQ`（四元数定义表示）；
   **`det_matQ`：det mat(q) = |q|²**；
   **`matQ_conjTranspose_mul`：mat(q)ᴴ·mat(q) = |q|² • I**
   （两奇异值皆 |q| 的内容）；块和推论
   `det_matQ_blockSum`／`matQ_blockSum_conjTranspose_mul`
   （det Ȳ_b = |q̄_b|²）。B.2 的概率条款登记 G-13。
6. **§6 B.3 矩（由对称性全证）**：`HaarSymmetry`（概率
   测度＋单位球面支撑＋坐标置换／单坐标翻转不变性——即
   曾文 B.3 引用的 Haar 保持事实本身）；
   **`haar_mean_zero`：E[u] = 0**（翻转论证）；
   **`haar_second_moments`：∫ x_i·x_j dμ = δ_ij/4**
   （对角：置换不变 ⟹ 四者相等、总和 = ∫∑(x_k)² dμ = 1；
   非对角：翻转 ⟹ 积分自负）。Haar 测度本身的构造与
   对称性核验登记 G-17；(B.3) 的尺度不变形登记 G-18。
7. **§7 (B.4) 计数核（全证）**：**`flow_counting`**——流的
   路径分解 ⟹ ∑_e f(e) = ∑_γ w_γ·len(γ)，即 (B.4) 的
   双计数内容；`HarmonicPotential`（有限图调和势＋边界
   集 S／T）与 `flow`、`flow_sum_eq_zero`（边界外总出流
   为零）、`V_lt_of_flow_pos`（正流边上势严格下降——
   B.6 无环性的影子）。B.5 的路径分解存在性与 B.6 的
   电流追踪链 (B.5) 登记 G-14。
8. **§8 B.8 层蛋糕核（全证）**：**`inverse_moment_bound`**：
   概率测度 μ、可测 F、小球界 μ{|F| < r} ≤ C·r³（∀ r > 0）
   ⟹ ∫⁻ (ofReal |F|)⁻¹² dμ ≤ 1 + ofReal (8C)。二进壳层
   证明：小球界先逼 μ{F = 0} = 0；壳层
   A_n = {|F| < (1/2)^n} 上被积函数 ≤ 4^{n+1}，壳层积分
   ≤ 4^{n+1}·C·(1/2)^{3n}，几何级数求和得
   4C·∑(1/2)^n = 8C。曾文的尖锐值登记 G-19。
9. **§9 B.11 窗口（全证）**：`kappaStar_eq`（B* 取 B.7
   界值时 κ* = 4μ_harm/(b₀cKC²c₄)）；
   `kappaStar_ge_two_iff`（κ* ≥ 2 ⟺
   C² ≤ 2μ_harm/(b₀cKc₄)；以 2/b₀ = 48π²/11 ≈ 43.07、
   cK = 1 读即曾文窗口）；`feasibility_window`
   （∃ C ≥ 2 使 κ* ≥ 2 ⟺ 2b₀cKc₄ ≤ μ_harm，见证
   C = 2；即曾文非空判据 μ_harm ≥ 4c₄/43.07，c₄ = 2
   时 ≈ 0.1857）；`TunnelingSchedule.κstar_eq_of_Bstar_eq`
   （调度上的读法）。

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
- **G-6（Stone／SNAG 缺位，砖 1 新登记；砖 2 显式化、维持）**：
  `LimitSpectralData` 的谱测度无法从真实的 `WightmanTheory`
  构造——把其能量-动量 PVM 沿 `p ↦ p⁰` 推前并做 OS 重构得到
  `[0, ∞)` 上的谱测度，需要 Stone／SNAG 型谱机器，Mathlib 为零
  （勘察 §3）。故 Part A 的等价定理是对接口的定理，不是该构造的
  定理；接口与构造的接合留待谱机器出现或内层对象开放。砖 2 已把
  接合点显式化为假设结构 `PVMSpectralJunction` 并证明其条件等价
  （`spectralSupportGap_iff_massGapPVMWith`），但接合本身（对该
  构造导出 slab 相容性）仍是 G-6，未动。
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
- **G-9（(B-b) 的识别半部未内核化，砖 2 新登记）**：命题 10.26(1)
  的 (B-b) 有两半——转换步（(MG) 的速率经引理 10.1 逐体积变为
  支撑间隙）已在砖 2 §1 证明
  （`approxSupportGap_of_laplaceRate`）；识别半部——(MG) 的固定
  体积关联 `S_p`（接口 `VolumeCorrelations.corr`）与固定体积谱
  数据（`SpectralTransferSystem.specMeasure`／
  `VolumeSpectralApproximation.approxMeasure` 的 Laplace 变换）
  是同一对象的两种面孔——无任何已登记等式：公开层不导出 `S_p`
  （G-3），谱测度亦无实例（G-1／G-6）。故架构定理中 (B-b) 只能
  以结论假设 `hBb` 的形式出现；G-9 的解除与 G-1／G-3／G-6 同门。

- **G-10（命题 10.7 的字面紫外渐近未内核化，砖 3 新登记）**：砖 3
  §5 只取 10.7 的红外内容——对一切紫外完备化 `ν` 的全称量化。
  10.7 原文的短距数据（定理 9.9 的常数 `AG`、定理 9.20 的 OPE
  系数、`ρUV (dE) = c·E⁵ log⁻²(E + e) 1_{E≥1} dE` 的字面形）不在
  本砖范围：它们是 `ν` 的泛函，而反例对 `ν` 的任何取值都成立，
  证书不依赖其字面形。解除条件：将来若要对某具体理论核对短距
  数据，需先有该理论的谱测度实例（与 G-1／G-6 同门）。
- **G-11（广义自由场的高斯实现未构造，砖 3 新登记）**：砖 3 的
  反例活在 `LimitSpectralData` 接口层；把其层级结构（一族相容的
  n 点函数／Wick 层次）实现为公开层 `WightmanTheory` 的一个
  实例、逐条核对 (AN1)／(PH1)–(PH3) 的字面 OS 形式，未做。理由：
  砖 1–2 的一切桥定理只消费接口字段，接口层证书已给出「已登记
  输入包不蕴含间隙」的完整逻辑内容；字面实现依赖公开层场对象
  的内层可得性（与 G-1／G-3／G-6 同门）。
- **G-12（Prop 13.4 的推导未内核化，砖 4 新登记）**：Lemma 13.1 的
  双阱 Laplace 渐近（正规形、鞍点曲率进入 Λ(p) 的方式、
  Remark 13.3 的一致性）、coarea 分解 (13.1)、Lemma 12.1 的横向
  纤维间隙，三者在 (COH) 块控制下装配为速率公式 (13.4)。砖 4 中
  (13.4) 以 `TunnelingRateData.rate_lower` 的下界形作为接口输入
  进入；定理 14.1 的条件架构不依赖其证明。
- **G-13（Lemma B.2 的概率条款未内核化，砖 4 新登记）**：
  P(|q̄_b| < h) ~ C·(h/‖w‖₂)⁴（局部极限定理／Haar 密度在 0 处的
  正则性；逆矩指数 γ = 4 的来源）。砖 4 §8 的小球假设即以此为
  据；其经 B.8 的 ‖w‖² 加权后的 r³ 形与常数追踪未在此核验。
- **G-14（B.5 路径分解存在性＋B.6 电流追踪链未内核化，砖 4
  新登记）**：路径分解的贪心抽取、恒等式 (B.5) 的簿记
  （I_b ≤ I_tot、边界电流 = Σ_b I_b）、D 的无环性作为分解
  陈述，均未做——Lean 的 SimpleGraph 流分解 API 缺失是主要
  成本。已落：(B.4) 的双计数恒等式本身，及调和性／无环性的
  影子引理（`flow_sum_eq_zero`、`V_lt_of_flow_pos`）。
- **G-15（Lemma B.7 的证明未内核化，砖 4 新登记）**：Hölder
  (3, 3/2) 步、隐函数响应界 δ_b ≲ C·s_b/|q̄_b|、以及
  (B.4)／(B.5) 向 (B.6) 的装配，未做。(B.6) 在砖 4 中以
  `CohAssemblyData.b7_bound` 作为装配输入进入；B.10 归约步
  本身已证。
- **G-16（Prop B.10 的其余余项未内核化，砖 4 新登记）**：
  (i) 设计界 p ≥ p₀ > p_c（Remark B.12）下 μ_harm 平台值的
  正性——平台值本身是数值／模型层输入（Remark B.13），砖 4 中
  以 `CohAssemblyData.muHarm_pos` 作为数据进入；(ii) 单键 →
  多键的 SU(2) 输运扩展（§12 与附录 B 均未给出）。
- **G-17（Haar 测度构造与对称性核验未做，砖 4 新登记）**：
  SU(2) ≅ S³ 上 Haar 测度的构造、坐标翻转／置换保持该测度的
  核验，未做。`HaarSymmetry` 三字段对真正的 Haar 测度成立是
  曾文 B.3 的引用事实；砖 4 只证「对称性 ⟹ 矩恒等式」。
  Mathlib 有局部紧群的 Haar 测度理论，缺的是球面模型的等同
  与对称性保持性的核验。
- **G-18（(B.3) 的尺度不变形未内核化，砖 4 新登记）**：
  inf_{中心} λmin(Σ_N)/‖w_N‖²₂ ≥ 1/4 需要块和
  q̄ = Σ_x w_x u_x 在独立性下的协方差簿记（E[q̄q̄ᵀ] 的
  ∑ w_x² 权重）与重新定心的一致下界。砖 4 §6 已证单 u 的
  E[u] = 0 与 E[uuᵀ] = (1/4)I₄。
- **G-19（Lemma B.8 的尖锐值未内核化，砖 4 新登记）**：端点
  J = 2 与 J → ∞ 的解析值（= 2）、内部 sup ≤ 2.1（曾文中
  内部值即为数值计算，非证明），以及 B.8 结论以曾文精确
  常数 c₄ 装配进 B.7 的方式，未做。砖 4 §8 已证「小球 r³ 界
  ⟹ 显式有限逆矩（常数 8C）」的蕴含本身。

## 下一步

1. ✅ 砖 2 已推送并 CI 核验落砖（见上「当前状态」砖 2 条目）。
   - 修复记录（2026-12-04，CI run 47293544963 后）：该轮构建绿、
     审计打印 14 条全净，但审计日志另有 5 条 Unknown constant
     错误——Audit.lean 第 11–15 行的 Laplace 五定理漏写
     `YangMills.` 命名空间前缀（自砖 1 写入起即如此，此前各轮
     未被发现的原因是审计步骤用 tee 管道掩盖了 Lean 的非零
     退出码、且仅 grep sorryAx）。五定理本体经本地编译＋
     全仓 sorry 零命中，内容无虞；缺的只是 CI 审计覆盖。
     已修：Audit.lean 五名补全前缀；工作流审计步骤加
     `set -o pipefail` 并对日志中的 error 直接判失败，
     同类静默跳过今后会让 CI 变红。复验轮（run 47294538407）
     已确认 19 条全打印、全净，本项关闭。
2. ✅ 砖 3 完成并经 CI 核验落砖（run 47300735430，审计 44 条
   全净；见上「当前状态」砖 3 条目与「砖 3 已落内容」）。
3. 砖 4 已建成并经桩件法本地核验（见上「当前状态」砖 4 条目
   与「砖 4 已落内容」）：待主线推送并取得 CI 全绿＋审计
   72 条全净后，与砖 0–3 同级落砖。**砖 0–4 至此全部建成**；
   其余缺口（G-1…G-19）即认证边界的现状，砖 5（任何真正新
   输入）仍是研究形、未排期。

# PhaseRecovery · 2026-12-16

本表在原审计基础上补入了循环群构造。声明名默认在 `PhaseRecovery` 下。复编步骤见 [README](README.md)，公理输出见 [axioms.txt](axioms.txt)。

## 论文逐项对照

| 论文 | 已通过的 Lean 声明 | 尚未认证的内容 |
|---|---|---|
| 1.1 `thm:15` 15A | `uniqueness_15A`, `small_congruent`, `good_anchors`, `one_pass_bound`, `good_candidate`, `screen_eq`, `verify_iff`, `trials_card`, `recover_complete`, `recover_sound`, `recovery_15A` | 原判据 256²M²≤n⁵ 的唯一性、恢复正确性、候选数上界已证。字典操作和位时间模型、双参数加强版未证。 |
| 1.1 `thm:15` 15B | `Switch.cyclic_switch` | 已验证具体循环群构造的基数、同测性、非等价性及 CRT 映射保持 E 和 M。精确碰撞多项式与渐近结论尚未纳入本版机械证明。 |
| 1.2 `thm:16B` | 无 | 未把删行界和秩亏接到全部解枚举、参数增长与位复杂度。 |
| 1.3 `thm:16A` | `Encoding.dimension_iff`, `three_anchor_alignment`, `local_distance` | 仅维数等价及初始组合界。缺 L4–L9，未证对数增益。 |
| 1.4 `thm:B8` | `mixed_repeated_bound`, `B8_count` | 已证混合差非唯一点对计数。缺移位界、Hölder、逐点相干、测度上界、广义等差盒和解离维数。 |
| 2.1 `lem:counts` | `E_table`, `M_table`, `nE_le_M`, `tripleEnergy_table`, `permutation_count`, `tripleEnergy_partition`, `E_congr`, `M_congr`, `Distance.diff_excess_sq`, `Distance.sum_excess_sq` | M 为六元组原始计数，表等式用加法消去负项。E 用有序差的额外起点计数，尚未另行给出与全部非排列等和四元组的双射。平方和界采用任意有限键集平移。 |
| 2.2 `lem:anchors` | `ghost_bound`, `three_anchor_bound`, `excess_sum`, `excess_sum_M`, `good_anchors` | 已证 M 界与存在性。需另证 H₀ 界后才能得到 min(M,H₀)。存在互异三锚点使用 n≥3。 |
| 2.3 `lem:align` | `local_distance`, `compare_edges`, `third_or_ghost`, `alignment_raw`, `alignment_two`, `minimum_rep`, `three_anchor_alignment` | 精确自然数截断形式与 M 版对齐已证。H₀ 加强未证。 |
| 4.1 `lem:rect` | 无 | 缺四边形计数、线性化和删行损失。 |
| 4.2 `prop:rank` | 无 | 缺实 Gram 矩阵 Frobenius 范数与核维数界。 |
| 5.1 `lem:encode` | `Encoding.code_kernel`, `Encoding.code_sum_zero`, `Encoding.code_transfer`, `Encoding.code_table`, `Encoding.decode_code`, `Encoding.decode_axis`, `Encoding.dimension_iff` | 已证底数 6B+1、同测和等价双向保持、n/E/M 保持、含零点的归一化解提升。未证位复杂度。反向嵌入需 d≥1。 |
| 5.2 `lem:clip` | `Distance.diff_excess_sq` | 仅差的平方超额估计。缺混合和、截断系数与范数估计。 |
| 5.3 `lem:littlewood` | 无 | 缺 Fejér 逼近、解析指数、非正频率保持、分块极限与常数。 |
| 6.1 `thm:upper` 16C | 无 | 缺 44/3 下界与可达性、n=50k 三块族闭式和非等价。 |
| 7.1 `lem:B7` | 无 | 缺有理采样反射、Blaschke 总变差和 L² 极限。 |
| 8.1 `thm:16D` | 无 | 缺双侧代换、谱与迹估计及滤波器支撑界。 |
| 8.2 `thm:16F` | 无 | 缺切割代换、Kronecker 积与渐近矛盾。 |
| 9.1 `thm:A3` | 无 | 缺外函数构造、单侧范数与支撑下界。 |
| 9.2 `thm:A4` | 无 | 缺重数窗口和 L²J≤3F。 |
| 10.1 `lem:B1` | 无 | 缺模四平方分层计数。 |
| 10.2 `thm:B3` | 无 | 缺模九立方计数及系数总质量估计。 |
| 10.3 `prop:B2` | 无 | 缺单因子模素数的支撑覆盖估计。 |
| 10.4 `thm:B4` | `NegativeMoment.sum_coeff`, `NegativeMoment.sum_coeff_sq`, `NegativeMoment.moment_bound`, `NegativeMoment.negative_sixth` | 对任意 Finset ℤ 已证 n²⁴≤T⁷S。S 的乘积上界需多项式整除与支撑计数。 |
| 10.5 `cor:smyth` | 无 | 未引入 Smyth 假设或公理，未证 Mahler 下界及推论。 |
| 10.6 `thm:B5` | 无 | 缺二重差滤波器的模九计数界。 |
| 10.7 `thm:B6` | 无 | 缺任意整数滤波器的范数与乘积控制。 |


# 第190节：Rubey–Stump 源文固定统计量的面积伴随障碍

## 190.1 问题、固定口径与结论

第183轮已经建立 Mamede 映射的显式逆 \(I=f^{-1}\)，并证明 NC→NN 限制上的
\[
ne_{NC}(\pi)=cr_{NN}(H(\pi)).
\]
本轮只审计第183轮直接提供的两个量：NC 元素的反射秩 \(\operatorname{rank}\)，以及 Rubey–Stump 源文固定的 NC nesting；后者经 \(H\) 或 \(I\) 读到 NN 侧就是 crossing。问题是它们能否给出原路径的第二指数。

结论是否定的，而且不需要扫描任何权重、补量、秩修正或端点补丁：零面积端点在每个 \(n\ge1\) 已经同时排除秩和 nesting；秩在每个 \(n\ge2\) 另有一阶纤维的边际障碍。满面积和近满面积族的显式分割与闭式只是额外证书，不是修复方案。结论不排除完整 RS 配置的其他函数、非线性泛函或未来独立构造。

文献接口仍采用 Martin Rubey、Christian Stump，*Crossings and nestings in set partitions of classical types*，[arXiv:0904.1097v2](https://arxiv.org/abs/0904.1097v2)，以及 Christos A. Athanasiadis 的 NN 根序模型。源文定义、计数和双射属于明确文献输入；本轮只登记这些固定接口上的新障碍，不主张对源文构造本身的优先权。

## 190.2 三个唯一面积端点的必要值

记唯一零面积、唯一满面积路径为 \(Z_n,F_n\)，其面积分别为 \(0,n^2\)。对 \(n\ge2\)，唯一近满面积路径记为 \(H_n\)，面积为 \(n^2-1\)。若 \(s\) 是 area partner，则由这些面积纤维的唯一性及 \(\operatorname{Cat}(B_n;q,t)\) 的 \(q,t\) 对称性，必有
\[
\boxed{s(Z_n)=n^2,\qquad s(F_n)=0,\qquad s(H_n)=1\quad(n\ge2).}
\]
这里只使用路径唯一性和对称性，不读取保存目标系数。

在 Stump 的 NC 带号排列模型中，这三个代表分别取为
\[
w^Z_n=e=(1,\ldots,n),\qquad
w^F_n=(-n,\ldots,-1),
\]
以及
\[
w^H_n=(1,-n,\ldots,-2)\qquad(n\ge2).
\]
第170轮及第178轮的面积接口分别给出其面积 \(0,n^2,n^2-1\)。

## 190.3 零面积端点的任意阶排除

**定理190.1（秩与源文固定 nesting 的端点障碍）。** 对每个 \(n\ge1\)，反射秩和源文固定 NC nesting 都不是 area partner；把后者经第183轮显式逆通道运输为 NN crossing 也不能消除这一障碍。

**证明。** 零面积代表为恒等元 \(e\)。其正循环全是正单点循环，故 RS 分割只有非零单点块对 \(\{i\},\{-i\}\)，没有 opener、closer、混合弧或零块。因此
\[
\operatorname{rank}(e)=0,\qquad ne_{NC}(\rho(e))=0.
\]
但任何 area partner 在该代表上的必要值都是 \(n^2>0\)。由第189节的精确统计量方向，相应 NN 分割的 crossing 数等于同一个 NC nesting，即也为0。故三个读法在同一个任意阶端点同时失败。证毕。

这一证明没有使用有限穷举，也不依赖所印 \(g\)。特别地，不能把 nesting 改读成 NN crossing 后把同一数值当成新的独立候选。

## 190.4 反射秩的一阶纤维障碍

Athanasiadis 的秩分层 NN 反链模型给出：秩 \(k\) 的 NN 反链数为 \(\binom nk^2\)。第182—183轮的双射把这一计数原样送到 NC 像，故秩边际为
\[
R_n(t)=\sum_{w\in NC(B_n)}t^{\operatorname{rank}(w)}
=\sum_{k=0}^n\binom nk^2t^k.
\]

**定理190.2（秩的一阶纤维障碍）。** 对每个 \(n\ge2\)，反射秩的边际也不可能与 area partner 所需的面积边际相容。

**证明。** 若秩是 area partner，\(q,t\) 对称性会迫使秩边际等于面积边际。然而
\[
[t^1]R_n(t)=\binom n1^2=n^2,
\]
而唯一最高根的逐步下降分类给出面积一纤维恰有 \(n\) 条路径。于是 \(n^2=n\)，与 \(n\ge2\) 矛盾。证毕。

一阶时秩边际与面积边际可以相同，但定理190.1的零面积端点仍然排除秩。因此两条障碍的范围必须分开登记：端点障碍覆盖每个 \(n\ge1\)，一阶纤维障碍覆盖每个 \(n\ge2\)。

## 190.5 满面积族的显式分割与闭式

对 \(w^F_n=(-n,\ldots,-1)\)，RS 分割的非零混合块为
\[
\{i,-(n+1-i)\},\qquad 1\le i\le n.
\]
相应混合弧在 RS nesting 顺序中写成
\[
A_i=(i,i-(n+1)).
\]
这里标签差与位置差都为 \(n+1\)。不同 \(A_i\) 的端点交替而非嵌套，所以混合弧之间没有被计数的 nesting。

若 \(n\) 为偶数，没有零块，也没有任何几何 nesting 对。若 \(n\) 为奇数，令
\[
a=\frac{n+1}{2},
\]
中间混合块成为零块，\(A_a\) 被替换为 \((a,0),(0,-a)\)。对 \(i<a\)，对 \((A_i,(a,0))\) 被计入；对 \(i>a\)，几何对 \(((0,-a),A_i)\) 虽呈 nesting 顺序，却由真正的正 opener—负 closer 短弧条件特殊排除。因此得到
\[
\boxed{
ne_{NC}(w^F_n)=
\begin{cases}
0,&n\text{ 为偶数},\\[2pt]
(n-1)/2,&n\text{ 为奇数},
\end{cases}}
\]
以及
\[
\boxed{\operatorname{rank}(w^F_n)=\left\lceil n/2\right\rceil.}
\]
这些公式由显式块、弧序和特殊排除直接证明，一至十、二十、五十阶的程序重放只是实现校准。

## 190.6 近满面积族的显式分割与闭式

对 \(n\ge2\)，近满面积代表 \(w^H_n=(1,-n,\ldots,-2)\) 的 RS 分割含非零单点块 \(\{n\},\{-n\}\)，以及
\[
\{i,-(n-i)\},\qquad 1\le i\le n-1.
\]
混合弧的正确标签形式为
\[
B_i=(i,i-n).
\]
其在 nesting 顺序中的位置差为 \(n+2\)。因此必须把**标签位移 \(n\)**与**位置位移 \(n+2\)**分开；把 \(B_i\) 误写成 \((i,i-(n+2))\) 会得到错误分割。

不同 \(B_i\) 之间仍无 nesting。若 \(n\) 为奇数，没有零块，故 nesting 为0。若 \(n\) 为偶数，令 \(a=n/2\)，中间零块把 \(B_a\) 替换为 \((a,0),(0,-a)\)。恰有 \(i=1,\ldots,a-1\) 的正侧对被计入，而 \(i=a+1,\ldots,n-1\) 的负侧几何对全部由短弧规则排除。因此
\[
\boxed{
ne_{NC}(w^H_n)=
\begin{cases}
0,&n\text{ 为奇数},\\[2pt]
(n-2)/2,&n\text{ 为偶数},
\end{cases}}
\]
以及
\[
\boxed{\operatorname{rank}(w^H_n)=\left\lfloor n/2\right\rfloor\qquad(n\ge2).}
\]
满面积与近满面积闭式进一步说明：源文固定 nesting 的零块贡献具有明确的奇偶分层，并不是一个未经分析的有限计数现象。

## 190.7 有限复核、双端独立性与正式见证

- 主端：`src/typeb/transport/rubey_stump_statistic_partner_obstruction.py`；
- 独立端：`测试/只读RubeyStump统计量障碍验证.py`；
- 专项：`测试/test_rubey_stump_statistic_partner_obstruction.py`；
- 唯一新见证：`见证/运输/rubey-stump-statistic-partner-obstruction.json`，31954字节，SHA-256 为 `e6c38a493339405595f2d64df3f2c5421d3312e7264c2d6b0febfbcd9075c903`。

主端使用第183轮显式逆、NC 面积与弧统计接口。独立端只用标准库，不导入 `typeb`，也不复制 Mamede 根反链解码；它从带号排列、全反射长度、Kreweras 对偶、Brenti 面积、正循环、\(\rho\)、opener–closer 配置、NN 配置重建和源文弧定义独立重建同一 JSON。独立端不读写文件，普通与 `python3 -O` 输出完全相同。主端拒绝优化模式和覆盖既有见证。

一至六阶分别穷尽2、6、20、70、252、924个 NC 对象，共1274个；为取得完整 NC 集共扫描50362个带号排列。每阶均核对 NC nesting→NN crossing、NC crossing=NN nesting=0、反射秩与配置秩公式、\(\binom nk^2\) 秩分布、面积一系数 \(n\)、秩一系数 \(n^2\)，以及面积—秩和面积—nesting 联合分布的首个非对称单元。三个端点族在一至十、二十、五十阶形成35条闭式重放记录。所有有限计算均不替代第190.3—190.6节的任意阶证明。

```bash
PYTHONPATH=src python3 -u src/typeb/transport/rubey_stump_statistic_partner_obstruction.py --verify
python3 测试/只读RubeyStump统计量障碍验证.py
python3 -O 测试/只读RubeyStump统计量障碍验证.py
PYTHONPATH=src python3 -u 测试/test_rubey_stump_statistic_partner_obstruction.py
```

## 190.8 证据边界与停止裁决

本轮新增的是三个任意阶排除层次：零面积端点排除固定秩与 nesting／NN crossing；一阶纤维进一步排除固定秩；满面积和近满面积的显式弧结构给出闭式证书。它们只覆盖源文固定统计量，不声称完整 RS 配置上没有其他可用函数，也不排除非线性或未来独立机制。

本轮未读取保存目标，未调用求解器，未调用或修复所印 \(g\)，未扫描权重、补量、秩修正或端点补丁。没有构造自然 area partner、实际个体第二指数、任意阶实际保存目标或完整目标分解，原问题仍未解决。

不覆盖第175—183轮正式见证，不上传 GitHub，不集中执行全仓测试。第185轮仍是既定打包点，本轮不打包，也不自动开始第185轮。

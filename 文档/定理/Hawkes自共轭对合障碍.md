# 第192节：Hawkes 部分 area–dinv 对合的自共轭限制障碍

## 192.1 本轮问题、文献输入与裁决

第185轮排除了固定跨类型 zeta 运输的原始面积和余面积读数。本轮只裁决一个新问题：Graham Hawkes 的经典部分 area–dinv 对合，能否通过既有 Type B 中心闭包接口直接限制为自共轭 Dyck 路径上的同类对合，并进一步提供跨阶第二指数机制。

文献输入为 Hawkes 的 *An involution on Dyck paths in the region \(\defc\le\min(\area,\dinv)\) that interchanges area and dinv*，[arXiv:2609.21403v4](https://arxiv.org/abs/2609.21403)。后续完整对合论文 *A combinatorial proof of area and dinv symmetry on Dyck paths*（[arXiv:2611.40274](https://arxiv.org/abs/2611.40274)）仍属普通 Dyck 路径／Type A 背景；它不被冒充为本节已经重实现的输入，也不消除下述固定 Type B 中心闭包接口障碍。对半长 \(m\) 的经典 Dyck 面积向量 \(a=(a_1,\ldots,a_m)\)，记
\[
A(a)=\sum_i a_i,\qquad
J(a)=\#\{i<j:a_i-a_j\in\{0,1\}\},\qquad
M=\binom m2,
\]
以及
\[
\defc_H(a)=M-A(a)-J(a).
\]
Hawkes 在 \(\defc_H\le\min(A,J)\) 的区域构造对合 \(\mathcal I\)，交换 \(A,J\) 并保持 deficit。特别地，所有 deficit 零路径均属于定义域。本轮只使用这一已发表的数值运输定理，不重实现 dual Dyck insertion，也不把复现文献构造登记为新 partner。

结论是否定的：对每个 \(n\ge2\)，\(\mathcal I\) 都不能保持现有 Type B 中心闭包所构成的自共轭轨迹。障碍由一条 deficit 零的显式路径、自共轭面积一路径的唯一性和一次 dinv 配对计数共同给出。它不排除对 Hawkes 输出另造折叠、投影或修改后的对合。

## 192.2 中心闭包与 Hawkes 坐标的精确接口

对 Type B 移位 ballot 路径 \(D\in\mathcal E_n\)，令 \(\rho\) 反序并交换 N／E，既有中心闭包为
\[
\Sigma(D)=D\rho(D).
\]
它是半长 \(2n\) 的 Type A Dyck 路径。令 \(a\) 为其 Type A 面积向量，并写
\[
M_n=\binom{2n}{2}=n(2n-1),\qquad A=\sum a_i,\qquad J=\operatorname{dinv}(a).
\]
既有严格图坐标满足
\[
\gamma(D)=\operatorname{double}(\mu(D)),\qquad
\operatorname{area}_B(D)=n^2-|\mu(D)|.
\]
中心闭包上的 \(\gamma\) 自共轭；由 Dyck 图定义及 doubled strict diagram 的大小公式，
\[
|\gamma|=M_n-A,\qquad
|\gamma|=2|\mu|-\ell(\mu).
\]
因此
\[
\boxed{\defc_H=M_n-A-J=|\gamma|-J}
\]
以及
\[
\boxed{A=2\operatorname{area}_B(D)+\ell(\mu(D))-n.}
\]
最后一个恒等式说明 Type A 面积不是 Type B 面积的换名：它还包含严格图长度。若只比较普通图大小而忘记 doubled 图的对角长度变化，就会重演第177节 successor 审计已经排除的坐标混淆。

## 192.3 近满路径的 deficit 零强制像

对每个 \(n\ge2\)，定义唯一近满面积路径
\[
H_n=N^{2n-1}E.
\]
其中心闭包和面积向量分别为
\[
\Sigma(H_n)=N^{2n-1}ENE^{2n-1},
\]
\[
a(H_n)=(0,1,\ldots,2n-2,2n-2).
\]
所以
\[
\gamma(H_n)=(1),\qquad \operatorname{area}_B(H_n)=n^2-1,
\]
并且
\[
A(H_n)=\frac{(2n-2)(2n-1)}2+(2n-2)=M_n-1.
\]
在前 \(2n-1\) 个严格递增分量之间没有 dinv 对；唯一贡献来自末两个相同的 \(2n-2\)，故 \(J(H_n)=1\)。于是
\[
\boxed{(A,J,\defc_H)(H_n)=(M_n-1,1,0).}
\]
它属于 Hawkes 对合的定义域。任何交换 \(A,J\) 的映射若把像仍放在同一半长的 Dyck 路径中，都被迫给出
\[
\boxed{(A',J',\defc_H')=(1,M_n-1,0).}
\]
这里没有选择像的自由度，也没有读取保存目标。

## 192.4 自共轭面积一路径的唯一性

Type A 面积一等价于
\[
|\gamma|=M_n-1.
\]
所以相应 Dyck 图是最大楼梯
\[
\Delta_n=(2n-1,2n-2,\ldots,1)
\]
删除一格所得。删除后仍为分拆迫使该格是楼梯的角格；删除后仍自共轭迫使这个角格位于对角线上。楼梯只有一个对角角格，即零基坐标 \((n-1,n-1)\)。因此自共轭面积一 Dyck 图唯一，记为 \(\Delta_n^*\)。

定义
\[
B_n=(NE)^{n-1}NN.
\]
其中心闭包面积向量仅在零基指标 \(n\) 处为1，其余均为0：
\[
a(B_n)=(0^n,1,0^{n-1}).
\]
故 \(A(B_n)=1\)，且其 Dyck 图恰为 \(\Delta_n^*\)。所以唯一自共轭面积一路径就是 \(\Sigma(B_n)\)。

现在计算 dinv。所有零—零对贡献
\[
\binom{2n-1}{2}.
\]
位于唯一的1之前的零与该1的差为 \(-1\)，不贡献；位于其后的 \(n-1\) 个零各与前面的1形成差1，贡献 \(n-1\)。因此
\[
\boxed{
J(B_n)=\binom{2n-1}{2}+n-1
=2n(n-1)=M_n-n.}
\]
进而
\[
\boxed{\defc_H(B_n)=M_n-1-(M_n-n)=n-1.}
\]
同时 \(\operatorname{area}_B(B_n)=1\)，这些公式与第192.2节的面积运输恒等式一致。

## 192.5 任意阶直接限制排除

**定理192.1（Hawkes 对合不保持 Type B 中心闭包轨迹）。** 对每个 \(n\ge2\)，
\[
\boxed{\mathcal I(\Sigma(H_n))\notin\Sigma(\mathcal E_n).}
\]
更强地，经典 deficit 零区域上的任何 area–dinv 交换映射，都不能在不改变像的情况下直接限制为自共轭中心闭包轨迹上的同类交换映射。

**证明。** 反设 \(\mathcal I(\Sigma(H_n))\) 是某个 Type B 路径的中心闭包。第192.3节迫使它具有面积1、dinv \(M_n-1\) 和 deficit 0；第192.4节则迫使它等于唯一的 \(\Sigma(B_n)\)，但后者实际具有 dinv \(M_n-n\) 和 deficit \(n-1\)。对每个 \(n\ge2\)，
\[
M_n-n\ne M_n-1,\qquad n-1\ne0,
\]
矛盾。相同论证只使用 deficit 零上的数值交换，因此适用于任何同型直接限制。证毕。

最简二阶见证为：\(M_2=6\)，
\[
\Sigma(H_2)=NNNENEEE,\qquad (A,J,\defc_H)=(5,1,0),
\]
故对合要求像为 \((1,5,0)\)；但唯一自共轭面积一路径为
\[
\Sigma(B_2)=NENNEENE,\qquad (A,J,\defc_H)=(1,4,1).
\]
这个例子只是任意阶证明的最低阶显影，结论并不来自二阶穷举。

障碍的本质是：自共轭条件把面积一像压缩成唯一的楼梯删对角路径，而 Hawkes 的 deficit 零运输要求一个具有不同 dinv、不同 deficit 的对象。因此不能用“对合尚未换名”或“端点尚未修补”解释失败。

## 192.6 rational 部分的真实范围

同一论文第6.1节讨论 coprime \(r,s\) 的 rational Dyck 路径及 rational deficit。其定理是固定 deficit \(d\) 时，面积计数 \(N_{r/s,d}(a)\) 在中间区间
\[
d\le a\le M_{r/s}-2d
\]
内与 \(a\) 无关。该证明使用 Ma–Mellit、GORS 的 \(\mathfrak{sl}_2\) 作用和权对称背景。

这不是 rational area–dinv 对合，也没有给出逐路径的第二指数。因此不能由摘要中的“rational analogs”推断存在可运输的 Type B partner。本轮既不虚构这种接口，也不把上述有限范围的计数平坦性扩大为所有 rational 或 Type B 接口的不存在定理。

## 192.7 有限实现复核、独立端与正式见证

- 主端：`src/typeb/transport/hawkes_self_conjugate_obstruction.py`；
- 独立端：`测试/只读Hawkes自共轭障碍验证.py`；
- 专项：`测试/test_hawkes_self_conjugate_obstruction.py`；
- 唯一正式见证：`见证/运输/hawkes-self-conjugate-obstruction.json`，19376字节，SHA-256 为 `d52d0133943aeccbe2cd6bfedd9a66acedd4793fdf3ac8d192167f9282308f41`。

主端复用既有路径、中心闭包、Dyck 图和 doubled strict-diagram 接口。独立端只使用标准库，不导入 `typeb`，不读写文件；它用位置子集与prefix条件独立枚举路径，独立重建中心闭包、Type A 面积向量、Dyck 图、共轭、严格上图、doubling、原面积、dinv 和 deficit。主端、独立端普通模式及 `python3 -O` 输出逐字节一致；主端拒绝优化模式和覆盖既有见证。

有限证书包括：

1. Type B 一至六阶分别穷尽2、6、20、70、252、924条路径，共1274条；每条中心闭包均互异、自共轭，并满足面积运输恒等式。
2. 普通 Type A Dyck 路径在半长2、4、6、8的全集分别为2、14、132、1430条，共1578条；其中自共轭路径分别为2、6、20、70条，共98条。每阶自共轭面积一路径均唯一且就是 \(\Sigma(B_n)\)。
3. \(H_n,B_n\) 在二至十、二十、五十阶共形成22条闭式重放记录。

首次主端运行只暴露一个汇总常量笔误：自共轭路径总数曾误写为280，逐阶数据立即给出正确总数 \(2+6+20+70=98\)。修正后所有前置检查和完整构建通过；数学公式与结论没有改变。有限计算只校准实现，任意阶结论来自第192.2—192.5节的证明。

```bash
PYTHONPATH=src python3 -u src/typeb/transport/hawkes_self_conjugate_obstruction.py --verify
python3 测试/只读Hawkes自共轭障碍验证.py
python3 -O 测试/只读Hawkes自共轭障碍验证.py
PYTHONPATH=src python3 -u 测试/test_hawkes_self_conjugate_obstruction.py
```

## 192.8 证据边界与停止裁决

本轮只排除现有“中心闭包／自共轭 Dyck 路径／doubled strict diagram”接口上的直接 Hawkes 限制，以及同一 deficit 零轨迹上的同型 area–dinv 交换。结论不覆盖对 Hawkes 输出另造的新折叠或投影、修改后的对合、其他嵌入、所有非线性接口或未来独立构造。Hawkes 的插入算法没有被重实现，rational 部分也没有被虚构为对合。

本轮未读取保存目标、未调用求解器、未扫描权重或端点补丁，未构造自然 area partner、实际个体第二指数、任意阶实际保存目标或完整目标分解，原问题仍未解决。不覆盖旧正式见证，不上传 GitHub，不集中执行全仓测试，不制作更新包，也不自动开始第187轮。

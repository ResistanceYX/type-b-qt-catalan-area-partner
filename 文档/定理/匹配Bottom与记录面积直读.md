# 102. 匹配 Bottom 与记录面积直读

> 第 96 轮正式正文。本节把 excedance 记录经 RSK 到匹配弧的信息传递压缩为 bottom 集的排序配对。匹配一旦给定，面积与轴数不再需要逆 RSK、逆 Exc、弧长或完整排列重建。AST 及其 bottom 表征是已发表结果的复现；新增内容是 bottom—记录—截断三角和的直读运输及其系统验证，不是自然 area partner。全部构造不读取保存目标。

## 102.1 第二行不是 excedance 清单

设 \(\pi\in S_N(321)\)，\((P,Q)=\operatorname{RSK}(\pi)\)，并沿用第100节的
\[
D_\pi=\widehat{\operatorname{RSK}}(\pi),\qquad
M_\pi=\operatorname{Match}(D_\pi).
\tag{102.1}
\]
RSK 的第二行只记录被 bump 的 excedance 值及相应弱亏点位置，并不逐个列出全部 excedance。比如
\[
\pi=2341
\]
有三个 excedance
\[
(1,2),(2,3),(3,4),
\]
但
\[
P_2=[2],\qquad Q_2=[4].
\tag{102.2}
\]
因此“excedance 弧一一变成 RSK 第二行所标的弧”不成立。要绕过逆运算，不能使用这个错误的一一对应，而应使用匹配弧的 bottom。

对一条弧 \(e=\{a,b\}\)，约定 \(a<b\)，定义其 bottom 为
\[
\operatorname{bot}(e)=
\begin{cases}
b,&a+b\le 2N+1,\\
a,&a+b>2N+1.
\end{cases}
\tag{102.3}
\]
令
\[
B(M_\pi)=\{\operatorname{bot}(e):e\in M_\pi\}.
\tag{102.4}
\]

**外部引理 102.1（已发表的 bottom 表征）。** 对上述 RSK 匹配，左半 bottom 恰为全部 excedance 值；右半 bottom 经 \(b\mapsto2N+1-b\) 反射后，恰为全部弱亏点位置。这里弱亏点包括固定点和严格亏点。

这是 Adenbaum–Elizalde 关于 AST＝Match\(\circ\widehat{\mathrm{RSK}}\circ\mathrm{Exc}^{-1}\) 的配套引理，不是本项目首创。其要点是：左半向下步对应 \(P\) 第二行，即被 bump 的 excedance 值；未被 bump 的 excedance 值对应右跨弧的左端点。对 \(\pi^{-1}\) 使用同一论证，便得到右半的弱亏点位置。两组顶点都恰是式(102.3)意义下的 bottom。

## 102.2 Bottom 集的排序配对

把 bottom 集写成
\[
F=B(M_\pi)\cap\{1,\ldots,N\},
\qquad
D=\{2N+1-b:b\in B(M_\pi),\ b>N\}.
\tag{102.5}
\]
将 \(F\) 递增排列为 \(f_1<\cdots<f_m\)，将 \(D\) 递增排列，并令
\[
I=\{1,\ldots,N\}\setminus D,
\qquad I:\ i_1<\cdots<i_m.
\tag{102.6}
\]

**定理 102.2（bottom 直读 excedance）。** 全部 excedance 恰为
\[
\boxed{(i_1,f_1),\ldots,(i_m,f_m)}.
\tag{102.7}
\]
因而只由 \(B(M_\pi)\) 就能恢复第101节的 excedance 记录，无需逆 RSK、逆 Exc 或先恢复完整排列。

证明：外部引理102.1说明 \(D\) 是非 excedance 位置集，所以 \(I\) 是 excedance 位置集，而 \(F\) 是 excedance 值集。321-避免排列的 excedance 值随位置严格递增：若 \(i<j\) 是两个 excedance 位置且 \(\pi(i)>\pi(j)\)，则 \(\pi(i)>\pi(j)>j\)。前 \(j\) 个位置已有两个值大于 \(j\)，故至少两个不超过 \(j\) 的值出现在位置 \(j\) 后；任取这样的 \(k>j\)，就有
\[
i<j<k,\qquad \pi(i)>\pi(j)>j\ge\pi(k),
\]
构成321，矛盾。因此第 \(j\) 个 excedance 位置必须与第 \(j\) 个 excedance 值配对，即得式(102.7)。证毕。

这也解释了式(102.2)的例子。其匹配 bottom 集为
\[
B=\{2,3,4,5\},\qquad F=\{2,3,4\},\qquad D=\{4\},
\]
故 \(I=\{1,2,3\}\)，排序配对立即恢复三个 excedance；第二行中的单个 bump 对并没有承担这个清单功能。

## 102.3 Type A 记录面积与截断三角和

由式(102.7)定义
\[
V_k=\max\{0,f_j:i_j\le k\},
\tag{102.8}
\]
并令 \(i_{m+1}=N+1\)，
\[
\delta_j=f_j-i_j,\qquad
g_j=i_{j+1}-i_j,\qquad
\ell_j=\min(\delta_j,g_j).
\tag{102.9}
\]
第101节定理101.2与式(101.6)直接给出下述任意阶公式。

**定理 102.3（bottom 面积直读）。**
\[
\boxed{
\operatorname{area}_A(\langle\operatorname{Exc}(\pi)\rangle)
=\sum_{k=1}^{N}\max(0,V_k-k)
=\sum_{j=1}^{m}\frac{\ell_j(2\delta_j-\ell_j+1)}2.
}
\tag{102.10}
\]
式中全部输入都来自式(102.5)—(102.6)的 bottom 集。匹配弧长、嵌套深度、逆 RSK 插入过程和完整排列均不参与计算。

证明：式(102.7)保证式(102.8)就是第101节的 excedance 记录。于是第一等号是式(100.17)与式(101.3)，第二等号是式(101.6)。证毕。

因此，第96轮寻找的结构不是“每条 excedance 对应一条匹配弧”，而是“所有匹配弧先压缩为一个 bottom 顶点集，再由两个有序列表的配对恢复 excedance”。这是信息组织方式的改变，不是新面积定义。

## 102.4 Type B 面积和轴数

现在取 \(N=2n\)，并令 \(M_D=\operatorname{AST}_B(D)\) 是 \(4n\) 个顶点上的半转对称非交叉匹配。对其 bottom 集使用式(102.5)—(102.8)，得到 \(V_1,\ldots,V_{2n}\)。

**定理 102.4（Type B bottom—记录运输）。**
\[
\boxed{
\operatorname{area}(D)=
\sum_{a=1}^{n}
\min\!\left(2n-2a+1,\max(0,V_a-a)\right)
}
\tag{102.11}
\]
以及
\[
\boxed{
k(D)=\#\{1\le a\le n:V_a+a\ge2n+1\}.
}
\tag{102.12}
\]
并继续满足
\[
\operatorname{area}_A(J_D)=2\operatorname{area}(D)-k(D).
\tag{102.13}
\]

证明：第94轮的正向构造给出 \(M_D=M_{\pi_D}\)。由定理102.2，式(102.8)与 \(\pi_D\) 的 excedance 记录完全一致；代入第101节式(101.7)—(101.9)即可。证毕。

从平衡字 \(w=\mathfrak b(D)\) 出发时，先对完整循环字 \(ww\) 枚举所有合法 Dyck 右旋，堆栈匹配后旋回原坐标。第100节已经证明：合法 Dyck 切点不必唯一，但所有合法切点恢复同一个圆周匹配。随后只执行
\[
\boxed{
w\longmapsto M\longmapsto B(M)
\longmapsto (i_j,f_j)_{j=1}^{m}
\longmapsto (V_k)_{k=1}^{2n}
\longmapsto \operatorname{area}(D).
}
\tag{102.14}
\]
该路线不调用逆 RSK 或逆 Exc。

## 102.5 二阶完整直读示例

下表的 \(F,D\) 由式(102.5)给出，面积与轴数由式(102.11)—(102.12)给出：

\[
\begin{array}{c|c|c|c|c|c|c}
D&w&B(M_D)&F&D_{\rm weak}&\operatorname{area}&k\\ \hline
NNNN&0110&\{4,5,6,7\}&\{4\}&\{2,3,4\}&4&2\\
NNNE&1100&\{3,4,5,6\}&\{3,4\}&\{3,4\}&3&1\\
NNEN&1001&\{2,3,4,5\}&\{2,3,4\}&\{4\}&2&1\\
NNEE&1010&\{2,4,5,7\}&\{2,4\}&\{2,4\}&1&0\\
NENN&0101&\{3,5,6,8\}&\{3\}&\{1,3,4\}&1&1\\
NENE&0011&\{5,6,7,8\}&\varnothing&\{1,2,3,4\}&0&0
\end{array}
\tag{102.15}
\]
例如 \(NNNE\) 的 \(I=\{1,2\}\)，所以 excedance 为 \((1,3),(2,4)\)，截断三角和为 \(2+3=5\)。Type B 面积为3、轴数为1，确有 \(5=2\cdot3-1\)。

## 102.6 证据范围与停止边界

正式见证检查一至七阶4706条 Type B 路径及同等数量的平衡字，逐一比较正逆匹配、bottom—excedance 配对、Type B 面积、轴数和 Type A 恒等式；另检查全部 \(N\le7\) 的625个321-避免排列。二阶完整记录和 \(\pi=2341\) 的第二行反例单独保存。有限回归只核验上述任意阶证明，不替代证明。

本轮得到的是更短的**精确坐标运输**，边界如下。

1. 匹配给定后，式(102.10)—(102.14)不需要逆 RSK、逆 Exc、弧长或完整排列；从原始路径出发仍需要正向 AST\(_B\)。
2. bottom 表征和 AST\(_B\) 是已发表结构；本项目只新增直读公式、实现、证明衔接和验证，不宣称首创 bottom 引理。
3. 新公式重新得到原面积，没有定义第二统计量，也没有给出目标联合分布、链分解或自然 partner。
4. 式(102.2)只否定“第二行逐个列出 excedance”的 naive 对应；它不说第二行信息不足，也不否定整体 RSK 双射。
5. 本轮没有解决纯钩、第五层联合锐利性、一般 \(B_r^+\)、C002 或原问题；不继续把 bottom 公式机械改写成近义统计量。
6. 打包与集中全仓验收仍暂定第100轮；本轮只做聚焦验收，不自动开始第97轮。

# 100. AST\(_B\) 旋转等变与面积运输

> 第 94 轮正式正文。本节首先复现已发表的 Armstrong–Stump–Thomas Type B 双射；复现本身不记为本项目首创。随后给出循环开端平衡字编码、主带规范化以及精确的前缀最大值面积公式。所有构造均不读取保存的 \(q,t\) 目标系数。面积公式只是新坐标中的运输，不是自然 area partner，也没有解决完整目标分解。

## 100.1 中心提升、Exc 逆与特殊排列

令 \(T_n\) 仍表示 Type B 正根 poset，\(I=I(D)\) 为路径 \(D\in\mathcal E_n\) 的面积理想。中心提升为
\[
J=I\cup\theta(I),
\qquad
\theta(i,j)=(2n-1-j,2n-1-i).
\tag{100.1}
\]
已有第 41 轮定理说明 \(J\) 是 \(A_{2n-1}\) 中中心对称的根理想，并且
\[
J\cap T_n=I,\qquad |J|=2\operatorname{area}(D)-k(D),
\tag{100.2}
\]
其中 \(k(D)=\#N(D)-n\) 是轴格数。

先取 **提升后理想** \(J\) 的最大元，再写成一基包含区间，得到反链
\[
A=\max J\subseteq A(A_{2n-1}).
\tag{100.3}
\]
顺序不能颠倒：若先取 \(I\) 的最大元再补镜像，镜像可能覆盖原最大元，所得集合不必是反链。

对一般 \(N\)，321-避免排列的 Exc 双射为
\[
\operatorname{Exc}(\pi)
=\{[i,\pi(i)-1]:\pi(i)>i\}.
\tag{100.4}
\]
其逆把每个 \([i,j]\in A\) 变为 excedance \(\pi(i)=j+1\)；剩余位置和剩余值分别递增配对。321-避免性保证这是合法排列，且 excedance 的位置和值唯一确定它。

对 (100.3) 应用上述逆变得到 \(\pi_D\in S_{2n}(321)\)。垂直反射在排列上对应次对角线反射，因此
\[
\boxed{\pi_D=(\pi_D^{rc})^{-1}},
\qquad
\pi^{rc}(i)=2n+1-\pi(2n+1-i).
\tag{100.5}
\]
这正是 Adenbaum 的 Type B 特殊排列子集。这里的 \(\pi_D\) 是由理想完整恢复的目标无关坐标，不是从目标系数反推的参数。

## 100.2 RSK 实现与已发表等变性

设普通 RSK 给出 \(\operatorname{RSK}(\pi)=(P,Q)\)。定义 Dyck 字 \(\widehat{\operatorname{RSK}}(\pi)\)：第 \(i\) 步为 N 当且仅当 \(i\) 在 \(P\) 的第一行；第 \(2n+1-i\) 步为 E 当且仅当 \(i\) 在 \(Q\) 的第一行。再用普通堆栈规则把 N／E 看作左右括号，得到非交叉匹配 \(\operatorname{Match}\)。

Adenbaum《Rowmotion on 321-avoiding permutations》定理 5.2 给出
\[
\operatorname{AST}
=\operatorname{Match}\circ\widehat{\operatorname{RSK}}\circ\operatorname{Exc}^{-1},
\tag{100.6}
\]
定理 5.6 及 Type B 讨论给出限制双射
\[
\operatorname{AST}_B:\mathcal E_n\longrightarrow N_{2n}^{S},
\qquad
D\longmapsto \operatorname{Match}(\widehat{\operatorname{RSK}}(\pi_D)).
\tag{100.7}
\]
这里 \(N_{2n}^{S}\) 是 \(4n\) 个圆周点上的半转对称非交叉完美匹配。已发表等变性为
\[
\boxed{\operatorname{AST}_B\circ\rho
=\operatorname{Rot}\circ\operatorname{AST}_B},
\tag{100.8}
\]
其中 Rot 把每个顶点加一，模 \(4n\)。本节把这条文献构造落实为确定性的代码和独立测试，不把 (100.7)—(100.8) 登记为本项目首次发现。

## 100.3 无直径引理与平衡字旋转坐标

对 \(M\in N_{2n}^{S}\)，令 \(p_M(i)\) 为顶点 \(i\) 的匹配伙伴。定义循环开端字 \(C(M)\in\{0,1\}^{4n}\)：
\[
C(M)_i=1
\quad\Longleftrightarrow\quad
0<\bigl(p_M(i)-i\bigr)\pmod{4n}<2n.
\tag{100.9}
\]
也就是说，从 \(i\) 顺时针走到其伙伴的距离小于半周时，称 \(i\) 为该弧的开端。

**无直径引理。** 半转对称非交叉匹配不含连接 \(i\) 与 \(i+2n\) 的直径。否则该直径在半转下固定，其两侧各有 \(2n-1\) 个顶点。其他弧不能跨越直径，故两侧只能分别内部配对，但奇数个顶点不能完美配对，矛盾。

所以每条弧恰有一个开端。半转不固定任何弧，并把 \(2n\) 条弧配成 \(n\) 对；每对的两个开端恰有一个落在前 \(2n\) 个顶点中。结合半转对称性可得
\[
C(M)=ww,\qquad w\in\{0,1\}^{2n},\qquad \#_1(w)=n.
\tag{100.10}
\]
反之，给定平衡字 \(w\)，循环引理保证全字 \(ww\) 至少有一个 Dyck 旋转；这里**不主张 Dyck 旋转唯一**。固定任一这样的旋转，用堆栈规则匹配后再旋转回去。切点位于重复字前缀高度的最小值；若某条堆栈弧跨过半周，同相位点会在弧内产生更低高度，矛盾。因此每条弧都按短向定向，所得匹配的循环开端字恰为 \(ww\)。删去 Dyck 字中相邻的 \(10\) 并对弧数归纳，可知不同合法切点恢复同一圆周匹配，故逆映射良定义，\(M\mapsto w\) 是双射。

定义
\[
\mathfrak b(D)=w(\operatorname{AST}_B(D)).
\tag{100.11}
\]
Rot 把顶点 \(i\) 送到 \(i+1\)，故循环开端字右移一位。于是得到本节的全局交换图
\[
\boxed{\mathfrak b:\mathcal E_n\xrightarrow{\sim}
\{w\in\{0,1\}^{2n}:\#_1(w)=n\}},
\qquad
\mathfrak b(\rho(D))=R(\mathfrak b(D)),
\tag{100.12}
\]
其中 \(R(w_1\cdots w_{2n})=w_{2n}w_1\cdots w_{2n-1}\)。若需要 N／E 字母，只需把 1 换成 N、0 换成 E。

这与第 94 轮探索中的 \(\zeta^{-1}\rho\zeta\) 不是同一个未证明粘合：这里每一步都有合法定义域，(100.7) 是已发表双射，(100.10)—(100.12) 由无直径引理和圆周方向直接证明。

## 100.4 主带轨道的规范化

零面积路径 \(Z_n=(NE)^n\) 对应空理想，故 \(\pi_{Z_n}=\operatorname{id}\)。其 RSK 两个表都只有第一行，Dyck 字为 \(N^{2n}E^{2n}\)，匹配为嵌套弧 \(\{i,4n+1-i\}\)。由 (100.9) 直接得到
\[
\mathfrak b(Z_n)=0^n1^n.
\tag{100.13}
\]
第 42 轮主带公式给出 \(\rho^{2n}(Z_n)=Z_n\)，所以 (100.12) 立即规范化整个主带：
\[
\boxed{\mathfrak b(\rho^r(Z_n))=R^r(0^n1^n)},
\qquad 0\le r<2n.
\tag{100.14}
\]
满路径是 \(F_n=\rho^{2n-1}(Z_n)=N^{2n}\)，因此
\[
\boxed{\mathfrak b(F_n)=0^{n-1}1^n0}.
\tag{100.15}
\]
注意 \(1^n0^n\) 对应的是主带倒数第二项，不是满路径。这个规范化只固定旋转坐标，不声称主带面积已经化为普通 major index。

## 100.5 Type A 的前缀最大值面积公式

先固定任意 \(\pi\in S_N(321)\)，令
\[
M_k(\pi)=\max\{0,\pi(1),\ldots,\pi(k)\}.
\tag{100.16}
\]
由 \(\operatorname{Exc}(\pi)\) 生成的根理想包含区间 \([a,b]\)，当且仅当存在 excedance 位置 \(i\le a\) 使 \(b\le\pi(i)-1\)。后者等价于 \(b\le M_a(\pi)-1\)。对每个固定起点 \(a\)，终点 \(b\) 从 \(a\) 扫描到 \(M_a-1\)，故
\[
\boxed{
\operatorname{area}_A(\langle\operatorname{Exc}(\pi)\rangle)
=\sum_{k=1}^{N}\max(0,M_k(\pi)-k).
}
\tag{100.17}
\]
末项恒为零，也可只加到 \(N-1\)。部分重叠的 excedance 弧不需要包含排斥，因为前缀最大值已经自动取并集。

这也解释了为什么若干“inversion 加固定点／excedance 数”的候选会在低阶偶然成立而在嵌套或部分重叠弧处失败：精确信息是全部前缀记录最大值，而不是几个全局计数。

## 100.6 Type B 面积的精确运输

回到 \(\pi=\pi_D\)。在基本域 \(T_n\) 中，以一基区间书写，固定起点 \(a\in\{1,\ldots,n\}\) 的格为
\[
[a,b],\qquad a\le b\le2n-a.
\tag{100.18}
\]
它属于原理想 \(I\)，当且仅当它属于提升理想 \(J\)，即 \(b\le M_a(\pi)-1\)。因此该行的格数为
\[
\max\bigl(0,\min(2n-a,M_a-1)-a+1\bigr)
=\max\bigl(0,\min(2n-2a+1,M_a-a)\bigr).
\]
逐行求和得到
\[
\boxed{
\operatorname{area}(D)=
\sum_{a=1}^{n}
\max\!\left(0,\min\{2n-2a+1,M_a(\pi_D)-a\}\right).
}
\tag{100.19}
\]
同一扫描还给出轴格公式
\[
\boxed{
k(D)=\#\{1\le a\le n:M_a(\pi_D)+a\ge2n+1\}.
}
\tag{100.20}
\]
由 (100.17)、(100.19)、(100.20) 可直接验证既有恒等式
\[
\operatorname{area}_A(J)=2\operatorname{area}(D)-k(D).
\tag{100.21}
\]
公式 (100.19) 对任意 \(n\) 成立，且只用 \(\pi_D\) 的前半段前缀最大值。它不是把面积猜成 inversion、Dyck 面积或匹配弧长；这些简单候选在二阶已经不同。

## 100.7 二阶完整记录

下表列出全部六条路径。平衡字采用 0／1，排列采用一行记号。
\[
\begin{array}{c|c|c|c|c}
D&\pi_D&\mathfrak b(D)&\operatorname{area}(D)&\text{主带轨道}\\ \hline
\texttt{NNNN}&4123&0110&4&r=3\\
\texttt{NNNE}&3412&1100&3&r=2\\
\texttt{NNEN}&2341&1001&2&r=1\\
\texttt{NNEE}&2143&1010&1&\text{二周期}\\
\texttt{NENN}&1324&0101&1&\text{二周期}\\
\texttt{NENE}&1234&0011&0&r=0
\end{array}
\tag{100.22}
\]
例如 \(D=\texttt{NNEN}\) 时，\(\pi_D=2341\)，前两个前缀最大值为 \(M_1=2,M_2=3\)，(100.19) 给出
\[
\min(3,2-1)+\min(1,3-2)=1+1=2.
\]
其余五行同样直接扫描，不需要读取目标。

## 100.8 证据范围与后续关口

正式见证独立检查一至七阶共 4706 条路径的 RSK 像、半转对称性、平衡字全集、匹配旋转、rowmotion 右旋交换图、(100.19)—(100.21)，并检查主带规范化。另对全部 \(N\le7\) 的 625 个 321-避免排列逐一比较 (100.17) 与直接区间生成。有限回归不替代上述任意阶证明。

本轮结论的边界如下。

1. AST\(_B\) 及其等变性是已发表结果的复现；循环开端编码和面积运输不提高其首创地位。
2. (100.19) 是精确坐标运输，不是目标 partner；它尚未变成平衡字上的简洁自然统计量，也未推出任何 \(q,t\) 联合分布。
3. 等变性只识别轨道结构，不能代替目标系数、链分解或对称性证明。
4. 本轮没有新增正式链，没有改变冻结模型，没有解决纯钩 \((1^5)\)、第五层七链联合锐利性、一般 \(B_5^+\)、一般 \(B_r^+\)、C002 或原问题。
5. 打包与集中全仓验收仍留到暂定第 100 轮；本轮只做聚焦验收，不自动开始第 95 轮。

文献入口：Armstrong–Stump–Thomas, arXiv:1101.1277；Adenbaum, arXiv:2212.11347；Striker–Williams, arXiv:1108.1172。仓库只保留书目信息与独立实现，不保存第三方论文 PDF 或全文。

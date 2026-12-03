# 第103节　Rowvacuation二面体面积复合障碍

## 103.1　对象、文献输入与本轮问题

记 \(\mathcal E_n\) 为全部Type B路径，\(R\) 为根理想上的rowmotion，\(V\) 为根poset反链上的rowvacuation。本节研究
\[
s_\Phi(D)=\operatorname{area}(\Phi(D)),\qquad
\Phi\in\langle R,V\rangle .
\tag{103.1}
\]
这仍是面积复合路线，不是本轮最初寻找的非面积全局坐标。研究它的原因是：rowvacuation提供独立于字对称和AST\(_B\)旋转的poset结构，必须先判断它是否越过了第95轮的端点障碍。结论是没有越过；本节给出完整的任意阶排除，然后停止这条路线。

以下输入均为已发表结果的复现，不登记为本项目首创：

1. \(V\) 是对合，并满足二面体关系
   \[
   V^2=1,\qquad VR=R^{-1}V.
   \tag{103.2}
   \]
   特别注意：这里是反交换关系，不是 \(VR=RV\)。
2. 在 \(A_{N-1}\) 根poset中，把根写成项目所用的闭区间 \([i,j]\)，其中 \(1\le i\le j\le N-1\)；它对应文献中的 \([i,j+1]\)。若反链 \(A\) 的起点集为 \(I\)、终点集为 \(J\)，则 \(V(A)\) 由排序后的补集配对：
   \[
   I'=[N-1]\setminus J,\qquad J'=[N-1]\setminus I.
   \tag{103.3}
   \]
3. \(V\) 与poset自同构交换，故保持 \(A_{2n-1}\) 的中心对称反链。中心反射在本坐标中为
   \[
   \eta(i,j)=(2n-j,2n-i).
   \tag{103.4}
   \]
   若固定点数为 \(f\)，折叠后的反链大小为
   \[
   \kappa(A)=\frac{|A|+f}{2}.
   \tag{103.5}
   \]
   Type B/C的rowvacuation满足已发表的Narayana对称
   \[
   \kappa(A)+\kappa(V(A))=n.
   \tag{103.6}
   \]
   这个等式关于反链大小，不关于面积理想的大小，更不直接给出目标 \(q,t\)-Catalan partner。

文献依据为Defant–Hopkins的Proposition 2.6、Theorem 2.7及其Type B/C折叠说明；Type A公式源于Hopkins–Joseph。文末列出完整出处。

## 103.2　主带及面积公式

采用第42轮已经建立的主带理想
\[
I_{n,r}=\{(i,j)\in T_n:j-i\le r\},\qquad 0\le r<2n,
\]
及其对应路径 \(W_{n,r}\)。指标按 \(2n\) 取模。已有任意阶结论为
\[
R(W_{n,r})=W_{n,r+1},\qquad
\operatorname{area}(W_{n,r})=rn-\left\lfloor\frac{r^2}{4}\right\rfloor .
\tag{103.7}
\]
特别地，
\[
Z_n:=W_{n,0}=(NE)^n,\qquad
F_n:=W_{n,2n-1}=N^{2n},\qquad
H_n:=W_{n,2n-2}=N^{2n-1}E.
\tag{103.8}
\]
当 \(n\ge2\) 时，它们的面积分别为 \(0,n^2,n^2-1\)，而 \(H_n\) 是唯一的面积 \(n^2-1\) 路径。

对 \(1\le r<2n\)，主带 \(I_{n,r}\) 的最大反链是一个rank层。已发表的rank层公式
\[
V(P_i)=P_{\operatorname{rk}(P)+1-i}
\]
在 \(B_n/C_n\) 中给出 \(i\mapsto2n-1-i\)。把rank换回主带指标 \(r=i+1\)，得到
\[
V(W_{n,r})=W_{n,2n-r+1}\qquad(1\le r<2n).
\tag{103.9}
\]
空反链需单独计算。由式103.3，空反链的像是全部简单根，因此
\[
V(Z_n)=W_{n,1}.
\tag{103.10}
\]
式103.9在 \(r=1\) 时也给出 \(W_{n,2n}=W_{n,0}\)，与 \(V^2=1\) 一致。

由式103.8—103.10立即得到
\[
V(H_n)=W_{n,3},\qquad
\operatorname{area}(V(H_n))
=3n-\left\lfloor\frac94\right\rfloor=3n-2
\qquad(n\ge2).
\tag{103.11}
\]
所以单独的 \(V\) 既不是端点交换映射，也不能在 \(H_n\) 上产生1。

## 103.3　二面体群的完整端点分类

由式103.2，群中每个元素都可唯一写成下列两种形式之一（在一阶只需把重复元素合并）：
\[
R^a\quad\text{或}\quad R^aV,
\qquad 0\le a<2n.
\tag{103.12}
\]
纯旋转满足 \(R^a(Z_n)=Z_n\)，故没有一个交换零、满面积端点。

对另一陪集，式103.10给出
\[
R^aV(Z_n)=R^a(W_{n,1})=W_{n,a+1}.
\tag{103.13}
\]
要使它等于 \(F_n=W_{n,2n-1}\)，唯一可能是
\[
a=2n-2.
\tag{103.14}
\]
另一方面，式103.9给出 \(V(F_n)=W_{n,2}\)，故
\[
R^{2n-2}V(F_n)=W_{n,2n}=Z_n.
\]
因此唯一通过两个端点必要条件的群元素是
\[
\boxed{\Phi_*=R^{2n-2}V.}
\tag{103.15}
\]
但由 \(V(H_n)=W_{n,3}\) 可得
\[
\boxed{
\Phi_*(H_n)=R^{2n-2}(W_{n,3})=W_{n,1},\qquad
\operatorname{area}(\Phi_*(H_n))=n.
}
\tag{103.16}
\]
最后一个面积等式由式103.7在 \(r=1\) 处得到。

## 103.4　任意阶障碍定理

**定理103.1（rowmotion—rowvacuation二面体面积复合排除）。** 对每个 \(n\ge2\)，不存在 \(\Phi\in\langle R,V\rangle\) 使 \(s_\Phi=\operatorname{area}\circ\Phi\) 同时满足原问题所必需的三个边界值
\[
s(Z_n)=n^2,\qquad s(F_n)=0,\qquad s(H_n)=1.
\tag{103.17}
\]
更精确地说，纯旋转全部在前两个条件处失败；另一陪集中只有 \(\Phi_*\) 通过前两个条件，而它在第三个条件处给出 \(n\neq1\)。□

这里式103.17是审计时使用的必要约束，不参与 \(R,V\) 或候选群的构造。计算模块不读取保存的目标系数。

## 103.5　二阶完整核对

二阶主带为
\[
W_{2,0}=NENE,\quad W_{2,1}=NNEN,\quad
W_{2,2}=NNNE,\quad W_{2,3}=NNNN.
\]
rowvacuation给出
\[
NENE\mapsto NNEN,\qquad
NNEN\mapsto NENE,\qquad
NNNE\mapsto NNNN,\qquad
NNNN\mapsto NNNE.
\]
因此 \(V\) 本身不交换零、满端点。唯一端点交换者为 \(\Phi_*=R^2V\)，但
\[
H_2=NNNE\quad\xmapsto{\Phi_*}\quad NNEN,
\qquad \operatorname{area}(NNEN)=2\neq1.
\]
六条二阶路径的反链、折叠大小、rowvacuation像及 \(\Phi_*\) 面积均完整保存在正式见证中。

## 103.6　证据范围与停止边界

正式模块 `src/typeb/transport/rowvacuation_dihedral_obstruction.py` 和独立只读验证器核验：

- 一至七阶共4706条Type B路径；
- 4706次中心对称、rowvacuation对合、二面体关系和折叠Narayana对称检查；
- 一至四阶各98条路径的Type A与Type B独立rank-toggle交叉检查；
- 56个主带位置的作用及面积检查；
- 各阶群内不同映射共110个，并逐阶核对唯一端点幸存者及其 \(H_n\) 像；
- 二阶6条完整记录。

这些有限检查支持实现回归，不替代第103.2—103.4节的任意阶证明。

本轮得到的只是**群内面积复合的障碍定理**。它不排除：

1. 群外双射或其他非面积统计量；
2. rowvacuation轨道、反链补集或Narayana坐标上的其他全局组织原则；
3. 完整目标弦分解、自然partner或原问题的其他路线。

本轮没有构造非面积全局坐标，没有构造自然area partner，也没有解决原问题。按预定关口，不再从反链补集中机械拼接修正项。

## 文献

- Colin Defant、Sam Hopkins，*Symmetry of Narayana Numbers and Rowvacuation of Root Posets*，Forum of Mathematics, Sigma 9 (2021)，Proposition 2.6、Theorem 2.7及Type B/C折叠说明，DOI：10.1017/fms.2021.47。
- Sam Hopkins、Michael Joseph，*The birational Lalanne–Kreweras involution*，Algebraic Combinatorics 5 (2022)，Type A区间公式及rowvacuation背景。

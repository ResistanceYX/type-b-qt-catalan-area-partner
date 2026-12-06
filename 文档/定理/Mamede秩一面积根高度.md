# 第181节　Mamede 秩一单根纤维的 Stump 面积与根高度

## 181.1　固定问题与范围

第175轮只研究一个问题：Mamede 的 NN—NC 双射在单根反链纤维上，Stump 面积如何按三类反射与根高度给出任意阶闭式，以及面积沿完整根序覆盖如何变化。

结论分为两部分。首先，全部单根反链被逐根固定，其像恰为全部秩一 NC 反射。其次，三类根的面积由根高度统一控制，且面积沿 Mamede 根序的每条覆盖严格增加，增量恰为1或2。

这只是秩一面积运输定理。秩一纤维只有 \(n^2\) 个元素，不是完整 NC 集，更不是原路径集合；本节没有构造自然 area partner，也不识别实际个体第二指数。

## 181.2　文献接口与根系约定

以下属于**明确文献复现**：

1. Ricardo Mamede，*A bijection between noncrossing and nonnesting partitions of types A and B*，FPSAC 2009，DMTCS Proceedings AK，597–610。公开页面：  
   <https://dmtcs.episciences.org/2686>

   Mamede 把 NN 分拆表示为正根根序中的反链，把 NC 分拆表示为反射绝对序中的 Coxeter 区间；其 Theorem 3.4 给出 Type A/B 的 NN—NC 双射并保持 openers、closers、transients。Definition 3 明确规定：当 \(\alpha_1\) 是一个正根时，
   \[
   f(\alpha_1):=\alpha_1.\tag{181.1}
   \]
   因而每个单根反链都逐根固定。这里的结论不是由“正根与反射各有 \(n^2\) 个”反推的。

2. 本文固定 Mamede 的 Type B 单根顺序
   \[
   r_1=e_1,\qquad r_i=e_i-e_{i-1}\quad(i\ge2),\tag{181.2}
   \]
   正根为
   \[
   e_i\quad(1\le i\le n),\qquad
   e_i-e_j,\quad e_i+e_j\quad(1\le j<i\le n).\tag{181.3}
   \]
   根序由单根坐标逐分量比较给出。不能把另一常见反向编号下的覆盖结论混入本节。

3. 任意 Coxeter NC 区间包含所有反射。因此全部单根反链的像恰好是全部满足 \(l_T(w)=1\) 的 NC 元素，总数为
   \[
   n+2\binom n2=n^2.\tag{181.4}
   \]

面积接口继续采用 Christian Stump 的 *More bijective Catalan combinatorics on permutations and on signed permutations*，arXiv:0808.2822：
\[
\operatorname{area}(w)=l_S(\operatorname{rev}(w)),\tag{181.5}
\]
其中 rev 只逆序负数子序列，\(l_S\) 是简单反射长度；NC 仍由全反射长度 \(l_T\) 定义。第180节已在全部 NC 元素上证明紧凑公式
\[
\operatorname{area}(w)
=\operatorname{inv}(w_+)
+\sum_{p:w_p<0}(p-1-w_p).\tag{181.6}
\]
本节只把它用于秩一反射，不把既有面积运输改名为新统计量。

此后的面积—高度公式、面积多项式、覆盖分类与增量分布是项目内分析；公开检索中**公开未检出**同一表述，但这**不构成外部首创**声明。

## 181.3　三类反射与面积闭式

把反射写成带号排列的一行记法，未写出的位置均固定。

**定理181.1。**对每个 \(n\ge1\)，三类正根对应如下反射及面积：

1. 短根 \(e_i\)：\(w(i)=-i\)，且
   \[
   \operatorname{area}(s_{e_i})=2i-1.\tag{181.7}
   \]
2. 差根 \(e_i-e_j\)：\(w(j)=i,\ w(i)=j\)，且
   \[
   \operatorname{area}(s_{e_i-e_j})=2(i-j)-1.\tag{181.8}
   \]
3. 和根 \(e_i+e_j\)：\(w(j)=-i,\ w(i)=-j\)，且
   \[
   \operatorname{area}(s_{e_i+e_j})=2(i+j-1).\tag{181.9}
   \]

证明。短根情形没有正值逆序，(181.6) 的唯一负项贡献为 \(i-1+i\)。

差根情形没有负项。除位置 \(j,i\) 自身的逆序外，每个 \(j<k<i\) 的固定值 \(k\) 都同时满足 \(i>k\) 与 \(k>j\)，故正值逆序总数为
\[
1+2(i-j-1)=2(i-j)-1.
\]

和根情形的正值子序列仍为递增固定点，故没有正值逆序；位置 \(j,i\) 的两个负项贡献之和为
\[
(j-1+i)+(i-1+j)=2(i+j-1).
\]
三类合计 \(n^2\) 个，且它们正是全部反射。□

## 181.4　根高度统一式与秩一面积多项式

在单根顺序 (181.2) 下，三类根的单根坐标分别为
\[
\begin{aligned}
e_i&=r_1+\cdots+r_i,\\
e_i-e_j&=r_{j+1}+\cdots+r_i,\\
e_i+e_j&=2r_1+\cdots+2r_j+r_{j+1}+\cdots+r_i.
\end{aligned}\tag{181.10}
\]
所以根高度为
\[
\operatorname{ht}(e_i)=i,\qquad
\operatorname{ht}(e_i-e_j)=i-j,\qquad
\operatorname{ht}(e_i+e_j)=i+j.\tag{181.11}
\]

**定理181.2。**对任意正根 \(\alpha\in B_n^+\)，
\[
\boxed{
\operatorname{area}(s_\alpha)=
\begin{cases}
2\operatorname{ht}(\alpha)-1,&\alpha=e_i\ \text{或}\ e_i-e_j,\\
2\operatorname{ht}(\alpha)-2,&\alpha=e_i+e_j.
\end{cases}}\tag{181.12}
\]
等价地，无需分型即有
\[
\boxed{\left\lfloor\frac{\operatorname{area}(s_\alpha)}2\right\rfloor
=\operatorname{ht}(\alpha)-1.}\tag{181.13}
\]

证明。把 (181.11) 逐项代入定理181.1即得 (181.12)。短根与差根面积为奇数，和根面积为偶数，两种情形取floor后都得到高度减1。□

令 \(R_n(q)\) 为全部秩一反射的面积多项式。短根与差根合并给出奇次项，和根单独给出偶次项。对
\[
r=i+j-1,\qquad 2\le r\le2n-2,
\]
条件 \(1\le j<i\le n\) 等价于
\[
\max(1,r+1-n)\le j\le\left\lfloor\frac r2\right\rfloor.
\]
故其重数为
\[
m_{n,r}=\min\!\left(\left\lfloor\frac r2\right\rfloor,
 n-\left\lceil\frac r2\right\rceil\right).\tag{181.14}
\]

**定理181.3。**秩一面积多项式为
\[
\boxed{
R_n(q)=q^{2n-1}
+\sum_{d=1}^{n-1}(n-d+1)q^{2d-1}
+\sum_{r=2}^{2n-2}m_{n,r}q^{2r}.
}\tag{181.15}
\]
特别地，
\[
R_n(1)=n^2,\qquad [q]R_n(q)=n,\tag{181.16}
\]
且
\[
\sum_{\alpha\in\Phi^+}\operatorname{area}(s_\alpha)
=\frac{n(8n^2-3n+1)}6.\tag{181.17}
\]

证明。固定差根距离 \(d=i-j\) 时有 \(n-d\) 个差根；当 \(d<n\) 时再加短根 \(e_d\)，剩下短根 \(e_n\) 单列，即得奇次项。偶次项由 (181.14) 给出。一次系数来自 \(n-1\) 条距离1差根与短根 \(e_1\)。

总面积分三类求和：短根贡献 \(n^2\)；差根贡献
\[
\sum_{d=1}^{n-1}(n-d)(2d-1)=\frac{n(n-1)(2n-1)}6;
\]
和根贡献
\[
2\sum_{1\le j<i\le n}(i+j-1)=n^3-n^2.
\]
三者相加即得 (181.17)。□


## 181.5　完整根序覆盖与面积增量

根序按根高度分级：若 \(\alpha\lessdot\beta\)，则 \(\operatorname{ht}(\beta)=\operatorname{ht}(\alpha)+1\)。因此 \(\beta-\alpha\) 必为一条单根；反之，加一条单根后仍为正根，就给出一条覆盖。逐类检查可加的单根，得到下列无遗漏分类。

**定理181.4。**Mamede 根序的全部覆盖恰为
\[
\begin{array}{c|c|c}
\text{下根}&\text{上根}&\text{参数范围}\\ \hline
e_i&e_{i+1}&1\le i<n,\\
e_i-e_1&e_i&2\le i\le n,\\
e_i&e_i+e_1&2\le i\le n,\\
e_i-e_j&e_{i+1}-e_j&i<n,\\
e_i-e_j&e_i-e_{j-1}&j>1,\\
e_i+e_j&e_{i+1}+e_j&i<n,\\
e_i+e_j&e_i+e_{j+1}&j+1<i.
\end{array}\tag{181.18}
\]
其总面积增量为
\[
\operatorname{area}(s_\beta)-\operatorname{area}(s_\alpha)=
\begin{cases}
1,&\alpha=e_i,\ \beta=e_i+e_1,\\
2,&\text{其余六类}.
\end{cases}\tag{181.19}
\]
覆盖总数、增量1边数和增量2边数分别为
\[
\boxed{
|\operatorname{Cov}(\Phi^+)|=(n-1)(2n-1),\qquad
N_{\Delta=1}=n-1,\qquad
N_{\Delta=2}=2(n-1)^2.
}\tag{181.20}
\]
特别地，Stump 面积沿每条 Mamede 根序覆盖严格增加，不存在零增量或负增量边。

证明。对短根 \(e_i\)，加 \(r_{i+1}\) 得到 \(e_{i+1}\)；当 \(i\ge2\) 时，加 \(r_1=e_1\) 得到 \(e_i+e_1\)，其他单根之和均不是正根。对差根 \(e_i-e_j\)，只有三种可能：\(j=1\) 时加 \(r_1\) 得到 \(e_i\)；\(i<n\) 时加 \(r_{i+1}\) 得到 \(e_{i+1}-e_j\)；\(j>1\) 时加 \(r_j\) 得到 \(e_i-e_{j-1}\)。对和根 \(e_i+e_j\)，只有 \(i<n\) 时加 \(r_{i+1}\) 得到 \(e_{i+1}+e_j\)，以及 \(j+1<i\) 时加 \(r_{j+1}\) 得到 \(e_i+e_{j+1}\)。由于每条覆盖的高度只能增加1，这些情形已经穷尽。

前三类各 \(n-1\) 条，后四类各 \(\binom{n-1}{2}\) 条，故覆盖总数为
\[
3(n-1)+4\binom{n-1}{2}=(n-1)(2n-1).
\]
由定理181.1，短根 \(e_i\) 的面积为 \(2i-1\)，而 \(e_i+e_1\) 的面积为 \(2i\)，故这类边增量为1。其余六边均使短根或差根的 \(2\operatorname{ht}-1\)、或和根的 \(2\operatorname{ht}-2\) 增加2。于是增量2边数为
\[
(n-1)(2n-1)-(n-1)=2(n-1)^2.
\]
这给出任意阶覆盖定理，不依赖有限枚举。□

这里的严格递增只适用于 Mamede 根序的秩一纤维运输，不能与第180节 Simion 对角公共元素覆盖的可增可减现象混为一谈；二者是不同的偏序与不同的边集。

## 181.6　有限验证与独立复核

主端以三类根的显式坐标生成反射、面积和覆盖。独立端只使用标准库，不导入 `typeb`，也不读写文件：它从欧氏向量按 \(c_n=v_n\)、\(c_k=v_k+c_{k+1}\) 恢复单根坐标，用欧氏超平面反射
\[
s_\alpha(x)=x-2\frac{\langle x,\alpha\rangle}{\langle\alpha,\alpha\rangle}\alpha
\]
生成带号排列；覆盖则独立由“加一条单根仍为正根”生成，并与偏序传递约化比较。面积同时由 rev＋Brenti 长度和既定紧凑公式计算。

有限计算分为三账：

- 一至十阶共检查385个正根、385个秩一 NC 反射、385次直接 rev＋Brenti 面积、385次紧凑面积及615条根序覆盖；
- 一至五阶共扫描4282个带号排列和350个 NC 元素，完整对照55个秩一 NC 元素；
- 一至五十阶重放42925个根单元、42925次高度—floor 恒等式及82075条公式覆盖。

三阶九根按正式记录顺序的面积与高度分别为
\[
(1,3,5,1,4,3,6,1,8),\qquad(1,2,3,1,3,2,4,1,5);
\]
四阶21条覆盖的增量计数为 \(3\) 条增量1、\(18\) 条增量2。这些只是有限复核，不替代定理181.1—181.4的任意阶证明。

唯一正式见证为 `见证/运输/mamede-rank-one-area.json`，15997字节，SHA-256 为 `20eb6307381b30b863c5eee4ffcf36b263bc6fa75a9b769e1e685d72ad468e2b`。主端重建、独立端普通模式、独立端优化模式与正式见证逐字节一致；主端在优化模式下拒绝执行正式见证入口，写入函数拒绝覆盖已有路径。

## 181.7　停止裁决

第175轮解决了授权的局部结构问题：Mamede 单根纤维上，Stump 面积有三类闭式、统一的根高度公式及完整的根序覆盖增量律。Mamede 双射、单根固定规则、根系与根序属于明确文献复现；面积—高度公式、面积多项式、覆盖分类与增量分布是项目内分析，公开未检出同一表述，不构成外部首创。

本轮没有提出 partner 候选，因此不读取保存目标、不调用求解器、不运行保存目标审计。秩一结论不得扩展成对其他秩、其他 Mamede 统计量、根权重或端点补丁的无差别扫描，也不得包装成自然 area partner。自然 area partner、实际个体第二指数、任意阶实际保存目标、完整目标分解和原问题仍未解决。

本轮不制作更新包，不上传 GitHub，不集中执行全仓测试，不开始第176轮。

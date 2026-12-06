# 第180节　Simion 对角布尔块的 Stump 面积闭式

## 180.1　固定问题与最终收窄

第174轮研究 Simion 的 Type B 非交叉分拆 \((L,R)\) 编码中，公共元素删除所给出的布尔覆盖如何运输 Stump 面积。探索阶段曾考察任意直接父块的局部变化律；一至七阶数据支持一个三分支公式，但一般证明还须处理非零两点父块、中心对称和双负前驱／后继等退化。本轮不把这条有限观察升级为任意阶定理。

正式问题收窄为同一来源中的基本对角布尔块
\[
\mathcal B(\varnothing,\varnothing)
=\{\eta(S,S):S\subseteq[n]\}.
\]
在此块上，面积、秩和每一条公共元素覆盖的面积变化均有任意阶闭式。特别地，面积沿覆盖边不是常数变化，也不总朝同一方向变化。

这只是面积运输定理，不构造 area partner，也不把局部联合多项式冒充完整 Type B 目标。

## 180.2　文献接口与不可混用的长度

以下属于**明确文献复现**：

1. Rodica Simion，*Combinatorial statistics on type-B analogues of noncrossing partitions and restricted permutations*，Electronic Journal of Combinatorics 7 (2000)，R9，DOI：`10.37236/1487`。公开页面：  
   <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v7i1r9>

   Simion 给出双射
   \[
   NC_n^B\longleftrightarrow
   \{(L,R):L,R\subseteq[n],\ |L|=|R|\},
   \]
   且
   \[
   \operatorname{rk}_B(\eta(L,R))=n-|L|.\tag{180.1}
   \]
   若 \(L_1,R_1\) 不相交且等大小，相应布尔块为
   \[
   \mathcal B(L_1,R_1)=
   \{(L_1\cup S,R_1\cup S):S\subseteq[n]\setminus(L_1\cup R_1)\}.
   \]
   因此 \(\mathcal B(\varnothing,\varnothing)\) 恰由全部对角对 \((S,S)\) 组成。添加公共元素
   \[
   (L,R)\longmapsto(L\cup\{i\},R\cup\{i\})
   \]
   给出该布尔块中的向下细化；反向删除是向粗元素的覆盖，秩增加1。

2. Christian Stump，*More bijective Catalan combinatorics on permutations and on signed permutations*，arXiv:0808.2822。项目继续固定
   \[
   \operatorname{area}(w)=l_S(\operatorname{rev}(w)),
   \]
   其中 rev 只逆序一行记法里的负数子序列，\(l_S\) 是简单反射长度，Brenti 公式为
   \[
   l_S(u)=\operatorname{inv}(u)-\sum_{u_p<0}u_p.\tag{180.2}
   \]
   NC 的定义仍用全反射长度 \(l_T\) 与 \(K(w)=cw^{-1}\)，不能与 \(l_S\) 混用。

3. Saúl A. Blanco、T. Kyle Petersen，*Counting Dyck paths by area and rank*，Annals of Combinatorics 18 (2014)，171–197，arXiv:1206.0803。该文研究 Type A 的 Dyck area／rank，也讨论直接 Type B 长度—反射长度联合分布。本轮的面积是 \(l_S(\operatorname{rev}(w))\)，多了 rev，不能同不使用 rev 的 \(l_S(w)\) 混同；本轮也没有宣称完整 Type B 联合多项式具有该文的 Type A 形式。

本节之后的负项单调性、紧凑面积公式、对角块闭式和覆盖差分是项目内分析；公开检索中**公开未检出**同一表述，但这**不构成外部首创**声明。

## 180.3　NC 负项单调性与紧凑面积公式

**引理180.1。**若 \(w\in NC(B_n,c)\)，则一行记法中负项的绝对值随位置严格递减。

证明。设 \(p<q\) 且
\[
w(p)=-u,\qquad w(q)=-v,\qquad u,v>0.
\]
在 Reiner 的循环顺序
\[
1,2,\ldots,n,-1,-2,\ldots,-n
\]
中，\(p\to-u\) 与 \(q\to-v\) 是轨道块的边。同一轨道块按循环顺序书写时只能有一次从正点区域进入负点区域，故这两条边不可能属于同一块。

若 \(u<v\)，则四个点按
\[
p<q<-v<-u
\]
交替出现，两条轨道弦 \((p,-u)\)、\((q,-v)\) 分属不同块却相互交叉，违背非交叉性。因此必有 \(u>v\)。□

令
\[
P=\{p:w_p<0\},\qquad k=|P|,
\]
并令 \(w_+\) 为正值子序列。rev 保持正项及其位置不变，只把负值子序列反转。由引理180.1，rev 后负项绝对值随位置递增，故所有负—负位置对都形成逆序，共 \(\binom k2\) 个。

正—负逆序只可能由位于负项之前的正项产生。对所有 \(p\in P\)，这样的正项共有
\[
(p-1)-\#(P\cap[p-1])
\]
个；求和得到
\[
\sum_{p\in P}(p-1)-\binom k2.
\]
于是
\[
\operatorname{inv}(\operatorname{rev}(w))
=\operatorname{inv}(w_+)+\sum_{p\in P}(p-1).\tag{180.3}
\]
再代入 Brenti 公式 (180.2)，得到任意阶紧凑公式
\[
\boxed{
\operatorname{area}(w)
=\operatorname{inv}(w_+)
+\sum_{p:w_p<0}(p-1-w_p).
}\tag{180.4}
\]
这里没有把普通逆序数重命名为新 partner；(180.4) 只是既有 Stump 面积的代数化简。

## 180.4　对角元素、面积与秩

在对角对 \((S,S)\) 中，每个 \(i\in S\) 在正、负两个位置都同时开闭括号，产生一对非零单点块 \(\{i\},\{-i\}\)。其余点进入唯一零块。令
\[
T=[n]\setminus S=\{t_1<\cdots<t_m\}.
\]
若 \(T=\varnothing\)，则 \(w\) 是恒等排列。若 \(T\ne\varnothing\)，则
\[
w(i)=i\quad(i\in S),\qquad
w(t_r)=t_{r+1}\ (1\le r<m),\qquad
w(t_m)=-t_1.\tag{180.5}
\]
由 (180.1)，无论 \(T\) 是否为空，都有
\[
\operatorname{rk}(\eta(S,S))=n-|S|=|T|=m.\tag{180.6}
\]

**定理180.2（对角面积闭式）。**对每个 \(n\ge1\) 与 \(S\subseteq[n]\)，
\[
\boxed{
\operatorname{area}(\eta(S,S))=
\begin{cases}
0,&T=\varnothing,\\
2\max T-|T|,&T\ne\varnothing.
\end{cases}}\tag{180.7}
\]

证明。只需考虑 \(T\ne\varnothing\)。唯一负项位于 \(t_m\)，其值为 \(-t_1\)，所以 (180.4) 的负项贡献为
\[
t_m-1+t_1.\tag{180.8}
\]
对每个 \(1\le r<m\)，位置 \(t_r\) 的正值为 \(t_{r+1}\)。它恰与开区间 \((t_r,t_{r+1})\) 内的固定点形成
\[
t_{r+1}-t_r-1
\]
个正值逆序；其他正项之间不再形成逆序。因此
\[
\operatorname{inv}(w_+)
=\sum_{r=1}^{m-1}(t_{r+1}-t_r-1)
=t_m-t_1-(m-1).\tag{180.9}
\]
将 (180.8) 与 (180.9) 相加即得 \(2t_m-m\)。□

作为直接推论，
\[
\operatorname{area}-\operatorname{rk}=2(\max T-|T|)\ge0,
\]
等号当且仅当 \(T=[m]\)。面积与秩在该对角块上具有相同奇偶性；这些是闭式的结果，不是额外假设。

## 180.5　稀疏联合生成函数

**定理180.3。**对角布尔块上的面积—秩联合多项式为
\[
\boxed{
\sum_{S\subseteq[n]}
q^{\operatorname{area}(\eta(S,S))}
t^{\operatorname{rk}(\eta(S,S))}
=
1+\sum_{m=1}^{n}t^m
\sum_{h=m}^{n}\binom{h-1}{m-1}q^{2h-m}.
}\tag{180.10}
\]

证明。\(T=\varnothing\) 贡献常数项1。非空时固定 \(m=|T|\) 与 \(h=\max T\)，其余 \(m-1\) 个元素只能从 \([h-1]\) 中选取，故共有 \(\binom{h-1}{m-1}\) 个。代入 (180.6)—(180.7) 即得。□

令 \(q=1\)，曲棍球棒恒等式给出
\[
\sum_{h=m}^{n}\binom{h-1}{m-1}=\binom nm,
\]
所以 (180.10) 的秩边际为 \((1+t)^n\)，总项数为 \(2^n\)，与对角布尔块的定义一致。这里 \(t\) 是秩变量，不要同元素 \(t_r\) 混淆。

## 180.6　公共元素覆盖的精确差分

固定粗元素 \(\eta(S,S)\)，设 \(i\in T=[n]\setminus S\)。细元素为
\[
\eta(S\cup\{i\},S\cup\{i\}),
\]
其补集为 \(T\setminus\{i\}\)。定义差分方向为“细减粗”：
\[
\delta_i(T)=
\operatorname{area}(\eta(S\cup\{i\},S\cup\{i\}))
-\operatorname{area}(\eta(S,S)).
\]
由定理180.2立即得到任意阶三分支公式
\[
\boxed{
\delta_i(T)=
\begin{cases}
1-2i,&T=\{i\},\\[1mm]
1,&i<\max T,\\[1mm]
1-2\bigl(\max T-\max(T\setminus\{i\})\bigr),
&i=\max T,\ |T|\ge2.
\end{cases}}\tag{180.11}
\]
第二种情形最大元素不变而秩减1；第三种情形还损失当前最大元素与前一大元素之间的间隔。所有差分都是奇数，但对角块的一般覆盖边并不只改变 \(\pm1\)。

特别地，从 \(S=\varnothing\)、\(T=[n]\) 的顶端出发，粗元素面积为 \(n\)。对每个 \(n\ge2\)，
\[
\delta_i([n])=
\begin{cases}
1,&1\le i<n,\\
-1,&i=n.
\end{cases}\tag{180.12}
\]
所以同一布尔块、同一顶端、同一秩下降1的覆盖边，面积既能增加也能减少。这否定了“沿 Simion 公共元素覆盖，Stump 面积具有统一常数跳量”的直接猜想，但 (180.11) 给出了对角块上的完整统一变化律。

## 180.7　有限验证与独立复核

主端从 \((L,R)\) 的循环括号出发：在最低前缀平衡后切开，以带符号开放位置为栈键，按最近未闭合左括号配对，再读出带号排列。独立端不导入 `typeb`，而是直接枚举带号排列和 NC，再按 Reiner 规则反复删除在当前循环点中连续的非零块，以首末元素绝对值反取 \((L,R)\)。两个方向均独立调用 rev＋Brenti 面积。

有限计算分为三账：

- 一至六阶共扫描50362个带号排列，检查1274个 NC 元素、1274个 \((L,R)\) 对；负项严格递减、紧凑面积公式和秩公式逐项一致。
- 对角块穷举一至十阶，共2046个元素和9217条公共元素覆盖边；逐元素面积、秩、联合直方图及逐边差分均与闭式一致。
- 一至五十阶重放22100个 \((m,h)\) 代表单元和1275条顶端覆盖边；另检查50次总项数恒等式与1325次秩边际恒等式。

这些全部是有限计算验证，不替代第180.3—180.6节的任意阶证明。唯一正式见证为 `见证/运输/simion-diagonal-boolean-area.json`，12466字节，SHA-256 为 `26d0a4fa74bca42787bb2ce566ede6bc8d20820804d8e3748eb04b05cb15d802`。主端与独立端逐字段、逐规范字节重建同一对象；独立端普通与优化模式输出一致。

## 180.8　停止裁决

第174轮已经解决收窄后的结构问题：Simion 基本对角布尔块上的 Stump 面积、秩及公共元素覆盖差分均有任意阶闭式，且面积变化不恒定。一般直接父块公式不登记为定理；一至七阶的8433条探索边不扩大其证明范围。

本轮没有提出 partner 候选，因此不读取保存目标、不调用求解器、不运行保存目标审计。不得继续无差别扫描 Simion 的其他统计量，也不得用父块或端点补丁把局部闭式包装成候选。自然 area partner、实际个体第二指数、任意阶实际保存目标、完整目标分解和原问题仍未解决。

本轮不制作第175轮更新包，不上传 GitHub，不集中执行全仓测试，不开始第175轮。

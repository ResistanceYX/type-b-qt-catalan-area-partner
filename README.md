# Type B \(q,t\)-Catalan Area Partner

研究 Type B \(q,t\)-Catalan 多项式的 area partner 统计量，并公开覆盖结构、精确计数、可复现链见证、反例与逐轮研究记录。

> **项目状态：研究进行中，原问题尚未解决。**  
> 本仓库不包含自然的 partner statistic，也不宣称完成 Type B \(q,t\)-Catalan 猜想。当前成果由一般性覆盖定理、精确边数公式、NE／NN 前缀区间与稳定单链延拓、NDN 两族显式单链、任意阶主链及九阶起逐步扩展到 \(n+9\) 条链的相容链族、原 S 对 q＝1 区间的任意阶链割集与联合一字修改、最大部分 2 的指定主伴随序列 \((2,1^{r-2})\) 的完整 q 成员、U2 的联合重分配与 \((2,2,1^{r-4})\) 第二重数、任意 b 根数坐标与 canonical 列下降基例、两 E 面积公式与稳定端点判据、任意两 E NDN 区间的三行根链定理、逆序数—缺陷与稳定区起点计数恒等式、山谷组件及 q-ballot 分解、任意 \(n\ge4\) 高斯组件位移不可能定理、有限稳定区路径级链见证、已发表 Type B／Type C zeta 与 sweep 的复现，以及系统的失败路线记录组成。所有部分链族都不是完整路径分解；指定伴随序列的完整不等于同最大部分全部分拆重数的完整。文献结构的复现不宣称首创，小阶校验不冒充任意阶证明。

## 1. 研究问题

采用 Stump 的 Type B Catalan 路径模型：长度为 \(2n\) 的 N／E 字，从 \((0,0)\) 出发，始终满足 \(y\ge x\)，终点位于 \(x+y=2n\)。路径总数为 \(\binom{2n}{n}\)。

对从 \((x,y)\) 出发的 N 步，定义

\[
\operatorname{cap}(y)=
\begin{cases}
y,&y<n,\\
2n-y,&y\ge n,
\end{cases}
\qquad
\operatorname{area}(D)=\sum_{\mathrm{N\ steps}}(\operatorname{cap}(y)-x).
\]

目标是寻找自然、目标无关的统计量 \(s(D)\)，使得

\[
\sum_{D\in\mathcal E_n}q^{\operatorname{area}(D)}t^{s(D)}
=\operatorname{Cat}(B_n;q,t).
\]

这里的“目标无关”是指：统计量或链生成规则不能读取待匹配多项式的系数，再反向拟合路径。

## 2. 当前重要进展

### 2.1 已证明：任意 \(n\) 的覆盖图定理

area-cell 根理想 poset 的每条覆盖边恰好是：

1. 相邻山谷 \(EN\toNE\)；
2. 若最后一步是 E，则末步 \(E\to N\)。

两类操作均使 area 恰好增加 1。证明中的关键面积差公式为

\[
\Delta\operatorname{area}=\operatorname{cap}(y)-x+2a,
\]

其中 \(a\) 是后缀中起始高度小于 \(n\) 的 N 步数。完整证明见 [`成果.md`](成果.md)。

### 2.2 已证明：两类边数与总边数

\[
\boxed{\#\{\text{末步 }E\toN\}=\binom{2n-1}{n}}
\]

\[
\boxed{\sum_{D\in\mathcal E_n}\#\mathrm{EN}(D)
=(n-1)\binom{2n-1}{n-1}}
\]

因此

\[
\boxed{\#\{\text{全部覆盖边}\}
=n\binom{2n-1}{n-1}
=\frac n2\binom{2n}{n}}.
\]

山谷计数通过带山谷标记的首返回生成函数证明，不是有限数据拟合。

### 2.3 已证明：NE／NN 前缀与显式稳定链延拓

对旧阶路径 \(D\)，两个前缀嵌入均保持 D 内部覆盖，并满足

\[
\operatorname{area}(NE\,D)=\operatorname{area}(D),\qquad
\operatorname{area}(NN\,D)=\operatorname{area}(D)+2n-1.
\]

更一般地，若 \(P\) 结束于 \((x,x+2)\) 且 \(PEU,PNU\) 均合法，则前者的 area-cell 理想包含于后者，面积差为 \(2(n-x-1)\)。由此得到任意 \(D\) 上的显式饱和区间

\[
\boxed{NE\,D\le NN\,D}.
\]

把旧链的 NE 低面积前缀与链顶区间拼接，可将长度从 L 延拓为 \(L+2n-1\)，且中心缺陷 r 不变。这是任意 n 的单链构造；不同旧链的延拓仍会相撞，所以尚不是完整链划分。证明见 [`成果.md`](成果.md) 第 9 节。

### 2.4 已证明：逆序数—缺陷恒等式与稳定区起点计数

任取 Type B meander 到普通平衡二进制字的双射 \(\Phi\)，令 \(I(D)=\operatorname{inv}_{NE}(\Phi(D))\)，并定义

\[
r=I-\operatorname{area},\qquad
s=n^2+\operatorname{area}-2I.
\]

则对任意双射都有

\[
q^{n^2}\sum_Dq^{\operatorname{area}(D)}(q^{-1})^{s(D)}
={2n\brack n}_{q^2}.
\]

这只自动匹配高斯专门化，不保证完整目标。若恒定缺陷链的最小 area 为 \(m\)、长度为 \(L\)，则其起点参数 \(k=m+r\) 满足 \(2k+L=n^2+1\)，固定 \(k\) 的链数被迫为 \(g_k-g_{k-1}\)。

稳定区分拆标记还满足一般 Euler 恒等式

\[
\sum_\lambda q^{|\lambda|+\lambda_1}
=\prod_{i\ge2}(1-q^i)^{-1}
=(1-q)\sum_{k\ge0}p(k)q^k.
\]

因此其起点数在 \(k\le n-1\) 与高斯差分一致；在 \(k=n\) 时，全分拆计数仍等于高斯差分，而限制 \(r\le n-2\) 后恰好少了唯一的 \(\lambda=(1^{n-1})\)。这是计数定理，不是稳定区路径链分解的证明。完整推导见 [`成果.md`](成果.md) 第 8 节。

### 2.5 已证明：NDN 嵌入与两族显式单链

对旧阶 \(N=n-1\) 的路径 \(D\)，面积 cell 理想满足

\[
\operatorname{cells}(NE\,D)\subseteq\operatorname{cells}(N\,D\,N).
\]

若 \(e=\#E(D)\)，则面积差为 \(2n-1-e\)；当 D 恰有两个 E 时，差值为 \(2n-3\)。拼接显式饱和区间可反复延拓两 E 链顶，并得到两族任意阶单链：

\[
(m,L,r)=(2,(n-1)^2,n-2),\qquad n\ge4,
\]

\[
(m,L,r)=(1,(n-1)^2,n-1),\qquad n\ge3.
\]

第一族补足当前稳定区旧链构造唯一缺少的有限参数，第二族是首条边界链。链顶分别为 \(N^nENEN^{n-3}\) 与 \(N^{n-1}EN^2EN^{n-3}\)。一般证明和显式基例见 [`成果.md`](成果.md) 第 11 节。

### 2.6 有限见证：联合相容流与稳定区路径级链集合

不读取新阶目标系数的紧凑二进制流在三至七阶求得锚定旧链的相容 NE／NN 延拓；七阶 18 条链、692 个路径顶点通过独立复核。加入一条自由端点缺链后，稳定区猜想的全部分拆 string 参数获得路径级实现：

| \(n\) | 稳定链数 | 不同路径顶点 |
|---:|---:|---:|
| 3 | 2 | 16 |
| 4 | 4 | 50 |
| 5 | 7 | 134 |
| 6 | 12 | 332 |
| 7 | 19 | 728 |

再加入首条边界链后，总链数依次为 3、5、8、13、20，覆盖 20、59、150、357、764 个路径顶点；三阶恰好是完整 20 路径分解。构造不读取新阶目标，但仍使用目标引导的旧链和有限整数流，不是自然统计量或任意 \(n\) 证明。四至七阶均未覆盖全部路径，七阶目标核对仍有条件性来源限制。

### 2.7 已发表结构的复现：Type B／Type C zeta 与 sweep

第十一轮将普通平衡字 \(\mathcal L_{n,n}\) 到本项目 ballot paths \(\mathcal E_n\) 的两套已发表 zeta 双射整理为统一实现，并独立实现 Type C sweep。两套映射在一至四阶分别产生 \(2,6,20,70\) 个不同合法路径；Type C 的 sweep 与 zeta 在同阶逐字一致，两个 dinv 公式也在同阶逐路径等于像的 area。

其中 Type C dinv／area 和 sweep＝zeta 是已发表定理的回归；Type B 的显式 dinv 公式在文献中是建议候选，本项目只验证到四阶，未给出任意阶证明。两套双射本身没有自动给出 partner：普通逆序数、负项缺陷、major、bounce、双原像比较量及 Coxeter 长度等均有精确反例。MAK／MAD 虽在一至五阶通过高斯边际，却在二阶联合分布全部失败，说明 Mahonian 边际必要但远不充分。

一般 \(L(n,n)\) 饱和对称链分解仍是公开难题，不能把布尔格括号规则当成现成答案。旧目标引导链经 zeta 拉回后很少成为普通 \(NE\to EN\) 字覆盖；由于旧链由求解器任意选取，这一诊断也不构成其他链族不存在的证明。实现、二阶完整表和反例见 `zeta_maps.py`、`zeta-counterexamples.json` 与 [`思维过程/第11轮-2026-11-28.md`](思维过程/第11轮-2026-11-28.md)。

### 2.8 已证明：山谷组件、q-ballot 分解与末步拼接

直接对路径字取普通逆序数 I。山谷 \(EN\to NE\) 保持 E 数 e，并使 I 与 area 同时增加 1，所以固定 e 的山谷组件具有恒定缺陷

\[
r_e=I-\operatorname{area}=2ne-\binom e2-n^2.
\]

组件唯一最小、最大面积字分别为 \(U_e=(NE)^eN^{2n-2e}\) 与 \(V_e=N^{2n-e}E^e\)，面积端点为

\[
(n-e)^2,\qquad n^2-\binom{e+1}{2}.
\]

令 \(B_{a,b}\) 为固定字母数 ballot words 的 q-逆序数多项式，则

\[
B_{a,b}=B_{a-1,b}+q^aB_{a,b-1},\qquad
A_{n,e}=q^{-r_e}B_{2n-e,e}.
\]

末步 \(E\to N\) 从组件 e 进入 e-1，满足 \(\Delta I=-(2n-e)\)。若取 \(F=I+c_e\)，末步边保持 \(\Delta F=1\) 的充要条件是 \(c_{e-1}-c_e=2n-e+1\)。要求所有覆盖边都好会强制 \(F=\operatorname{area}+C\)，因此可行链规则必须只选部分末步边。完整证明见 [`成果.md`](成果.md) 第 16 节。

若组件整体位移还满足高斯边际，则必须有 \({2n\brack n}_q=\sum_e q^{c_e}B_{2n-e,e}\)。一至三阶共有 8 组解，只有一阶的面积平移给出正确联合分布；四至二十阶精确覆盖均返回不可行，四阶另经独立回溯确认。第十二轮只把这些结果作为有限证据；第十三轮已用低阶系数的一般证明完全覆盖并强化这一排除。见 `valley_components.py`、`valley-component-analysis.json` 和 [`思维过程/第12轮-2026-11-28.md`](思维过程/第12轮-2026-11-28.md)。

### 2.9 已证明：任意 \(n\ge4\) 的高斯组件位移不可能

把含 a 个 N、b 个 E 的 ballot word 用每个 E 前的 N 数编码为

\[
1\le x_1\le\cdots\le x_b\le a,\qquad x_j\ge j,
\qquad I=\sum_{j=1}^b x_j.
\]

坐标 \(x_j\) 增加 1 正好对应一个山谷覆盖，因此这也是固定 E 数组件内部的显式覆盖坐标。最低逆序数为 \(m_b=\binom{b+1}{2}\)。令 \(x_e=c_e+m_e\) 表示平移后组件的最低指数。比较高斯多项式与各 q-ballot 组件的最低若干系数，所有分支都在 \(q^9\) 以前矛盾，从而得到任意阶定理

\[
\boxed{
{2n\brack n}_q=\sum_{e=0}^n q^{c_e}B_{2n-e,e}(q)
\quad\text{在 }n\ge4\text{ 时没有整数解 }c_e.}
\]

这排除了所有形如 \(F=I+c_e\) 的组件整体平移候选，但不排除组件内部非恒定修正、选择性末步拼接或其他统计量。证明不读取目标链，不调用整数规划，也不依赖四至二十阶求解器状态。完整分支证明见 [`成果.md`](成果.md) 第 17 节；复现代码与机器可读分支证书见 `shift_obstruction.py`、`shift-obstruction.json` 和 [`思维过程/第13轮-2026-11-29.md`](思维过程/第13轮-2026-11-29.md)。

### 2.10 已证明：任意阶主链与两组相容双链族

从 \(U_n=(NE)^n\) 出发，对 \(e=n,n-1,\ldots,1\)，先把当前最右侧 E 逐格推至末尾，再执行一次末步 \(E\toN\)，到达 \(U_{e-1}\)。这条目标无关的显式主链 \(P_n\) 恰有 \(n^2+1\) 个顶点，面积依次为 \(0,1,\ldots,n^2\)，参数为

\[
(m,L,r)=(0,n^2+1,0),
\]

并跨过全部固定 E 数组件。其顶点精确为 \(N^{2n}\) 及

\[
(NE)^{e-1}N^pEN^q,\qquad
1\le e\le n,\quad p\ge1,\quad q\ge0,\quad p+q=2n-2e+1.
\]

根添加顺序为

\[
(i,j),\qquad i=n-1,n-2,\ldots,0;\quad j=i+1,\ldots,2n-1-i,
\]

并满足 \(P_n\) 的前 \((n-1)^2+1\) 个顶点等于 \(NE\,P_{n-1}\)。对任意旧路径 D，还有 \(NE\,D\in P_n\iff D\in P_{n-1}\)。

由此用归纳法证明：主链与首条边界链在任意 \(n\ge3\) 不相交，主链与稳定缺链在任意 \(n\ge4\) 不相交。关键是 NDN 延拓首项保持非主链，第二项起均以 NN 开头且 E 数只有 2 或 3，而主链中这些 E 数的字必须以 NE 开头。因此得到两组任意阶、目标无关、逐对不相交的饱和双链族：

\[
P_n+\text{首条边界链}\quad(n\ge3),\qquad
P_n+\text{稳定缺链}\quad(n\ge4).
\]

原来的两条 diagonal NDN 链彼此会重叠，因此不能在不改链的情况下直接并成三链族；上述双链族也远未覆盖全部路径。完整证明见 [`成果.md`](成果.md) 第 18 节，路径级见证见 `principal-chains.json`。

### 2.11 已证明：混合根顺序与任意阶相容三链族

把首条边界链的 NDN 区间顺序改为：先加入 \((0,1)\)，其余根按 row 顺序排列。这样既保持延拓第二项起以 NN 开头，又得到闭式字序列。稳定缺链仍用原 diagonal 顺序，也有闭式字序列。比较两条延拓的 N 块参数，可证明其所有交叠情形均被排除；结合 NE 前缀归纳，得到任意 \(n\ge4\) 的三链族

\[
\boxed{P_n+\text{混合顺序边界链}+\text{diagonal 稳定缺链}}
\]

两两不相交，参数分别为

\[
(0,n^2+1,0),\qquad(1,(n-1)^2,n-1),\qquad(2,(n-1)^2,n-2).
\]

三链共覆盖

\[
(n^2+1)+2(n-1)^2=3n^2-4n+3
\]

个不同顶点。生成闭式链不需要枚举全路径，也不读取目标或调用求解器；它仍只覆盖部分路径，不是完整分解。完整证明见 [`成果.md`](成果.md) 第 19 节，四至九阶路径见证见 `triple-chains.json`。

### 2.12 已证明：两条新 NDN 链与任意阶相容五链族

第十六轮在五阶固定两条显式基例，其链顶分别为

\[
T^A_n=N^{n-1}E^2N^{n-1},\qquad
T^B_n=N^{n-2}ENEN^{n-1}.
\]

A 使用 diagonal NDN 根顺序；B 则把 \((1,n-2)\) 延迟到 \((2,n-1),(2,n)\) 之后。两条延拓均有闭式字公式和根坐标证书，参数分别为

\[
(3,(n-1)^2-4,n-1),\qquad(2,(n-1)^2-4,n).
\]

未修改的 diagonal B 会与 A 共享两个统一形式的顶点；上述延迟规则消除了这一特定冲突。通过 NE 前缀归纳、交叉前缀引理及三 E／两 E 字的 N 块参数比较，证明

\[
\boxed{P_n+\text{混合边界链}+\text{稳定缺链}+C^A_n+\text{修改 }C^B_n}
\]

在任意 \(n\ge5\) 两两不相交，共覆盖

\[
\boxed{5n^2-8n-3}
\]

个顶点。五阶基例发现自早期目标引导分解，但硬编码基例之后的一般递推不读取新阶目标、不调用求解器。五链仍不是完整路径分解。完整证明见 [`成果.md`](成果.md) 第 20 节，五至九阶路径见证见 `five-chains.json`。

### 2.13 已证明：非稳定 C 链与任意阶相容六链族

第十七轮从六阶旧完整分解中固定第三条两 E 链顶候选，其链顶和参数为

\[
T^C_n=N^{n-4}E^2N^{n+2},\qquad
(m,L,r)=(3,(n-1)^2-10,n+2),\qquad n\ge6.
\]

这是一条非稳定边界链，因为 \(r=n+2>n-2\)。其 diagonal NDN 延拓有闭式字公式和根坐标证书。通过第 20 节交叉前缀引理以及 C 与四条既有 NDN 延拓尾部的完整 N 块比较，证明

\[
\boxed{P_n+\text{混合边界链}+\text{稳定缺链}+C^A_n+\text{修改 }C^B_n+C^C_n}
\]

在任意 \(n\ge6\) 两两不相交，共覆盖

\[
\boxed{6n^2-10n-12}
\]

个顶点。六阶基例发现自早期目标引导分解；硬编码基例之后的一般递推不读取新阶目标、不调用求解器。其他两条六阶候选的未修改 diagonal 延拓在七阶发生有限冲突，不排除以后通过改序延拓。六链仍不是完整分解。证明见 [`成果.md`](成果.md) 第 21 节，六至九阶见证见 `six-chains.json`。

### 2.14 已证明：固定根置换与任意阶相容八链族

第十八轮研究第 21 节剩余的两条六阶候选，分别记为 D、E。其链顶和参数为

\[
T^D_n=N^{n-3}EN^2EN^{n-1},\qquad
(m,L,r)=(3,(n-1)^2-6,n),
\]

\[
T^E_n=N^{n-4}EN^2EN^n,\qquad
(m,L,r)=(5,(n-1)^2-10,n).
\]

D 的 NDN 区间先取 \((0,1)\)，再按第 0、2、1 行的列坐标递增排列；E 则先取 \((0,1)\)，再按第 2、1、0 行递增排列。两条延拓均有闭式和根坐标证书。通过交叉前缀引理以及对 D、E 与既有六条延拓尾部的完整 N 块比较，证明

\[
\boxed{P_n+\text{混合边界链}+\text{稳定缺链}+C^A_n+\text{修改 }C^B_n+C^C_n+C^D_n+C^E_n}
\]

在任意 \(n\ge6\) 两两不相交，共覆盖

\[
\boxed{8n^2-14n-26}
\]

个顶点。六阶基例仍发现自早期目标引导分解；固定显式基例后，一般递推不读取新阶目标、不调用求解器。七阶穷举只针对这两条固定的 11 根区间，不是对所有链的分类。八链仍不是完整路径分解。证明见 [`成果.md`](成果.md) 第 22 节，六至九阶见证见 `eight-chains.json`。

### 2.15 已证明：任意两 E NDN 区间的三行根链与精确线性扩展数

第十九轮把前两轮使用的根置换推广为一般结构。设 NDN 上端为 \([a,b,d]_2=N^aEN^bEN^d\)，其中 \(a\ge2\)、\(a+b\ge3\)、\(d\ge1\)、\(a+b+d=2n-2\)。其根差集恰为

\[
\{(0,j):1\le j<a\}\ \sqcup\
\{(1,j):a\le j<a+b\}\ \sqcup\
\{(2,j):a+b\le j\le2n-3\}.
\]

每行内部按 j 递增成链，不同行之间两两不可比。因此任意交错这三条根链都给出同一对端点间的饱和区间，线性扩展数精确为

\[
\boxed{\frac{(2n-3)!}{(a-1)!\,b!\,d!}}.
\]

特别地，六种“\((0,1)\) 先行、行块递增”的顺序全部有效。任意签名的 021 与 210 字闭式分别特化为 D、E。这个定理提供区间分配的自由度，但不构造旧链基例，也不增加当前八链覆盖数。证明见 [`成果.md`](成果.md) 第 23 节，计算回归见 `two-e-intervals.json`。

### 2.16 已证明：独立重建的稳定 F 基例与任意阶相容九链族

第二十轮不再从旧完整分解复制新基例。对稳定弦参数 \((m,L,r)=(1,33,1)\) 和链顶 \(N^{10}E^2\)，程序在六阶删去当前八链后的 746 个可用路径上作精确回溯，独立重建一条 33 顶点链，面积依次为 \(1,\ldots,33\)。参数发现仍使用记录的稳定弦；固定显式基例后，一般递推不读取目标或旧分解。

新链 F 的任意阶链顶和参数为

\[
T^F_n=[n+4,0,n-6]_2=N^{n+4}E^2N^{n-6},
\]

\[
\boxed{(m_F,L_F,r_F)=(1,(n-1)^2+8,n-5),\qquad n\ge6.}
\]

它恰好实现稳定区猜想公式中的分拆 \(\lambda=(1^{\,n-5})\)。NDN 区间使用第 23 节的通用 021 闭式，签名为 \((a,b,d)=(n+4,0,n-6)\)，因 b 为零而只剩第 0、2 行。通过交叉前缀引理和 F 与既有七条 NDN 延拓尾部的完整 N 块比较，证明

\[
\boxed{P_n+\widetilde C^{\rm bd}_n+C^{\rm st}_n+C^A_n+
\widetilde C^B_n+C^C_n+C^D_n+C^E_n+C^F_n}
\]

在任意 \(n\ge6\) 两两不相交，共覆盖

\[
\boxed{9n^2-16n-17}
\]

个顶点。六至九阶覆盖数为 211、312、431、568，仍远小于路径总数。稳定区分拆与目标的任意阶关系仍是猜想，九链也不是完整稳定区或完整路径分解。证明见 [`成果.md`](成果.md) 第 24 节，路径见证见 `nine-chains.json`。

### 2.17 已证明：稳定 b＝0 序列、顺序基例分配与任意阶相容十一链族

第二十一轮把 F 的构造扩展为统一 q-序列。对 \(q=2,3,4\)，定义

\[
T^{(q)}_n=[n+q,0,n-q-2]_2,
\qquad
(m,L,r)=(1,(n-1)^2+2q,n-q-1),
\qquad n\ge6.
\]

q＝2、3、4 分别对应新链 G、新链 H2（区别于既有混合边界链 H）和 F。三者都实现稳定分拆 \(\lambda=(1^{\,n-q-1})\)，并使用 b＝0 的通用 021 延拓。统一的 N 块比较证明它们的延拓尾部彼此不相交，也避开既有七条 NDN 延拓尾部。

两条新基例采用顺序联合分配：先在删去九链后的 713 条可用路径上重建 G 的 29 顶点基例；固定 G 后，再在删去十链后的 684 条可用路径上重建 H2 的 31 顶点基例。最初分别为候选找到的首个基例有公共顶点，未被当作联合相容证据。参数发现使用记录稳定弦；固定显式基例后，一般递推不读取目标。

由此得到任意 \(n\ge6\) 的十一链族，共覆盖

\[
\boxed{9n^2-16n-17+((n-1)^2+4)+((n-1)^2+6)
=11n^2-20n-5}
\]

个顶点。六至九阶覆盖数为 271、394、539、706，仍不是完整路径分解。证明见 [`成果.md`](成果.md) 第 25 节，见证见 `eleven-chains.json`。

### 2.18 已证明：q＝1 链割集、联合修改 S 与任意阶相容十二链族

第二十二轮补上当前稳定 b＝0 序列的 q＝1 缺口。新链 J 有

\[
T^J_n=[n+1,0,n-3]_2,
\qquad
(m,L,r)=(1,(n-1)^2+2,n-2),
\qquad n\ge6,
\]

对应稳定分拆 \(\lambda=(1^{n-2})\)。在删去十一链后的 653 条六阶可用路径上，独立回溯重建其 27 顶点基例，面积依次为 \(1,\ldots,27\)。

若保留原 diagonal 稳定缺链 S，则 J 的每条 NDN 线性扩展都必与 S 相交。原因是：加入第 \(n-1\) 个第 0 行根时，若已加入 k 个第 2 行根，当前顶点被迫为

\[
R_k=[n,1,k,n-4-k]_3\quad(0\le k\le n-4),
\qquad R_{n-3}=[n,1,n-3]_2,
\]

而这些恰是原 S 延拓的最后 \(n-2\) 个顶点。这是任意阶链割集定理，不是“其他区间分配不存在”的证明。

联合分配时，把 S 的唯一第 1 行根延迟到首个第 2 行根之后。相对原 S，每阶延拓只删去 \(V_0=[n,1,0,n-4]_3\)，新增 \(A^\sharp=[n,0,2,n-5]_3\)，其余字保留；J 使用通用 021。二者的 X 段由 c＝0 与修改 S 分开，W 段及链顶由首段 \(n+1\) 分开。新增字与其他旧族也由首段和 c 坐标排除，故得到任意 \(n\ge6\) 的十二链族，共覆盖

\[
\boxed{11n^2-20n-5+((n-1)^2+2)=12n^2-22n-2}
\]

个顶点。六至九阶覆盖数为 298、432、590、772，仍不是完整分解。七阶穷举 J 的全部 330 条、S 的全部 2310 条区间；避开其余十链后仍有 16254 个联合可行对，所选一般规则对为其中之一。证明见 [`成果.md`](成果.md) 第 26 节，见证见 `twelve-chains.json`。

### 2.19 已证明：两E面积判据、伴随稳定链与任意阶相容十四链族

第二十三轮首先得到任意合法两 E 字的显式公式

\[
\boxed{\operatorname{area}([a,b,d]_2)=n^2-3-b-2d.}
\]

因此合法滑动 \([a,b,d]_2\mapsto[a-1,b+2,d-1]_2\) 保持面积。若两 E 链顶实现稳定参数 \((m,L,r)\)，则必有

\[
\boxed{b+2d=2r+m-3,\qquad a=2n-2-b-d.}
\]

这把稳定链顶的搜索转化为线性丢番图条件。

对最大部分为 2 的分拆 \(\lambda=(2,1^{r-2})\)，q＝2、3 的伴随链顶为

\[
K_n^{(q)}=[n+q-1,1,n-q-2]_2,
\qquad
(m,L,r)=(2,(n-1)^2+2q-2,n-q-1).
\]

由于这两个顶部原分别位于 G、H2 的六阶基例内部，本轮联合重排了 G／K2 与 H2／K3 两对基例。K2 使用新根顺序 \(0^{a-3}2_1 1 0^2 2_{\rm rest}\)，K3 使用通用 210。显式 N 块比较和交叉前缀归纳给出任意 \(n\ge6\) 的十四链族，覆盖

\[
\boxed{14n^2-26n+6}
\]

个顶点；六至九阶覆盖数为 354、510、694、906。六阶完整稳定区的 12 个猜想 string 中已实现 8 个；其余四个仅保存单独可行基例和一般顶部公式，未宣称联合构造。证明见 [`成果.md`](成果.md) 第 27 节，见证见 `fourteen-chains.json`。

### 2.20 已证明：根数坐标、canonical基例与完整主伴随序列

第二十四轮把 K2／K3 的伴随构造扩展为所有 q 的指定序列。统一链顶和参数为

\[
K_n^{(q)}=[n+q-1,1,n-q-2]_2,
\qquad
(m,L,r)=(2,(n-1)^2+2q-2,n-q-1),
\]

对应分拆 \(\lambda=(2,1^{r-2})\)，其中 \(r=n-q-1\)。

对 \(b=1\) 的两 E NDN 区间，令 x、y、z 为三条根行已经加入的根数，则当前字完全由 \((x,y,z)\) 决定。例如 \(z<d\) 时，字为

\[
[1+x,a-1-x,1+z,d-1-z]_3\quad(y=0),
\]

\[
[1+x,a-x,z,d-1-z]_3\quad(y=1).
\]

由此得到 K3 的一字延迟：相对原 210，每阶只删去 \([2,n+1,n-5]_2\)，加入 \([3,n-1,n-4]_2\)，恰好解除 K3 与 K4＝210 的唯一冲突。K4 使用 210，所有 q≥5 使用统一 102 闭式。

新的任意阶 canonical 基例从

\[
NNENEE(NE)^{n-3}
\]

出发，按显式列下降根顺序生长，具有 \(n^2-7\) 个顶点、面积 \(2,\ldots,n^2-6\)，链顶为 \([2n-4,1,1]_2\)。当 \(n=q+3\) 时，它正好是 \(K^{(q)}\) 的最小阶基例。

采用“K3 延迟、K4 八阶引入、K5 九阶引入、q≥6 在 \(q+3\) 阶使用 canonical 基例”的错峰规则，并结合 NE／NN 前缀归纳和 N 块坐标比较，得到：

- 六、七阶各 14 条两两不相交饱和链，八阶 15 条；
- 任意 \(n\ge9\) 有 \(\boxed{n+8}\) 条，指定主伴随序列 q＝1至 \(n-3\) 全部出现；
- 九阶起覆盖顶点数精确为
  \[
  \boxed{n^3+7n^2-20n+6}.
  \]

六至十阶覆盖数依次为 354、510、749、1122、1506。这里的“完整”只指指定分拆序列 \((2,1^{r-2})\)，不包括其他具有相同最大部分的分拆所带来的额外重数。U2、M3、M4 仍未联合解决，新链族也不是完整稳定区或完整路径分解。证明见 [`成果.md`](成果.md) 第 28 节，见证见 `companion-sequence.json`。

### 2.21 已证明：U2联合重分配、第二重数与任意阶n＋9链族

第二十五轮首先把三行根区间的根数坐标推广到任意 b。若第 0、1、2 行已分别加入 x、y、z 个根，则当 \(z<d\) 时当前字为

\[
\boxed{[1+x,a-1-x+y,b-y+z,d-1-z]_3,}
\]

当 \(z=d\) 时为 \([1+x,a-1-x+y,b-y+d]_2\)。该引理不依赖所选根序。

新加入的 U2 链顶和参数为

\[
\boxed{U2_n=[n-2,5,n-5]_2,\qquad(m,L,r)=(2,(n-1)^2,n-2),\quad n\ge6.}
\]

它实现 \(\lambda=(2,2,1^{r-4})\)，与修改 S 具有相同参数但实现第二个指定分拆；只有六阶才简写为 \((2,2)\)。六阶 25 顶点基例在 570 条可用路径上以 25 个 DP 状态独立重建。

固定第24轮链族时，七至九阶全部首根为 \((0,1)\) 的 U2 根序都不可行。本轮改为联合重分配 K3，并更换 K4／K5 的八／九阶基例。七阶穷举得到 140 个 K3 候选、368 个 U2 候选和 6620 个联合可行对；新 K4／K5 分别在最终占用补集的 12127／47506 条可用路径上，以 73／124 个状态重建。九阶起 K3 与 U2 使用显式统一根序和 N 块闭式，K4／K5 的后续 210／102 尾部及 q≥6 canonical 链不变。

由逐段 N 块比较、NE／NN 前缀归纳和 canonical 新基例排除，得到：

- 六、七阶各 15 条两两不相交饱和链，八阶 16 条；
- 任意 \(n\ge9\) 有 \(\boxed{n+9}\) 条，保留完整主伴随序列并额外加入 U2；
- 覆盖数依次为
  \[
  \boxed{15n^2-28n+7\ (n=6,7),\qquad16n^2-30n+14\ (n=8),}
  \]
  \[
  \boxed{n^3+8n^2-22n+7\ (n\ge9).}
  \]

六至十阶覆盖数为 379、546、798、1186、1587；三十阶有 39 链、33547 个顶点。六阶稳定区猜想的 12 个 string 已联合实现 9 个，剩余 M3_q1、M3_q2_parallel、M4_q1。九阶起新 K3 经过旧 M3_q2 候选顶，因此这不是可以直接追加旧 M3 基例的链族。所有最大部分为 2 的更多重数、完整稳定区、完整路径分解和自然 partner 仍未解决。证明见 [`成果.md`](成果.md) 第 29 节，见证见 `extra-multiplicity.json`。

### 2.22 可复现计算见证

| 内容 | 当前范围 | 性质 |
|---|---:|---|
| 局部移动与添加一个根理想 cell 的一致性 | \(n\le7\) 回归测试 | 一般定理的有限验证 |
| 完整路径级链分解 | \(n=2,3,4,5,6\) | 目标引导，逐系数匹配 |
| NE 前缀、NN 链顶的递归相容见证 | \(n=3,4,5,6\) | 锚点一般；完整覆盖仍是有限目标引导见证 |
| 锚定旧链的目标无关前缀相容流 | \(n=3\) 至 \(7\) | 七阶 18 链、692 路径；不是完整分解 |
| 稳定区完整参数的路径级链集合 | \(n=3\) 至 \(7\) | 2、4、7、12、19 链；互不相交，非任意阶证明 |
| 稳定区加首条边界链 | \(n=3\) 至 \(7\) | 三阶完整；四至七阶仍为部分链集合 |
| 两族 NDN 显式单链 | 一般构造；回归至 \(n=8\) | 任意阶单链，不自动给出链间相容性 |
| 对角特殊化决定的长度重数 | 题库全部 \(n\le9\) | 结构检查；高阶数据有来源限制 |
| 链起点 \(k=m+r\) 与高斯差分 | 当前 \(n=2\) 至 \(6\) 全部链 | 一般恒等式的有限见证回归 |
| 稳定区 Euler 起点计数与边界缺口 | 一般证明；\(n\le9\) 回归 | 不依赖条件性高阶目标 |
| 稳定区分拆公式 | 稳定区内与现有目标一致 | 猜想，不是一般证明 |
| 特殊化非唯一性 | \(n=6\) 两组不同替代见证 | 否定“几个特殊化足以唯一恢复” |
| Type B／Type C zeta、双射与 dinv／area | \(n=1\) 至 \(4\) | 已发表结构的有限复现；Type B dinv 公式仍只是候选 |
| Type C sweep＝zeta | \(n=1\) 至 \(4\) | 已发表定理的独立实现回归 |
| zeta 原像候选反例 | 一至五阶边际；主要联合反例在一至三阶 | 不含无效 DEN 输出；不声称穷尽所有统计量 |
| 山谷组件、缺陷、端点与 q-ballot 递推 | 一般证明；回归至 \(n=8\) | 44 个组件行、8788 条末步边数值复核 |
| 高斯组件整体位移 | 任意 \(n\ge4\) 无整数解 | 低阶系数一般证明；四至十阶独立回溯回归 |
| 历史高斯位移精确覆盖 | \(n=4\) 至 \(20\) 不可行 | 有限计算记录，现已被一般定理覆盖 |
| E 位置编码与低系数公式 | 一般证明；6917 字、45 个多项式回归 | 只排除组件整体平移，不排除全部 partner |
| 主链字形状、根顺序与 NE 递归 | 一般证明；回归至 \(n=10\) | 目标无关主链，不是完整分解 |
| 主链＋首条边界链 | 一般构造与不相交证明；\(n=3\) 至 \(8\) 路径见证 | 任意阶相容双链族，非完整覆盖 |
| 主链＋稳定缺链 | 一般构造与不相交证明；\(n=4\) 至 \(8\) 路径见证 | 任意阶相容双链族，非完整覆盖 |
| 原 diagonal 两族 NDN 链互相重叠 | \(n=4\) 至 \(8\) 分别重叠 1 至 5 顶点 | 不改链时不能并为三链族 |
| 主链＋混合边界链＋稳定缺链 | 一般构造与两两不相交证明；\(n=4\) 至 \(9\) 路径见证 | 任意阶相容三链族，覆盖 \(3n^2-4n+3\) 顶点，非完整覆盖 |
| 两条 NDN 延拓的闭式字公式 | 一般证明；饱和性回归至 \(n=20\) | 生成无需全路径枚举，有限回归不代替证明 |
| A 与原 diagonal B 的延拓重叠 | 一般闭式给出每阶两个公共顶点 | 延迟 B 的 \((1,n-2)\) 后消除该特定冲突 |
| A、修改 B 两条新 NDN 延拓 | 一般证明；饱和性回归至 \(n=20\) | 闭式与根坐标证书，无需读取新阶目标 |
| 主链＋混合边界链＋稳定缺链＋A＋修改 B | 一般构造与两两不相交证明；\(n=5\) 至 \(9\) 路径见证 | 任意阶相容五链族，覆盖 \(5n^2-8n-3\) 顶点，非完整覆盖 |
| 非稳定 C 的 diagonal NDN 延拓 | 一般证明；饱和性回归至 \(n=20\) | 参数 \((3,(n-1)^2-10,n+2)\)，不属于稳定区 |
| 主链＋混合边界链＋稳定缺链＋A＋修改 B＋C | 一般构造与两两不相交证明；\(n=6\) 至 \(9\) 路径见证 | 任意阶相容六链族，覆盖 \(6n^2-10n-12\) 顶点，非完整覆盖 |
| D、E 两条固定置换 NDN 延拓 | 一般证明；饱和性回归至 \(n=20\) | 闭式与根坐标证书；两条均为非稳定边界链 |
| 两条候选的七阶线性扩展穷举 | D：4620 个中 1585 个避开六链；E：1980 个中 364 个 | 只枚举两条固定 11 根区间，不是全链分类 |
| 主链＋混合边界链＋稳定缺链＋A＋修改 B＋C＋D＋E | 一般构造与两两不相交证明；\(n=6\) 至 \(9\) 路径见证 | 任意阶相容八链族，覆盖 \(8n^2-14n-26\) 顶点，非完整覆盖 |
| F 的六阶独立基例重建 | 746 个可用路径上的精确回溯；33 顶点、面积 \(1\) 至 \(33\) | 不复制旧分解路径；参数发现来源仍单独注明 |
| F 的通用 021 NDN 延拓 | 一般证明；饱和性回归至 \(n=20\)，闭式零交集附加回归至 \(n=30\) | 参数 \((1,(n-1)^2+8,n-5)\)，实现稳定分拆 \((1^{n-5})\) |
| 八链＋F | 一般构造与两两不相交证明；\(n=6\) 至 \(9\) 路径见证 | 任意阶相容九链族，覆盖 \(9n^2-16n-17\) 顶点，非完整覆盖 |
| G、H2 的顺序独立基例分配 | 依次在 713、684 条可用路径上重建 29、31 顶点基例 | 初始首个基例有交点，固定 G 后重新分配 H2；不复制旧链 |
| q＝2、3、4 的稳定 b＝0 序列 | 一般证明；42 行闭式回归、45 行稳定分拆回归 | 统一链顶、参数与 021 延拓；q＝4 即 F |
| 九链＋G＋H2 | 一般构造与两两不相交证明；\(n=6\) 至 \(9\) 路径见证 | 任意阶相容十一链族，覆盖 \(11n^2-20n-5\) 顶点，非完整覆盖 |
| 原 S 对 q＝1 区间的链割集 | 任意 \(n\ge7\) 一般证明；七阶 330 条线性扩展全部命中 | 只排除保留原 S 的分配，不排除联合修改或其他构造 |
| q＝1 基例与 S—J 联合区间分配 | 653 条可用路径上重建 27 顶点基例；七阶 330／2310 条区间穷举 | 避开其余十链后有 16254 个联合可行对；所选规则不读取目标 |
| 修改 S 的十一链＋J | 一般构造与两两不相交证明；\(n=6\) 至 \(9\) 路径见证，闭式回归至 \(n=30\) | 任意阶相容十二链族，覆盖 \(12n^2-22n-2\) 顶点，非完整覆盖 |
| 两 E 面积与滑动恒等式 | 任意合法两 E 字的一般证明；二至十二阶回归 | 稳定两 E 端点满足 \(b+2d=2r+m-3\)，不是链存在证明 |
| 修改 G／K2 与修改 H2／K3 联合基例 | 四次独立反向路径图 DP；六阶 91 对交集为空 | 旧基例被联合重排，不是复制旧分解 |
| 十二链＋K2＋K3 | 任意阶 N 块证明；六至九阶 56 条链见证，闭式回归至三十阶 | 任意阶相容十四链族，覆盖 \(14n^2-26n+6\) 顶点，非完整覆盖 |
| 三行根区间的根数坐标与 K3 一字延迟 | 任意阶证明；逐状态坐标与一字替换回归至三十阶 | 只改变指定区间，不倒改第 27 节原 K3 定理和历史反例 |
| canonical 列下降基例 | 任意 \(n\ge4\) 公式；四至三十阶根、面积、E 层和低 E 后缀回归 | 长度 \(n^2-7\)，链顶 \([2n-4,1,1]_2\)，无需搜索或目标系数 |
| K4／K5 独立基例重建 | 八阶 12176 可用路径、75 状态；九阶 47644 可用路径、102 状态 | 55／72 顶点基例；七阶 K4 搜索失败只促成错峰引入 |
| 修改十四链＋K4／K5／高q伴随链 | 任意阶 N 块与前缀证明；六至九阶 60 链、423 对路径见证，十至三十阶闭式回归 | 九阶起 \(n+8\) 链、覆盖 \(n^3+7n^2-20n+6\)；只完整实现指定 \((2,1^{r-2})\) 序列 |
| 任意 b 的三行根数坐标 | 任意阶证明；三至八阶 197 签名、13316 个坐标理想回归 | 第28节 b＝1 公式的推广，不依赖具体根序 |
| 固定第24轮族的全部 U2 首根01根序 | 七至九阶分别穷举 2520、27720、252252 个，零完全可行；最小交集 1、2、2 | 只说明固定旧族须修改，不是 U2 不存在证明 |
| U2／新K4／新K5基例独立重建 | 570／12127／47506 条可用路径；25／73／124 个 DP 状态 | 25／55／72 顶点；K4／K5 在最终占用补集中重新重建 |
| 七阶 K3／U2 联合分配 | 其余十三链后有 140／368 个候选，6620 个联合可行对 | 所选分段规则是其中之一；有限穷举不代替任意阶证明 |
| 重分配主伴随族＋U2 | 任意阶 N 块与前缀证明；六至九阶 64 链、483 对路径见证，十至三十阶闭式回归 | 九阶起 \(n+9\) 链、覆盖 \(n^3+8n^2-22n+7\)；新增 \((2,2,1^{r-4})\)，仍非完整稳定区 |
| 六阶稳定区当前状态 | 12 个猜想 string 中联合实现 9 个 | 剩余 \((3,23),(3,25),(4,21)\) 各一个 |
| 第23轮四个候选的历史单独基例 | 一般顶部公式；各有一条单独六阶基例 | U2 已在第25轮联合加入；其余三者及历史 240 次贪心失败不构成不存在证明 |
| 两 E NDN 区间的三行根链 | 一般证明；三至九阶 301 个签名、1806 个行块顺序回归 | 任意交错均合法；精确多重集计数，不提供旧链基例 |
| 通用 021／210 字闭式 | 一般证明；602 个签名闭式检查，D／E 特化至二十阶 | 与逐根局部覆盖实现一致，有限回归不代替证明 |
| 固定最左／最右 E successor | \(n=2,3,4\) 精确链长反例 | 三阶起偏离高斯强制长度，且有顶点合并 |
| 最大面积秩与强制链数 | \(n=2\) 至 \(6\) | 六阶为 56 对 58，秩下界不自动决定目标链数 |
| 经典统计量的 \(\Delta F=1\) 好边计数 | 24 组 zeta／统计量，\(n\le4\) | 全部在三阶以内低于必要链内边数 |

### 2.23 已排除的错误方向

- area 意义下统一以 \(n^2/2\) 为中心的普通对称链分解；
- 只按固定优先级选择一条出边的贪心链规则；
- Stump major index 的简单面积修正及有限线性组合；
- 简单的 Type A／Type B 块乘积递推；
- 只用 area 边际与对角特殊化贪心恢复字符串；
- 原样继承 Stump 各前缀块中的旧链，或对全部稳定链固定同一种字典序延拓；
- 只检查延拓之间碰撞而漏掉延拓与其他固定 NE 前缀的碰撞，或把换顶连通性当成合法 string 参数配对；
- 只保留相邻面积层的普通匹配而忽略链首尾配对；
- N 优先字典序配对、标准负本原拱双射和行支撑块缺陷；
- 把 zeta 原像上的普通逆序数、负项数、major、bounce、双原像比较量或带号 Coxeter 长度直接当作 partner；
- 只因 MAK／MAD 等统计量具有高斯边际，就断言其与 area 的联合分布正确；
- 把通用 \(L(n,n)\) 对称链分解、Type B 显式 dinv 公式或仿射 BFS 截断当成已证明定理；
- 要求 \(F=I+c_e\) 在所有山谷边和末步边都增加 1；这会退化为 area 平移；
- 继续寻找 \(F=I+c_e\) 的高斯组件整体位移：任意 \(n\ge4\) 已由低阶系数定理排除；但不得把该定理扩大为所有组件相关统计量或选择性拼接均不可能；
- 把高斯边际与好边总数足够当成无合并链，或把求解器不可行状态当作未经证明的一般定理；
- 把主链使用的“最右 E”局部规则直接当成全局 successor：例如 `NENENN` 与 `NENNEE` 都被送到 `NENNEN`，发生合并；固定规则三阶链长为 \([10,4,3,1,1,1]\)，而非高斯强制的 \([10,6,4]\)；
- 不改变区间顺序就把原 diagonal 两族 NDN 链并成三链族：它们有显式重叠；第十五轮已用“首根 diagonal、其余 row”的混合边界链解决这一特定冲突，但仍不是完整覆盖；
- 对第十六轮的 A、B 同时沿用原 diagonal 延拓：两条延拓每阶恰有两个统一形式的公共顶点；修改 B 的根延迟规则已解决这一特定冲突，但不能据此推断其他链自动相容；
- 对第十八轮的 D、E 沿用原 diagonal 延拓：七阶分别撞入 A／修改 B，以及修改 B／C；固定行置换后这一障碍消失。另一个 D 行序虽能单独避开六链，却与选定 E 共享 `NNENNENNNNNNNN`，说明逐链可行仍不等于联合相容；
- 把 \((0,1)\) 当成所有 NDN 线性扩展的强制首根：它只是保证 NN 尾部的充分选择；三行根链还允许其他首根，精确计数必须包含全部交错；
- 把“单顶点高面积基例在下一阶能避开八链”当成有效目标添链：第二十轮有 12 个这种有限局部候选，但单顶点参数不等于所需稳定弦；F 的有效基例是独立重建的 33 顶点链；
- 把分别重建的首个基例直接当成联合相容：第二十一轮初始 G、H2 基例有 24 个公共顶点；最终构造在固定 G 后重新分配 H2，并对 q＝2、3、4 给出统一任意阶证明；
- 把“保留原 S 时 q＝1 的六种行块乃至全部线性扩展均冲突”扩大为 q＝1 不可能：第二十二轮证明这是任意阶链割集，但联合延迟 S 的一个根即可解除该特定冲突，并得到十二链族；
- 固定旧基例后把“伴随链顶被占用”当成不存在，或把分别可行的基例当成联合分配：第二十三轮必须重排 G／K2、H2／K3 两对基例；其余四候选的 240 次贪心联合失败也只保存为有限搜索记录；
- 把通用 210 机械用于全部 q：相邻 q 会产生精确冲突；第二十四轮只延迟 K3 的一个根便解除 K3／K4 的特定冲突，并为 q≥5 改用 102，不能把初次冲突扩大为序列不存在；
- 把 K4 在七阶、固定旧链和若干前驱顺序下的动态规划失败当成不存在：最终构造在八阶引入 K4；六种单纯行块顺序的失败同样只筛查了那些规则；
- 把正向字典序得到的规则基例直接并入链族：它曾与主链大段相交；最终使用反向探索所揭示、随后独立证明的列下降 canonical 公式；
- 把九阶起指定主伴随序列 \((2,1^{r-2})\) 的完整误写为“所有最大部分为 2 的分拆重数已完整”，或把 \(n+8\) 条链误写为完整稳定区／完整路径分解；
- 把固定第24轮链族时全部 U2 根序不可行误写成 U2 不存在：第25轮联合重分配 K3 和 K4／K5 基例后已构造成功；中间“每阶最小交集都是1”的记录也已由重穷举纠正为 1、2、2；
- 把 U2 在一般阶的分拆 \((2,2,1^{r-4})\) 简写为六阶以外的 \((2,2)\)，或把加入第二个重数误写为所有最大部分为 2 的重数已完整；\(r\ge6\) 时还有 \((2,2,2)\) 等候选；
- 把九阶起新 K3 经过旧 M3_q2 候选顶当成 M3 不可能，或反过来假定旧 M3 基例可以直接追加；两者都需要新的联合分配结论；
- 把最新 \(n+9\) 条链误写为完整稳定区／完整路径分解，或用六至三十阶零交集替代第29节的任意阶证明；
- 把最大面积秩大小当成目标链数：六阶最大秩为 56 而目标链数为 58；
- 把目标引导的整数规划或整数流链覆盖当作自然统计量。

具体反例见 [`成果.md`](成果.md) 和 [`思维过程`](思维过程/)。

## 3. 仓库结构

```text
type-b-qt-catalan-area-partner/
├── README.md
├── LICENSE.md
├── 成果.md
├── research.py
├── recursive.py
├── defect.py
├── prefix_flow.py
├── stable_zone.py
├── zeta_maps.py
├── valley_components.py
├── shift_obstruction.py
├── principal_chains.py
├── triple_chains.py
├── five_chains.py
├── six_chains.py
├── eight_chains.py
├── nine_chains.py
├── eleven_chains.py
├── twelve_chains.py
├── fourteen_chains.py
├── companion_sequence.py
├── extra_multiplicity.py
├── two_e_intervals.py
├── requirements.txt
├── decompositions.json
├── decomposition-n5.json
├── recursive-decompositions.json
├── prefix-compatible-decompositions.json
├── stable-zone-decompositions.json
├── stable-boundary-decompositions.json
├── extension-boundary-analysis.json
├── zeta-counterexamples.json
├── valley-component-analysis.json
├── shift-obstruction.json
├── principal-chains.json
├── triple-chains.json
├── five-chains.json
├── six-chains.json
├── eight-chains.json
├── nine-chains.json
├── eleven-chains.json
├── twelve-chains.json
├── fourteen-chains.json
├── companion-sequence.json
├── extra-multiplicity.json
├── two-e-intervals.json
├── n6-specialization-nonuniqueness.json
├── specialization-nonuniqueness.json
├── data/
│   ├── README.md
│   └── polynomials.json
└── 思维过程/
    ├── 第01轮-2026-11-28.md
    ├── 第02轮-2026-11-28.md
    ├── 第03轮-2026-11-28.md
    ├── 第04轮-2026-11-28.md
    ├── 第05轮-2026-11-28.md
    ├── 第06轮-2026-11-28.md
    ├── 第07轮-2026-11-28.md
    ├── 第08轮-2026-11-28.md
    ├── 第09轮-2026-11-28.md
    ├── 第10轮-2026-11-28.md
    ├── 第11轮-2026-11-28.md
    ├── 第12轮-2026-11-28.md
    ├── 第13轮-2026-11-29.md
    ├── 第14轮-2026-11-29.md
    ├── 第15轮-2026-11-29.md
    ├── 第16轮-2026-11-29.md
    ├── 第17轮-2026-11-29.md
    ├── 第18轮-2026-11-29.md
    ├── 第19轮-2026-11-29.md
    ├── 第20轮-2026-11-29.md
    ├── 第21轮-2026-11-29.md
    ├── 第22轮-2026-11-29.md
    ├── 第23轮-2026-11-29.md
    ├── 第24轮-2026-11-29.md
    └── 第25轮-2026-11-29.md
```

- `成果.md`：独立、正式的当前成果说明与证明。
- `research.py`：路径、area、根理想、覆盖、字符串和链见证的基础复现代码。
- `recursive.py`：NE／NN 前缀区间、一般 E／N 引理、递归锚点和分组整数流求解器。
- `defect.py`：逆序数—缺陷、链起点、稳定区 Euler 计数、第二组非唯一性反例及已否决候选的无求解器复核。
- `prefix_flow.py`：固定 NE／NN 锚点、屏蔽其他固定前缀并施加共享顶点容量的目标无关紧凑流。
- `stable_zone.py`：两族 NDN 显式单链、稳定区与首条边界链的联合流、独立验证及旧非稳定链参数分析。
- `zeta_maps.py`：已发表 Type B／Type C zeta、Type C sweep、面积向量与 dinv 的统一实现，以及高斯边际、联合分布、带号长度和旧链拉回反例的断言回归；不含无效 DEN 实现。
- `valley_components.py`：固定 E 数组件、缺陷与端点公式、q-ballot 递推、末步拼接、经典统计量好边计数和历史有限高斯位移精确覆盖。
- `shift_obstruction.py`：E 位置编码、稳定低系数公式、任意 \(n\ge4\) 位移不可能证明的分支算术证书，以及不调用整数规划的独立低系数回溯。
- `principal_chains.py`：任意阶主链、精确字形状、根添加顺序、NE 递归、与 NDN 链的不相交验证，以及固定 successor、NDN 重叠和面积秩的精确反例。
- `triple_chains.py`：混合边界区间与原 diagonal 稳定区间的闭式字公式、无全路径枚举的三链生成器、根顺序交叉验证和三链路径见证复核。
- `five_chains.py`：A 与修改 B 的闭式 NDN 延拓、根坐标证书、原 diagonal B 的两交点反例、任意阶五链生成器及独立路径见证复核；五阶基例的发现来源单独注明。
- `six_chains.py`：非稳定 C 链的显式六阶基例、diagonal 闭式延拓、根坐标证书、任意阶六链生成器及独立路径见证复核；六阶基例的发现来源单独注明。
- `eight_chains.py`：D、E 的显式六阶基例、固定行置换闭式、七阶线性扩展穷举、备选规则精确反例、任意阶八链生成器及独立路径见证复核。
- `nine_chains.py`：F 的显式六阶基例、可用路径图独立回溯重建、单顶点候选的有限筛查、通用 021 延拓、稳定分拆回归、任意阶九链生成器及独立路径见证复核。
- `eleven_chains.py`：G、H2 的显式基例与顺序独立重建、q＝2／3／4 的统一链顶和 021 闭式、稳定分拆回归、任意阶十一链生成器及独立路径见证复核。
- `twelve_chains.py`：q＝1 的 J 基例独立重建、原 S 的任意阶割集字公式、七阶全部 J／S 线性扩展联合分配、修改 S 的一字替换、任意阶十二链生成器及独立路径见证复核。
- `fourteen_chains.py`：两 E 面积公式与稳定端点判据回归、G／K2 和 H2／K3 的联合基例重排、K2 新根顺序、K3 通用 210、任意阶十四链生成器、四个未联合候选及独立见证复核。
- `companion_sequence.py`：三行根区间的根数坐标、K3 一字延迟、K4／K5 完整基例与独立重建、任意阶 canonical 列下降基例、K4＝210 和 q≥5＝102 闭式、错峰引入、九阶起 \(n+8\) 链生成器及独立见证复核。
- `extra_multiplicity.py`：任意 b 根数坐标、K3 的再次联合重分配、U2 分段根序与 N 块闭式、U2／新K4／新K5 的最终占用补集独立重建、固定旧族 U2 根序穷举、七阶联合可行对穷举、九阶起 \(n+9\) 链生成器及独立见证复核。
- `two_e_intervals.py`：任意合法两 E NDN 上端的三行根链、精确线性扩展计数、六种行块顺序、通用 021／210 闭式及独立子集动态规划复核。
- `decompositions.json`：早期 \(n=2,3,4\) 的完整路径级链见证。
- `decomposition-n5.json`：早期 \(n=5\) 的完整路径级链见证。
- `recursive-decompositions.json`：使用统一递归基例的 \(n=2\) 至 \(n=6\) 完整见证；含六阶 924 路径、58 链。
- `prefix-compatible-decompositions.json`：三至七阶锚定旧链的相容延拓，七阶 18 链、692 路径；不是完整分解。
- `stable-zone-decompositions.json`：三至七阶完整稳定区参数的路径级链集合，分别为 2、4、7、12、19 链。
- `stable-boundary-decompositions.json`：稳定区加首条边界链；三阶完整，四至七阶仍为部分链集合。
- `extension-boundary-analysis.json`：旧非稳定链原样延拓的参数包含关系与剩余链计数；七阶只作条件性核对。
- `zeta-counterexamples.json`：两套 zeta 的一至四阶验证、二阶完整表，以及负项缺陷、major／bounce、MAK／MAD、双原像、带号长度和旧链拉回的机器可读反例。
- `valley-component-analysis.json`：组件定理回归、8 组小阶高斯位移解、四至二十阶历史不可行记录及 24 组经典统计量好边计数。
- `shift-obstruction.json`：位置编码回归、低系数公式检查、四至二十阶全部分支矛盾算术，以及四至十阶独立截断回溯无解证书。
- `principal-chains.json`：三至八阶两组双链族的完整路径列表、主链回归、NE 形状检查、NDN 重叠、固定 successor 失败链长和面积秩诊断；构造与验证均不读取目标系数。
- `triple-chains.json`：四至九阶三链族的完整路径列表、至二十阶的闭式延拓饱和性回归，以及与原根理想算法的逐字等价检查；所有构造均不读取目标系数。
- `five-chains.json`：五至九阶五链族的完整路径列表、至二十阶的 A／修改 B 闭式延拓回归、原 diagonal B 的精确重叠反例及五链十对交集复核；一般递推不读取目标系数。
- `six-chains.json`：六至九阶六链族的完整路径列表、至二十阶的 C 闭式延拓回归及六链十五对交集复核；一般递推不读取目标系数。
- `eight-chains.json`：六至九阶八链族的完整路径列表、七阶两条区间的全部线性扩展计数、备选规则反例、至二十阶的 D／E 闭式回归及八链二十八对交集复核；一般递推不读取目标系数。
- `nine-chains.json`：F 基例的独立重建报告、12 个单顶点局部候选的有限筛查、六至九阶九链完整路径列表、至二十阶的稳定分拆与 F 闭式回归及九链三十六对交集复核；一般递推不读取目标系数。
- `eleven-chains.json`：G、H2 的顺序基例重建报告、q＝2／3／4 的稳定分拆和闭式回归、六至九阶十一链完整路径列表及五十五对交集复核；一般递推不读取目标系数。
- `twelve-chains.json`：J 基例重建、原 S 割集与七阶联合区间精确计数、稳定分拆和闭式回归、六至九阶十二链完整路径列表及六十六对交集复核；一般递推不读取目标系数。
- `fourteen-chains.json`：四条联合重排基例的独立重建、两 E 面积与端点公式、K2／K3 闭式和根坐标、六至九阶十四链完整路径及九十一对交集复核，以及四个仅单独可行的稳定候选基例；一般递推不读取目标系数。
- `companion-sequence.json`：K4／K5 基例独立重建、canonical 基例四至三十阶回归、主伴随参数与逐状态根坐标、K3 一字替换、六至九阶 60 条链和 423 对零交集，以及十至三十阶闭式不相交回归；一般递推不读取目标系数。
- `extra-multiplicity.json`：任意 b 坐标回归、固定旧族 U2 全部根序和最小交集、七阶 K3／U2 联合穷举、三条基例的最终独立重建、六至九阶 64 条链和 483 对零交集，以及十至三十阶闭式回归；U2 实现指定第二分拆重数，不读取目标系数。
- `two-e-intervals.json`：三至九阶 301 个合法签名的根集、六种行块顺序和两种通用闭式回归，七条既有链顶的独立线性扩展计数，以及 D／E 特化至二十阶的复核。
- `n6-specialization-nonuniqueness.json`：直接分解与第一组替代 string 见证。
- `specialization-nonuniqueness.json`：以 11 删 11 加记录的第二组替代见证；与原分解共享 47 条，保留两个边际和高斯专门化，但完整多项式不同。
- `思维过程/`：按研究任务整理的逐轮实验、错误、修正与反例。

早期交互没有保留可靠的逐轮时间戳，因此第一至十二轮思维过程文档按技术任务重组，其文件名使用 **2026-11-28 的归档日期**，不是对每项实验实际发生时间的断言；第十三至二十五轮文件名使用实际归档日期 2026-11-29。

## 4. 复现方法

建议使用 Python 3.12。安装依赖：

```bash
python3 -m pip install -r requirements.txt
```

在仓库根目录运行以下命令。

### 覆盖图与两类边数

```bash
python3 research.py covers --polynomials data/polynomials.json --n 7
```

程序逐路径检查局部移动与根理想添加一个 cell 的一致性，并分别核对末步边、山谷边和总边数。

### 路径级链见证

```bash
python3 research.py verify \
  --polynomials data/polynomials.json \
  --decompositions decompositions.json

python3 research.py verify \
  --polynomials data/polynomials.json \
  --decompositions decomposition-n5.json

python3 recursive.py verify \
  --polynomials data/polynomials.json \
  --decompositions recursive-decompositions.json
```

最后一条命令验证统一的递归基例、六阶 924 路径／58 链，以及 \(n=3\) 至 \(n=6\) 的 NE 前缀与 NN 链顶锚点。

### 前缀区间与一般 E／N 引理

```bash
python3 recursive.py prefixes --max-n 8
python3 recursive.py lemma --max-n 8
```

一般结论来自文档证明；上述命令只做有限回归。重新搜索六阶目标引导见证可运行：

```bash
python3 recursive.py solve --n 6 --time-limit 60 --save repro-n6.json
```

只有重新求解使用 OR-Tools；读取和验证已有见证不需要调用求解器。七阶**完整目标引导模型**曾因资源限制被系统终止，没有保存完整七阶结果；第十轮的前缀与稳定区部分链模型是另一类结果，不能据此宣称完整七阶分解。

### 前缀相容流、NDN 递归与稳定区链集合

```bash
python3 prefix_flow.py verify \
  --witness prefix-compatible-decompositions.json

python3 stable_zone.py recursion --max-n 8
python3 stable_zone.py verify --witness stable-zone-decompositions.json
python3 stable_zone.py verify --witness stable-boundary-decompositions.json
python3 stable_zone.py verify --witness stable-boundary-decompositions.json \
  --polynomials data/polynomials.json
```

上述验证不调用求解器；带目标文件的命令只做构造后参数子集核对。重新求解可运行：

```bash
python3 prefix_flow.py solve --max-n 7 --time-limit 120 \
  --save prefix-compatible-decompositions.json

python3 stable_zone.py solve --max-n 7 --time-limit 120 \
  --endpoint-time-limit 10 --save stable-zone-decompositions.json

python3 stable_zone.py solve --max-n 7 --time-limit 120 \
  --endpoint-time-limit 10 --include-boundary \
  --save stable-boundary-decompositions.json
```

这些 `solve` 命令不接收目标文件。它们使用 SciPy／HiGHS 和旧链见证，仍只产生有限链集合，不是自然统计量。旧非稳定链延拓与剩余参数的目标读取分析单独运行：

```bash
python3 stable_zone.py analysis --max-n 7 \
  --polynomials data/polynomials.json --save extension-boundary-analysis.json
```

### 字符串结构与稳定区检查

```bash
python3 research.py strings --polynomials data/polynomials.json
python3 defect.py stable --max-n 9
```

第二条命令直接枚举分拆，检验稳定区起点计数、\(k=n\) 的全分拆高斯差分以及唯一边界缺口，其计算和断言不使用七至九阶条件性目标。

### 逆序数—缺陷、链起点与候选反例

```bash
python3 defect.py all --max-n 6
python3 defect.py starts --max-n 6
python3 defect.py single-cell --max-n 6
```

`all` 同时回归二至六阶链起点、单 cell 有限规律、稳定区计数、六阶非唯一性，以及字典序、负本原拱和行支撑块三个已否决候选。单 cell 公式只代表现有见证，不是一般定理。

### 六阶非唯一性见证

```bash
python3 research.py nonuniqueness --polynomials data/polynomials.json
python3 defect.py nonunique
```

第一条命令复核第一组替代见证；第二条无需求解器，按显式 11 删 11 加关系复核第二组。两个替代组均有 58 条 string，保留各自声明的边际、对角／高斯特殊化和 \(q,t\) 对称性，但都与完整目标不同；它们彼此也不同。

### Type B／Type C zeta、sweep 与候选反例

```bash
python3 zeta_maps.py verify --max-n 4
python3 zeta_maps.py counterexamples \
  --polynomials data/polynomials.json \
  --decompositions recursive-decompositions.json \
  --save zeta-counterexamples.json
```

第一条命令复核一至四阶双射、dinv／area 和 Type C sweep＝zeta；第二条命令重建精确反例库。程序不调用求解器，也不使用七至九阶条件性目标。旧链拉回只诊断既有目标引导链，不能用于证明其他链族不存在。早期有缺陷的 DEN 临时代码及其输出均已排除，不在正式复现结论中。

### 山谷组件、q-ballot 与拼接位移

```bash
python3 valley_components.py verify --max-n 8
python3 valley_components.py analyze \
  --polynomials data/polynomials.json \
  --max-shift-n 20 --max-good-edge-n 4 \
  --save valley-component-analysis.json
```

第一条命令回归组件定理和末步拼接公式；第二条命令重建小阶位移解、四至二十阶历史精确覆盖结果和经典统计量好边计数。组件定理有文档证明；第二条中的位移排除仍按有限计算保存。经典好边计数读取低阶目标以计算必要链内边数，但不构造目标引导链。

### 任意阶高斯位移不可能定理

```bash
python3 shift_obstruction.py verify --max-a 8 --max-n 16
python3 shift_obstruction.py analyze \
  --max-branch-n 20 --max-backtrack-n 10 \
  --save shift-obstruction.json
```

第一条命令重构 E 位置编码并核对低系数公式与四至二十阶分支矛盾；第二条命令另用纯 Python 回溯独立检查四至十阶的截断系数方程。两条命令都不读取目标链、不调用整数规划。一般结论来自 [`成果.md`](成果.md) 第 17 节的完整分支证明，回溯只是有限回归。

### 任意阶主链与相容双链族

```bash
python3 principal_chains.py verify --max-n 8
python3 principal_chains.py analyze \
  --max-n 8 --save principal-chains.json
python3 principal_chains.py verify-witness \
  --witness principal-chains.json
```

第一条命令回归主链至 \(n=10\)，检查 NE 形状保持、NDN 不相交、两族 NDN 链的有限重叠、固定 successor 反例和面积秩诊断。第二条生成三至八阶路径级双链见证，第三条独立逐边复核 6 个阶数记录中的 22 条链。所有构造和验证均不读取目标系数，也不调用求解器；一般结论来自 [`成果.md`](成果.md) 第 18 节，有限回归不能替代该证明。

### 混合根顺序与相容三链族

```bash
python3 triple_chains.py verify --max-n 9 --formula-max-n 20
python3 triple_chains.py analyze \
  --max-n 9 --formula-max-n 20 --save triple-chains.json
python3 triple_chains.py verify-witness \
  --witness triple-chains.json
```

第一条命令验证闭式延拓、与原根理想算法的等价性及四至九阶三链不相交；第二条保存路径级见证，第三条独立复核 6 个阶数记录中的 18 条链。闭式生成不需要全路径枚举；只有根顺序交叉验证和合法性回归枚举有限阶路径。一般结论来自 [`成果.md`](成果.md) 第 19 节，三链族不是完整分解。

### 两条新 NDN 链与相容五链族

```bash
python3 five_chains.py verify --max-n 9 --formula-max-n 20
python3 five_chains.py analyze \
  --max-n 9 --formula-max-n 20 --save five-chains.json
python3 five_chains.py verify-witness \
  --witness five-chains.json
```

第一条命令验证 A／修改 B 的闭式延拓、逐根等价、原 diagonal B 的冲突及五至九阶五链不相交；第二条保存路径级见证，第三条独立复核 5 个阶数记录中的 25 条链。闭式生成不需要全路径枚举，也不读取目标或调用求解器。一般结论来自 [`成果.md`](成果.md) 第 20 节；五链族只覆盖 \(5n^2-8n-3\) 个顶点，不是完整分解。

### 非稳定 C 链与相容六链族

```bash
python3 six_chains.py verify --max-n 9 --formula-max-n 20
python3 six_chains.py analyze \
  --max-n 9 --formula-max-n 20 --save six-chains.json
python3 six_chains.py verify-witness \
  --witness six-chains.json
```

第一条命令验证 C 的闭式延拓、逐根等价及六至九阶六链不相交；第二条保存路径级见证，第三条独立复核 4 个阶数记录中的 24 条链。闭式生成不需要全路径枚举，也不读取目标或调用求解器。一般结论来自 [`成果.md`](成果.md) 第 21 节；六链族只覆盖 \(6n^2-10n-12\) 个顶点，不是完整分解。

### 固定根置换与相容八链族

```bash
python3 eight_chains.py verify --max-n 9 --formula-max-n 20
python3 eight_chains.py analyze \
  --max-n 9 --formula-max-n 20 --save eight-chains.json
python3 eight_chains.py verify-witness \
  --witness eight-chains.json
```

第一条命令穷举 D、E 两条七阶区间的全部线性扩展，验证所选闭式、逐根等价、备选规则反例及六至九阶八链不相交；第二条保存路径级见证，第三条独立复核 4 个阶数记录中的 32 条链。闭式生成不需要全路径枚举，也不读取目标或调用求解器。一般结论来自 [`成果.md`](成果.md) 第 22 节；八链族只覆盖 \(8n^2-14n-26\) 个顶点，不是完整分解。

### 任意两 E NDN 区间的三行根链

```bash
python3 two_e_intervals.py verify --max-n 9 --formula-max-n 20
python3 two_e_intervals.py analyze \
  --max-n 9 --formula-max-n 20 --save two-e-intervals.json
```

程序检查三至九阶 301 个合法签名的根差集、六种行块顺序及 021／210 通用闭式，并对 A、B、C、D、E、H、S 的七阶区间另做独立子集动态规划计数。一般结论来自 [`成果.md`](成果.md) 第 23 节；这些回归不构造旧链基例，也不增加八链覆盖数。

### 独立稳定 F 基例与相容九链族

```bash
python3 nine_chains.py verify --max-n 9 --formula-max-n 20
python3 nine_chains.py analyze \
  --max-n 9 --formula-max-n 20 --save nine-chains.json
python3 nine_chains.py verify-witness \
  --witness nine-chains.json
```

第一条命令独立重建 F 的六阶 33 顶点基例，复核单顶点候选筛查、稳定分拆、通用 021 延拓及六至九阶九链不相交；第二条保存见证，第三条独立复核 4 个阶数记录中的 36 条链。一般结论来自 [`成果.md`](成果.md) 第 24 节。九链只覆盖 \(9n^2-16n-17\) 个顶点，不是完整分解；稳定分拆公式与完整目标的任意阶关系仍未证明。

### 稳定 q-序列与相容十一链族

```bash
python3 eleven_chains.py verify --max-n 9 --formula-max-n 20
python3 eleven_chains.py analyze \
  --max-n 9 --formula-max-n 20 --save eleven-chains.json
python3 eleven_chains.py verify-witness \
  --witness eleven-chains.json
```

第一条命令顺序重建 G、H2 的基例，复核 q＝2、3、4 的统一闭式、稳定分拆及六至九阶十一链不相交；第二条保存见证，第三条独立复核 4 个阶数记录中的 44 条链。一般结论来自 [`成果.md`](成果.md) 第 25 节。十一链只覆盖 \(11n^2-20n-5\) 个顶点，不是完整分解；有限首次命中搜索后没有更多候选，不等于数学不存在。

### 原 S 割集、联合修改与相容十二链族

```bash
python3 twelve_chains.py verify --max-n 9 --formula-max-n 20 --disjointness-max-n 30
python3 twelve_chains.py analyze \
  --max-n 9 --formula-max-n 20 --save twelve-chains.json
python3 twelve_chains.py verify-witness \
  --witness twelve-chains.json
```

第一条命令独立重建 J 的六阶基例，穷举七阶 330 条 q＝1 区间和 2310 条 S 区间，复核原 S 割集、联合分配计数、两条新闭式及六至九阶十二链不相交，并追加十至三十阶闭式回归；第二条保存见证，第三条独立复核 4 个阶数记录中的 48 条链。一般结论来自 [`成果.md`](成果.md) 第 26 节。十二链只覆盖 \(12n^2-22n-2\) 个顶点，不是完整分解；原 S 的割集不排除联合修改，七阶穷举也不代替任意阶证明。

### 两E恒等式、伴随链与相容十四链族

```bash
python3 fourteen_chains.py \
  --max-n 9 --formula-max-n 30 --closed-max-n 30
python3 fourteen_chains.py --verify fourteen-chains.json
```

第一条命令联合重建修改 G／K2 与修改 H2／K3 的六阶基例，复核两 E 面积公式、稳定端点判据、K2／K3 闭式和根坐标，保存六至九阶十四链见证，并执行十至三十阶闭式回归；第二条独立复核 4 个阶数记录中的 56 条链及四个未联合候选基例。一般结论来自 [`成果.md`](成果.md) 第 27 节。十四链只覆盖 \(14n^2-26n+6\) 个顶点，不是完整分解；四个剩余候选不计入十四链定理。

### 根数坐标、canonical基例与完整主伴随序列

```bash
python3 companion_sequence.py \
  --max-n 9 --formula-max-n 30 --closed-max-n 30
python3 companion_sequence.py --verify companion-sequence.json
```

第一条命令独立重建 K4／K5 基例，逐状态复核根数坐标和 102／210 闭式，检查 canonical 基例、K3 一字替换、错峰引入及六至九阶完整路径见证，并执行十至三十阶闭式不相交回归；第二条独立复核 4 个阶数记录中的 60 条链、423 对交集和 27 个 canonical 基例。构造和验证均不读取目标系数，也不调用求解器。一般结论来自 [`成果.md`](成果.md) 第 28 节；九阶起 \(n+8\) 条链只完整实现指定 \((2,1^{r-2})\) 序列，不是完整稳定区或完整路径分解。

### 任意b坐标、U2第二重数与n＋9链族

```bash
python3 extra_multiplicity.py \
  --max-n 9 --formula-max-n 30 --closed-max-n 30
python3 extra_multiplicity.py --verify extra-multiplicity.json
```

第一条命令穷举固定第24轮族在七至九阶的全部首根01 U2 根序和七阶 K3／U2 联合可行对，独立重建三条新基例，复核任意 b 坐标、K3／U2 闭式和六至九阶完整路径见证，并执行十至三十阶闭式回归；第二条独立复核 64 条链、2909 个路径顶点和 483 对交集。构造和验证均不读取目标系数，也不调用求解器。一般结论来自 [`成果.md`](成果.md) 第 29 节；有限穷举和零交集回归不代替任意阶证明，U2 的加入也不完成其他最大部分为 2 的重数。

## 5. 数据可信度边界

| 阶数 | 当前使用方式 | 边界 |
|---|---|---|
| \(n=1\) | 循环 \(B_1=C_2\) 公式 | 题库记录 |
| \(n=2,3,4\) | Stump Appendix A 表格 | 公开文献记录 |
| \(n=5,6\) | 题库记录的直接计算结果 | 缺少独立复现所需的原始计算记录 |
| \(n=7,8,9\) | 条件性 SL2-string 补全 | 不能视为无条件独立真值 |

详细来源说明见 [`data/README.md`](data/README.md)。本仓库中的程序验证的是所提交见证与所给目标之间的一致性，不会把目标本身的来源假设“验证消失”。

## 6. 尚未解决的核心问题

1. 找到不读取目标系数的可逆饱和链匹配或等价自然统计量。
2. 证明该匹配在任意 \(n\) 上划分全部 Type B 路径。
3. 证明链自动具有目标要求的 \((m,L)\) 与中心缺陷 \(r\)。
4. 把三至七阶稳定区路径级链见证提升为任意 \(n\) 的构造，并生成其余边界新链。

任意 \(n\ge4\) 的高斯组件整体位移无解猜想已被证明，下一阶段不再搜索 \(c_e\)。第十四至十六轮依次得到双链族、三链族和五链族，随后逐轮扩展至八链、九链和十一链。第二十二轮通过联合修改得到十二链族，第二十三轮加入 K2、K3 并得到十四链族。第二十四轮证明根数坐标引理和 canonical 任意阶基例，利用 K3 一字延迟、K4＝210、q≥5＝102 及错峰引入，把指定主伴随序列 \((2,1^{r-2})\) 的全部 q 成员纳入同一相容族；九阶起有 \(n+8\) 条链。第二十五轮把坐标推广到任意 b，联合重分配 K3 和 K4／K5 基例后加入 U2，实现 \((2,2,1^{r-4})\) 的第二重数；九阶起有 \(n+9\) 条链，覆盖 \(n^3+8n^2-22n+7\) 个顶点。下一优先级是对剩余 M3_q1、M3_q2_parallel、M4_q1 做真正联合回溯和旧链重分配，并处理 \((2,2,2)\) 等其他最大部分为 2 的分拆重数；新 K3 已占用旧 M3_q2 顶部，不能直接追加旧候选。不能退回只从旧完整分解复制候选，也不能把 240 次贪心失败或固定族 U2 穷举失败当成不存在。固定 successor 仍不能当成匹配，新链族也不能当成完整覆盖。任何候选必须先满足无合并，再检查字符串参数；不会以更多目标引导覆盖或近义字统计量枚举代替这一核心突破，也不会把通用 \(L(n,n)\) SCD 猜想当作已知引理。

## 7. 参考文献

- Christian Stump, *\(q,t\)-Fuß-Catalan numbers for finite reflection groups*, Journal of Algebraic Combinatorics 32 (2010). DOI: <https://doi.org/10.1007/s10801-009-0205-0>。
- Lingxi Lu, *Type-B \(q,t\)-Catalan Numbers and Binomial Coefficients*, 2019。
- James Haglund, *The \(q,t\)-Catalan Numbers and the Space of Diagonal Harmonics*, AMS University Lecture Series 41, 2008。
- Robin Sulzgruber、Marko Thiel, *Type C parking functions and a zeta map*, <https://arxiv.org/abs/1411.3885>。
- Robin Sulzgruber、Marko Thiel, *On parking functions and the zeta map in types B, C and D*, <https://arxiv.org/abs/1609.03128>。
- Victor Reiner、Dennis Stanton, *\((q,t)\)-analogues and \(GL_n(\mathbb F_q)\)*，矩形内分拆的 cell 权重仅作文献结构检查。
- Greene–Kleitman 布尔格对称链括号规则说明，<https://combos.org/chains>；不将其视为一般 \(L(n,n)\) SCD。
- qtBench，Type B \(q,t\)-Catalan Area Partner 题目及随附数据来源说明。

## 8. 许可证与公开说明

本仓库是研究日志与计算 companion，不是完成证明的公告。覆盖与计数结果在未经系统文献查新前不宣称“首次发现”。

除 `data/polynomials.json` 等已注明来源的第三方材料外，本仓库原创文档、代码与见证数据采用 **Creative Commons Attribution–ShareAlike 4.0 International（CC BY-SA 4.0）**，全文见 [`LICENSE.md`](LICENSE.md)。许可证文本与 [`ResistanceYX/idea-tree`](https://github.com/ResistanceYX/idea-tree) 当前使用的 `LICENSE.md` 一致。

第三方材料的权利与许可仍以其原始来源为准，本仓库不对其另行主张版权。

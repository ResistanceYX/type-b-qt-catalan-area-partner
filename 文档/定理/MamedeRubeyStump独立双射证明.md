# 第188节：Mamede 双射的 Rubey–Stump 唯一性证明与坐标接口

## 188.1 本轮问题、来源与依赖分层

第181轮证明：Mamede 所印逆构造在合法 NC 输入上的首项形式值可以是非根 \(2e_4\)，因而所印“输出为根序反链”的全称断言存在任意阶反例。这个结果切断了原证明闭合所依赖的一条具体路径，却没有否定正向映射的双射命题。

本轮只处理一个结构问题：Mamede 所声称的“与 Rubey–Stump 双射一致”，能否经直接定义核对和独立证明，为全局双射性提供不依赖失效 \(g\) 的支持；同时，第178轮面积等式究竟使用了哪些前向前提。

直接核对的来源为：

- Ricardo Mamede，*A bijection between noncrossing and nonnesting partitions of types A and B*，2009，未编号 Lemma B 与 Theorem 3.4，[DMTCS 页面](https://dmtcs.episciences.org/2686)；
- Ricardo Mamede，*A bijection between noncrossing and nonnesting partitions of types A, B and C*，2011，Lemma 4.9、Theorem 4.12 及结尾比较，[期刊文本](https://cdm.ucalgary.ca/article/view/62092/46719)；
- Martin Rubey、Christian Stump，*Crossings and nestings in set partitions of classical types*，Theorem 4.2 与 Corollary 4.3，[arXiv:0904.1097v2](https://arxiv.org/abs/0904.1097v2)；
- Christos A. Athanasiadis，*On noncrossing and nonnesting partitions for classical reflection groups*，用于根序反链和 Type B 非嵌套分割模型，[论文入口](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v5i1r42)。

Mamede 的 Lemma B／Lemma 4.9 独立证明：若 \(\alpha\in NN(B_n)\)，则
\[
f(\alpha)\in NC(B_n),\qquad
\mathfrak T(\alpha)=\mathfrak T(f(\alpha)),
\]
其中 \(\mathfrak T\) 是 opener／closer／transient 三元组。该前向证明不调用后面的 \(g\)。相反，Theorem 3.4／Theorem 4.12 的所印双射证明通过构造 \(g\) 并声称其为逆映射来闭合，所以第181轮只使这段逆证明失去原有闭合，不直接证伪双射命题。

Rubey–Stump 的 Theorem 4.2 给出保持 openers 和 closers、交换 crossing／nesting 数的显式双射；Corollary 4.3 给出本轮真正需要的独立入口：对每个合法 opener–closer 配置，恰有一个 Type B 非交叉分割和一个 Type B 非嵌套分割实现该配置。这里的 openers／closers 是嵌套序下各块的正非极大／正非极小元素；零块在图中加入0，而0本身既不是 opener 也不是 closer。

## 188.2 根序与分割图示的显式坐标同构

Mamede 使用简单根
\[
r_1=e_1,\qquad r_i=e_i-e_{i-1}\quad(i\ge2).
\]
Athanasiadis／Rubey–Stump 的标准模型采用差根 \(e_i-e_j\ (i<j)\)，简单根可写为
\[
e_1-e_2,\ldots,e_{n-1}-e_n,e_n.
\]
两套约定不能在朴素带号标签不变时直接拼接。定义下标反转
\[
R(i)=n+1-i,
\]
带号标签变换
\[
\rho(i)=-R(i),\qquad \rho(-i)=R(i),\qquad \rho(0)=0,
\]
以及线性坐标变换
\[
Q(e_i)=e_{R(i)}.
\]
在带号标签上，\(Q(i)=R(i)\)、\(Q(-i)=-R(i)\)，并把 \(Q(0)\) 理解为0。由于 \(\rho=-Q\) 逐标签成立，而 Type B 分割中心对称，对任意这样的分割 \(\pi\) 都有
\[
\rho(\pi)=Q(\pi).
\]
整体再取负不改变中心对称分割，所以这不是对块结构的额外假设。

**定理188.1（根序与图示坐标接口）。** \(Q\) 是 Mamede 根序到 Athanasiadis 根序的同构；\(\rho\) 把 Mamede 的非嵌套图示顺序送到 Rubey–Stump 的非嵌套顺序，\(Q\) 把 Mamede 的非交叉顺序送到 Rubey–Stump 非交叉顺序的反向。特别地，两套 NN 与 NC 模型经上述坐标变换正规识别。

**证明。** 在简单根上，
\[
Q(r_1)=e_n,\qquad
Q(r_i)=e_{R(i)}-e_{R(i-1)}
=e_{R(i)}-e_{R(i)+1}\quad(i\ge2).
\]
这恰好把 Mamede 的简单根链送到 Athanasiadis 的简单根链，只反转编号，所以是根序同构。对一般正根，分别有
\[
e_i\longmapsto e_{R(i)},\qquad
e_i-e_j\longmapsto e_{R(i)}-e_{R(j)}\quad(i>j),
\]
\[
e_i+e_j\longmapsto e_{R(i)}+e_{R(j)}.
\]
若 Athanasiadis 简单根坐标记为 \((a_1,\ldots,a_n)\)，则：

- \(e_a\) 的第 \(a,\ldots,n\) 坐标为1；
- \(e_a-e_b\ (a<b)\) 的第 \(a,\ldots,b-1\) 坐标为1；
- \(e_a+e_b\ (a<b)\) 的第 \(a,\ldots,b-1\) 坐标为1，第 \(b,\ldots,n\) 坐标为2。

这与 \(Q\) 下的 Mamede 简单根坐标逐项一致，因此覆盖关系与所有根序比较均保持。

图示顺序也可直接计算：
\[
\rho(-n,\ldots,-1,0,1,\ldots,n)
=(1,\ldots,n,0,-n,\ldots,-1),
\]
右端是 Rubey–Stump 的嵌套序。另一方面，
\[
Q(-1,-2,\ldots,-n,1,\ldots,n)
=(-n,\ldots,-1,n,\ldots,1),
\]
恰为 Rubey–Stump 交叉序
\[
(1,\ldots,n,-1,-2,\ldots,-n)
\]
的反向。圆周非交叉性在反射下保持，故两套 NC 几何也一致。证毕。

## 188.3 Mamede 三元组到 Rubey–Stump 配置的块级恒等式

记 Mamede 的 opener、closer、transient 集分别为 \(op_M,cl_M,tr_M\)，记 Rubey–Stump 的 opener、closer 集为 \(op_{RS},cl_{RS}\)。对集合 \(S\) 简写 \(R(S)=\{R(i):i\in S\}\)。

**定理188.2（块级统计量恒等式）。** 对任意 Mamede Type B 分割 \(\pi\)，有
\[
R\!\left(op_{RS}(\rho\pi)\right)
=(cl_M(\pi)\setminus op_M(\pi))\cup tr_M(\pi),
\]
\[
R\!\left(cl_{RS}(\rho\pi)\right)
=(op_M(\pi)\setminus cl_M(\pi))\cup tr_M(\pi).
\]
特别地，若两个分割的 Mamede 三元组相同，则其 \(\rho\) 像的 Rubey–Stump opener–closer 配置相同。

**证明。** 按 Mamede 正循环产生的块型分别计算。

1. **纯正块及其负伙伴。** 设正块为 \(B=\{b_1<\cdots<b_k\}\)。Mamede 登记 \(op_M=\{b_1\}\)、\(cl_M=\{b_k\}\)，内部点属于 \(tr_M\)；当 \(k=1\) 时 opener 与 closer 重合。经 \(\rho\) 后，含正元素的块为 \(R(B)\)。在 Rubey–Stump 嵌套序中，正 opener 集为 \(R(B\setminus\{b_1\})\)，正 closer 集为 \(R(B\setminus\{b_k\})\)，内部点同时属于二者；单点块不贡献任何 RS 指标。这恰好是两条公式在 \(B\) 上的右端。

2. **非零混合块对。** 设一块的正下标绝对值集合分为正元素下标集 \(P\) 和负元素绝对值集 \(N\)。Mamede 不登记 opener，而登记两个 closer
   \[
   \max P,\qquad \max N,
   \]
   其余绝对下标均为 transient。经 \(\rho\) 后，两块分别含正元素 \(R(P)\) 与 \(R(N)\)。混合块的正元素都先于负元素，所以每个正元素都是 opener；除该块最小正元素外，其余正元素也都是 closer。两块合计得到 opener 集 \(R(P\cup N)\) 与 closer 集
   \[
   R\!\left((P\cup N)\setminus\{\max P,\max N\}\right),
   \]
   与公式一致。因此混合块内部点没有丢失：有多个正元素时，除最小正元素外的元素确实也是正非极小元素。

3. **零块。** 若正绝对下标集为 \(P\)，Mamede 只登记 closer \(\max P\)，其余点为 transient。图中加入0后，经 \(\rho\) 的所有正元素 \(R(P)\) 都是 opener；唯一被 closer 集排除的正最小点是 \(R(\max P)\)。故 opener、closer 分别为 \(R(P)\) 与 \(R(P\setminus\{\max P\})\)，仍与公式一致。

三类穷尽全部块，逐项取并即得两条恒等式。证毕。

## 188.4 不依赖所印 \(g\) 的任意阶双射与共轭一致性

把各对象与其关联分割的识别压缩在记号中，令 \(\Phi_{RS}\) 为 Rubey–Stump 双射在 NN→NC 方向的限制。

**定理188.3（独立任意阶双射证明）。** 对每个 \(n\ge1\)，Mamede 前向映射
\[
f:NN(B_n)\longrightarrow NC(B_n)
\]
是双射，并且
\[
\rho\circ f\circ\rho^{-1}=\Phi_{RS}|_{NN}.
\]
该证明不调用、不修复 Mamede 所印逆构造 \(g\)。

**证明。** 由 Mamede 前向引理，\(f\) 的像属于 NC 且保持三元组；由定理188.2，对任意 NN 输入 \(\alpha\) 都有
\[
OC_{RS}(\rho\alpha)=OC_{RS}(\rho f(\alpha)).
\]

**单射。** 若 \(f(\alpha)=f(\beta)\)，三元组保持也使输入 \(\alpha,\beta\) 具有相同三元组。因此 \(\rho\alpha,\rho\beta\) 是具有同一 RS 配置的非嵌套分割。Rubey–Stump 的 NN 唯一性给出 \(\rho\alpha=\rho\beta\)，故 \(\alpha=\beta\)。

**满射。** 任取 \(w\in NC(B_n)\)。对 \(\rho w\) 的 opener–closer 配置，Rubey–Stump 的存在性给出唯一 NN 分割；由定理188.1，可把它写成 \(\rho\alpha\)，其中 \(\alpha\in NN(B_n)\)。前向引理和定理188.2 又使 \(\rho f(\alpha)\) 与 \(\rho w\) 成为具有同一配置的 NC 分割。NC 唯一性给出 \(f(\alpha)=w\)。

**一致性。** 对任意 NN 的 \(\alpha\)，\(\rho f(\alpha)\) 与 \(\Phi_{RS}(\rho\alpha)\) 都是 NC 分割，且都与 \(\rho\alpha\) 具有相同 opener–closer 配置。NC 唯一性迫使二者相等。证毕。

这是一条独立的存在／唯一性证明。一至六阶穷举和根序公式重放只用于复核接口，不承担任意阶证明责任。它也不恢复第181轮所印 \(g\) 的逆证明：原反例仍然成立，只是正向双射命题现在有了另一条完整证明链。

## 188.5 三阶警示：共轭一致不等于朴素标签字面一致

取三阶输入
\[
\alpha=(e_2,e_3-e_1),\qquad u=(3,-2,1).
\]
Mamede 前向像为
\[
f(\alpha)=(e_3,e_2-e_1),\qquad v=(2,1,-3).
\]
若不做 \(\rho\) 变换，直接把同一组带号循环标签交给 RS 指标，则输入、输出配置分别为
\[
(\{1,2\},\{3\}),\qquad(\{1,3\},\{2\}),
\]
并不相同。施加 \(\rho\) 后，两端都为
\[
(\{1,2\},\{3\}).
\]
所以这个例子只否定“带号循环标签完全不变即可直接拼接两套指标”的朴素接口；它不证伪 Mamede 或 Rubey–Stump 的映射，也不与定理188.3 的共轭一致性冲突。

## 188.6 第178轮面积等式的精确前提

第178轮逐输入面积等式使用
\[
\operatorname{area}(f(\alpha))
=\Phi(f(\alpha))
=\Phi(\pi_\alpha)
=\sum_jA(\alpha_j),
\]
其中 \(\Phi\) 是共同 opener／closer／transient 块泛函。其文献前提只需：

1. \(f(\alpha)\in NC\)，从而可以使用 NC 端正循环面积引理；
2. \(f\) 保持 Mamede 三元组，从而两个块泛函相等。

这两个前提都来自独立前向引理。证明不需要全域单射、全域满射、任何逆映射或 \(g\)。因此第181轮的源文逆证明反例从未破坏第178轮面积公式；本轮的新双射证明恢复了独立的全域覆盖结论，但不改变面积公式，也不构造自然 area partner。

## 188.7 正式见证与有限复核

- 主端：`src/typeb/transport/mamede_rubey_stump_bijection.py`；
- 独立端：`测试/只读MamedeRubeyStump独立双射验证.py`；
- 专项：`测试/test_mamede_rubey_stump_bijection.py`；
- 唯一新见证：`见证/运输/mamede-rubey-stump-bijection.json`，11441字节，SHA-256 为 `0000943549a9c029273df5de7eab6d26258c8c77741757ac71b031d66c2bb643`。

主端使用既有 Mamede 前向映射和 NC 接口，另实现 \(\rho/Q\)、块级指标转换、RS 配置与直接交替块几何检查。独立端只使用标准库，以欧氏根向量重建前向递推、带号排列、NC、循环分割和本轮全部坐标接口；不导入 `typeb`，不读写文件，只向标准输出写规范 JSON。独立端普通与 `python3 -O` 输出均与主端和正式见证逐字节一致；主端拒绝优化模式和覆盖既有见证。

一至六阶分别检查 \(2,6,20,70,252,924\) 条 NN 反链，共1274条。每阶前向像互异并覆盖完整 NC 集，NN 与 NC 的唯一配置数也都等于该阶对象数，共轭 Rubey–Stump 映射逐点吻合。未变换标签的配置失配数分别为
\[
0,0,2,17,96,459,
\]
合计574，仅作坐标警示诊断。根序全对公式在 \(n=1,2,3,6,20\) 重放，共检查161394个有序根对；这些有限计算都不是任意阶证明的替代品。

```bash
PYTHONPATH=src python3 -u src/typeb/transport/mamede_rubey_stump_bijection.py --verify
python3 测试/只读MamedeRubeyStump独立双射验证.py
python3 -O 测试/只读MamedeRubeyStump独立双射验证.py
PYTHONPATH=src python3 -u 测试/test_mamede_rubey_stump_bijection.py
```

## 188.8 证据边界与停止裁决

本轮新增的是显式坐标接口、块级统计量恒等式、不依赖 \(g\) 的任意阶双射证明，以及共轭后的 Rubey–Stump 一致性。Rubey–Stump 的原构造和唯一性定理属于明确文献输入；项目内贡献限于上述转换、证明组织和依赖分账，不声称对原构造拥有新的优先权。

第181轮关于所印 \(g\) 的反例继续有效，本轮没有修复 \(g\)，也没有把有限穷举升级为任意阶计算证明。未读取保存目标，未调用求解器，未构造自然 area partner、实际个体第二指数、任意阶实际保存目标或完整目标分解，原问题仍未解决。

第175—181轮正式见证保持不变；不覆盖旧见证，不上传 GitHub，不集中执行全仓测试。第185轮仍是既定打包点，本轮不打包，也不自动开始第183轮。

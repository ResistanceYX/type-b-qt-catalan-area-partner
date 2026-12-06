# 第177节　自共轭 successor 链运输障碍

## 177.1　结构问题、独立来源与固定口径

本节只处理一个问题：Han、Lee、Li、Loehr 的 Type A successor map 经第106节的中心闭包坐标运输到 Type B 后，哪些箭头仍在实际路径的 doubled strict-diagram 轨迹内，其中哪些令原面积恰降1，以及这种箭头能否接成两步链。

文献来源为 Seongjune Han、Kyungyong Lee、Li Li、Nicholas A. Loehr，[*Chain Decompositions of q,t-Catalan Numbers via Local Chains*](https://arxiv.org/abs/2003.03896)，第2.3节。对普通分拆 \(\gamma=(\gamma_1,\ldots,\gamma_\ell)\)，当
\[
\gamma_1\le \ell(\gamma)+2
\]
时定义
\[
\boxed{\nu(\gamma)=(\ell(\gamma)+1,\gamma_1-1,\ldots,\gamma_\ell-1),}
\tag{177.1}
\]
并删去尾部零项。图格操作是删去最左列，再在顶部插入一条比该列多一格的行。文献证明
\[
|\nu(\gamma)|=|\gamma|+1,\qquad
\operatorname{dinv}(\nu(\gamma))=\operatorname{dinv}(\gamma)+1,
\tag{177.2}
\]
从而 deficit \(\operatorname{defc}=|\gamma|-\operatorname{dinv}\) 不变。这些是**明确文献复现**，不是本项目的新定理。

该文的一般全局链分解仍是猜想；其系统构造覆盖 deficit 至多11，并推出所有 \(n\) 中次数至少 \(\binom n2-11\) 的 Type A 项的联合对称性。本节没有扩大这一结论，也没有把 Type A 的 dinv 直接改名为 Type B partner。

对实际路径 \(D\in\mathcal E_n\)，第106节任意阶恒等式给出
\[
\gamma(D)=\operatorname{double}(\mu(D)),\qquad
\operatorname{area}(D)=n^2-|\mu(D)|,
\tag{177.3}
\]
其中 \(\mu(D)\) 是第59轮的全局互异分拆，\(\gamma(D)\) 是自共轭普通分拆。定义一条**运输箭头**为
\[
D\longrightarrow D^\nu,
\tag{177.4}
\]
其中 \(\nu(\gamma(D))\) 必须仍自共轭，并且
\[
D^\nu=\text{同一阶中严格坐标为 }
\operatorname{upper}(\nu(\gamma(D)))\text{ 的唯一实际路径}.
\]
若原面积恰降1，则称该箭头面积相容。这里使用 Type B 面积 \(n^2-|\mu|\)，不是 Type A 外部面积 \(\binom{2n}{2}-|\gamma|\)。

## 177.2　自共轭闭包的完整分类

空图单独给出
\[
\nu(\varnothing)=(1),\qquad \nu((1))=(2),
\tag{177.5}
\]
第一步保持自共轭，第二步不保持。

以下设 \(\gamma\ne\varnothing\) 且 \(\gamma=\gamma'\)。自共轭性首先给出
\[
\gamma_1=\ell(\gamma)=:\ell,
\tag{177.6}
\]
所以 successor 的定义域条件自动成立。记 \(\delta=\nu(\gamma)\)。其宽度为 \(\ell+1\)。若 \(\delta\) 自共轭，其长度也必须为 \(\ell+1\)；这恰好要求原图的每一行都至少有两格，即 \(\gamma_\ell\ge2\)。此时 \(\delta\) 恰有 \(\ell+1\) 个正行。

按一基行、列指标，并把 \(\gamma_i\) 在 \(i>\ell\) 时补零。对 \(2\le j\le\ell+1\)，一方面
\[
\delta_j=\gamma_{j-1}-1.
\]
另一方面，\(\delta\) 第 \(j\) 列由新顶行和满足 \(\gamma_i-1\ge j\) 的旧行组成，故
\[
\delta'_j=1+\#\{i:\gamma_i\ge j+1\}
=1+\gamma'_{j+1}=1+\gamma_{j+1}.
\]
于是 \(\delta=\delta'\) 当且仅当
\[
\boxed{\gamma_i-\gamma_{i+2}=2\qquad(1\le i\le\ell).}
\tag{177.7}
\]
由 \(i=\ell-1,\ell\) 得 \(\gamma_{\ell-1}=\gamma_\ell=2\)，向回递推即知每两个相邻行相等，且行值构成偶数楼梯。若 \(\ell\) 为奇数，则首行变成 \(\ell+1\)，与 (177.6) 矛盾；若 \(\ell=2m\)，唯一可能就是
\[
E_m=(2m,2m,2m-2,2m-2,\ldots,2,2).
\]
反之，直接代入 (177.1) 得
\[
\boxed{O_m:=\nu(E_m)=(2m+1,2m-1,2m-1,\ldots,1,1),}
\tag{177.8}
\]
并可逐列验证 \(E_m,O_m\) 都自共轭。

**定理177.1（自共轭 successor 闭包分类）。** 对任意自共轭普通分拆 \(\gamma\)，\(\nu(\gamma)\) 自共轭当且仅当
\[
\boxed{\gamma=\varnothing\quad\text{或}\quad\gamma=E_m\ (m\ge1).}
\tag{177.9}
\]
相应像分别为 \((1)\) 与 \(O_m\)。证明即上述长度、共轭列和递推计算； converse 由直接代入完成。证毕。∎

这一分类只涉及普通分拆上的固定 successor，与保存目标无关。针对“successor map + self-conjugate partitions”等公开检索未检出同一分类，故本项目只记为**公开未检出**，不构成外部首创声明。

## 177.3　严格坐标、拟合范围与 dinv 闭式

令 \(\mu_m=\operatorname{upper}(E_m)\)、\(\rho_m=\operatorname{upper}(O_m)\) 为上三角严格坐标。按零基行号直接读取，可写成不歧义的成对公式
\[
\mu_m=\bigl(2m-4k,\ 2m-4k-1\bigr)_{0\le k<\lceil m/2\rceil},
\tag{177.10}
\]
\[
\rho_m=(2m+1)\mathbin{\|}
\bigl(2m-4k+2,\ 2m-4k+1\bigr)_{1\le k\le\lfloor m/2\rfloor},
\tag{177.11}
\]
其中 \(\|\) 表示序列拼接，只保留公式范围内已经为正的部分。例如
\[
\begin{array}{c|c|c|c}
m&E_m&\mu_m&\rho_m\\ \hline
1&(2,2)&(2,1)&(3)\\
2&(4,4,2,2)&(4,3)&(5,2,1)\\
3&(6,6,4,4,2,2)&(6,5,2,1)&(7,4,3).
\end{array}
\]
对 (177.10)—(177.11) 求和、计数，得到
\[
\boxed{|\mu_m|=m(m+1)+\left\lceil\frac m2\right\rceil,\qquad
\ell(\mu_m)=2\left\lceil\frac m2\right\rceil,}
\tag{177.12}
\]
\[
\boxed{|\rho_m|=m(m+1)+1+\left\lfloor\frac m2\right\rfloor,\qquad
\ell(\rho_m)=1+2\left\lfloor\frac m2\right\rfloor.}
\tag{177.13}
\]
也可由
\[
|E_m|=2m(m+1),\qquad |O_m|=2m(m+1)+1
\]
及 doubled 图关系 \(|\gamma|=2|\operatorname{upper}(\gamma)|-\ell(\operatorname{upper}(\gamma))\) 反推这些公式。

由显式成对公式，所有零基行号 \(i\) 都满足
\[
\mu_{m,i}+2i\le2m+1,\qquad \rho_{m,i}+2i\le2m+1.
\]
因此它们拟合第59轮楼梯 \((2n-1,2n-3,\ldots,1)\) 当且仅当 \(n\ge m+1\)；当 \(n\le m\) 时首部分已经过大。第59轮互异分拆—实际路径双射于是给出两条唯一路径。

**定理177.2（实际路径拟合范围）。** 对任意 \(m\ge1\)，\(E_m\) 与 \(O_m\) 所对应的严格坐标都在阶 \(n\) 的实际 Type B 路径上出现，当且仅当
\[
\boxed{n\ge m+1.}
\tag{177.14}
\]
空图与 \((1)\) 则在每个 \(n\ge1\) 分别对应满面积路径 \(F_n\) 和近满面积路径 \(H_n\)。证毕。∎

在最小拟合阶 \(n=m+1\)，源路径还可以统一写成周期字的显式前缀
\[
\boxed{D_m=\operatorname{prefix}_{2m+2}\bigl((NNEE)^\infty\bigr).}
\tag{177.15}
\]
例如 \(D_1=NNEE\)、\(D_2=NNEENN\)、\(D_3=NNEENNEE\)。正式模块同时用根滤子逆映射重建该字，防止仅凭周期外观猜测。

最后，\(E_m\) 在最小 Type A 三角形 \(\Delta_{2m+2}\) 中的 Dyck 向量为
\[
(0,1)^{m+1}.
\]
零—零对与一—一对各贡献 \(\binom{m+1}{2}\)，位于后续零之前的一贡献 \(m+(m-1)+\cdots+1\)，所以
\[
\boxed{\operatorname{dinv}(E_m)=\frac{3m(m+1)}2,\qquad
\operatorname{dinv}(O_m)=\frac{3m(m+1)}2+1,}
\tag{177.16}
\]
并且
\[
\operatorname{defc}(E_m)=\operatorname{defc}(O_m)=\frac{m(m+1)}2.
\tag{177.17}
\]
这与文献的 successor 性质完全一致，但不把 dinv 提升为所求第二指数。

## 177.4　Type B 面积下降与否由 \(m\) 的奇偶性决定

由 (177.3)、(177.12)、(177.13)，\(E_m\to O_m\) 的原面积下降量为
\[
\begin{aligned}
\operatorname{area}(D)-\operatorname{area}(D^\nu)
&=|\rho_m|-|\mu_m|\\
&=1+\left\lfloor\frac m2\right\rfloor-\left\lceil\frac m2\right\rceil\\
&=\begin{cases}1,&m\ \text{为偶数},\\0,&m\ \text{为奇数}.\end{cases}
\end{aligned}
\tag{177.18}
\]
这里不能用 \(|\nu(\gamma)|=|\gamma|+1\) 代替该计算。doubled 图的对角行数同时改变，所以普通图大小增1并不推出严格坐标大小增1。

**定理177.3（面积相容性与固定阶计数）。** 对任意 \(n\ge1\)：

1. 空图给出唯一额外箭头 \(F_n\to H_n\)，面积从 \(n^2\) 降为 \(n^2-1\)；
2. 每个 \(1\le m\le n-1\) 给出一条 \(E_m\to O_m\) 运输箭头，且只有偶数 \(m\) 令面积下降1，奇数 \(m\) 保持面积；
3. 固定阶运输箭头总数、面积下降箭头数、面积不变箭头数分别为
   \[
   \boxed{n,\qquad \left\lfloor\frac{n+1}{2}\right\rfloor,\qquad
   \left\lfloor\frac n2\right\rfloor .}
   \tag{177.19}
   \]

证明。由定理177.1—177.2，固定阶源图恰为 \(\varnothing\) 和 \(E_m\)，\(1\le m\le n-1\)。空图与偶数 \(m\) 的个数为
\[
1+\left\lfloor\frac{n-1}{2}\right\rfloor
=\left\lfloor\frac{n+1}{2}\right\rfloor,
\]
其余为奇数 \(m\)。证毕。∎

在最小阶 \(n=m+1\)，还可由 (177.12) 得到源面积
\[
\operatorname{area}(D_m)
=(m+1)^2-|\mu_m|=1+\left\lfloor\frac m2\right\rfloor .
\tag{177.20}
\]
该式只描述源路径，不掩盖奇数 \(m\) 时像面积不变的事实。

## 177.5　不存在两步运输链

**定理177.4（无两步链障碍）。** 固定 successor 的直接运输图中，不存在两条首尾相接的运输箭头；等价地，不存在由三次顶点组成且两条边都满足 (177.4) 的实际路径链。

证明。若有第二步，则第一步的像本身必须满足定理177.1的源图分类。空图的像为 \((1)\)，既非空图也非任何 \(E_m\)；而 \(E_m\) 的像 \(O_m\) 首部分 \(2m+1\) 为奇数，也不可能等于空图或首部分为 \(2m\) 的 \(E_k\)。因此两种第一步的像都不能再产生自共轭 successor 像。也可直接计算 \(\nu((1))=(2)\)，以及 \(\nu(O_m)\) 非自共轭。证毕。∎

所以，直接 successor 运输只留下彼此不能接续的单步箭头，不能形成含三条路径的链，更不能单独给出目标所需的长对称链分解。这个结论**不排除**其他 HLLL 局部链操作、非 successor 连接、真正不同的 Type B 映射或非局部构造；它只排除本节固定的直接运输方式。

## 177.6　二阶六条路径的完整记录

下表列出二阶全部路径。最后一列的下降量只对像仍自共轭的运输箭头填写。

| 源路径 | 面积 | \(\gamma\) | \(\nu(\gamma)\) | 像自共轭 | 目标路径 | 面积下降量 |
|---|---:|---|---|:---:|---|---:|
| `NNNN` | 4 | \(\varnothing\) | \((1)\) | 是 | `NNNE` | 1 |
| `NNNE` | 3 | \((1)\) | \((2)\) | 否 | — | — |
| `NNEN` | 2 | \((2,1)\) | \((3,1)\) | 否 | — | — |
| `NNEE` | 1 | \((2,2)=E_1\) | \((3,1,1)=O_1\) | 是 | `NENN` | 0 |
| `NENN` | 1 | \((3,1,1)=O_1\) | \((4,2)\) | 否 | — | — |
| `NENE` | 0 | \((3,2,1)\) | \((4,2,1)\) | 否 | — | — |

`NNEE` 到 `NENN` 是本轮最简洁的本质反例：普通图大小由4增到5，dinv 由3增到4，但严格坐标从 \((2,1)\) 变为 \((3)\)，大小仍为3，所以 Type B 面积保持1。把 successor 自动理解成“面积降1、dinv升1”的 Type B 链，正是在这里错误地套用了 Type A 外部面积。

## 177.7　有限计算、独立重放与证据分账

正式模块为 `src/typeb/transport/self_conjugate_successor.py`，唯一正式见证为 `见证/运输/self-conjugate-successor.json`。有限证书包括：

- 一至七阶全部4706条实际路径，每条均检查 successor 的 size、dinv、deficit 关系；
- 3431个 successor 像仍在同一 Dyck 三角形内，但只有28个保持自共轭并形成运输箭头；
- 28个箭头中16个面积下降1、12个面积不变；所有28个像的下一 successor 均不自共轭，两步链数为0；
- 空图箭头公式重放一至五十阶；\(E_m\to O_m\) 在最小实际阶重放 \(1\le m\le50\)，其中25个偶数族面积相容；
- 另在测试中对大小至多24的普通分拆作完整枚举，分类结果恰为空图与 \(E_1,E_2,E_3\)，用于检查实现而非替代定理177.1。

标准库只读验证器 `测试/只读自共轭successor验证.py` 不导入项目模块，独立实现路径枚举、根滤子严格坐标、中心闭包 Dyck 图、逆路径、successor、共轭和 dinv，并逐字段、逐规范字节重建整份见证。主端与独立端均不读取保存目标、不调用求解器；普通和 `-O` 重放都使用显式检查。

上述数字全是有限计算核验。任意阶结论仅来自定理177.1—177.4的证明；没有把穷举升级为一般定理，也没有把有限公式重放写成任意阶计算证明。

## 177.8　保存目标、查新与未解决问题边界

第171轮没有提出新的个体第二指数，也没有把 raw dinv、deficit 或 successor 轨道位置登记为 partner；其主构造、正式见证和本轮专项不读取或比较保存目标。第168—170轮旧专项中的历史隔离审计仅按原样回归，不参与本轮构造。元数据明确记录 `target_file_read: false`、`saved_target_compared: false`、`successor_dinv_proposed_as_partner: false`、`partner_candidates_constructed: 0`。

文献中的 successor 定义、size／dinv／deficit 性质为明确文献复现；本节在自共轭 doubled 轨迹上的分类、面积奇偶性和无两步链结论公开未检出，但公开未检出不构成外部首创。文献的 deficit 至多11结果没有被扩大为完整 Type A 组合对称性证明，更没有被写成 Type B 答案。

自然 area partner、实际个体第二指数、任意阶实际保存目标、完整目标弦分解与原问题均未解决。本节不覆盖修改后的 successor、其他局部链操作或其他非交叉／对称链模型。

## 177.9　正式对象与停止裁决

正式对象为：

- `src/typeb/transport/self_conjugate_successor.py`；
- `测试/只读自共轭successor验证.py`；
- `测试/test_第171轮.py`；
- `见证/运输/self-conjugate-successor.json`；
- 本第177节及第171轮研究日志。

见证首次写入后不得覆盖，不使用 `--force` 例行重建；旧正式见证保持原哈希。第171轮完成后停止，不制作第175轮更新包，不上传 GitHub，不开始第172轮。

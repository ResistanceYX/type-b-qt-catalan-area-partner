# 第178节　Stump 反向 major 的 Gaussian 边际与一次纤维障碍

## 178.1　固定问题、文献版本与统计量

本节只处理第172轮固定的问题：Christian Stump 的 Type B 路径双倍 major 的一半能否作为 area partner，以及低面积纤维如何强制失败。不扫描反转、补字、下降权重、端点修补或其他 major 变体。

文献来源是 Christian Stump, *q,t-Fuß-Catalan numbers for finite reflection groups* 的学位论文版本，正确定位为 **Example 2.31 前的定义段及 Proposition 2.33**；早期正文误标为“Definition 2.31”，现按[评估审议修正记录](../评估审议修正记录.md)更正，数学公式本身不变。公开定位为[学位论文 PDF](https://www.mat.univie.ac.at/~schlosse/pdf/ChristianStumpDissertation.pdf)、[CORE 备份入口](https://core.ac.uk/download/pdf/11582521.pdf)和[维也纳大学论文记录](https://utheses.univie.ac.at/thesis/829)。arXiv:0806.2936 的扩展摘要提供 Type B 面积与一般 \(q,t\)-Fuß-Catalan 背景，但本次读取的 HTML 不含上述两个完整段落，故 major 定义和 Gaussian 命题不归到扩展摘要。

对长度为 \(2n\) 的 ballot 字 \(D\)，令 \(\operatorname{neg}(D)\) 为 E 步数，并按 Stump 的 \(N<E\) 约定记
\[
\operatorname{Des}(D)=\{i:D_iD_{i+1}=EN\},
\]
位置从1开始。固定整数统计量
\[
\boxed{
m(D)=\operatorname{neg}(D)+
\sum_{\substack{i\\D_iD_{i+1}=EN}}(2n-i).
}
\tag{178.1}
\]
Stump 的路径 major 为 \(\operatorname{maj}_{\mathrm{Stump}}(D)=2m(D)\)。取一半不是调整系数寻找候选，而是恢复下面反向字上的普通整数 major。

## 178.2　反向字恒等式的任意阶证明

定义反向字的普通 EN-major
\[
\operatorname{maj}_{EN}(D^R)=
\sum_{\substack{j\\D^R_jD^R_{j+1}=EN}}j.
\tag{178.2}
\]
反向字的 EN 并不机械对应原字的 EN，而是对应原字的 NE。准确地说，\(D^R_jD^R_{j+1}=EN\) 当且仅当原字在 \(i=2n-j\) 处有 NE，且 \(j=2n-i\)。因此
\[
\operatorname{maj}_{EN}(D^R)
=\sum_{D_iD_{i+1}=NE}(2n-i).
\tag{178.3}
\]

令 \(a_i=\mathbf 1_{\{D_i=N\}}\)。在每个相邻位置，
\[
\mathbf 1_{NE}(i)-\mathbf 1_{EN}(i)=a_i-a_{i+1}.
\]
对权重 \(2n-i\) 作 Abel 求和，得到
\[
\sum_{NE}(2n-i)-\sum_{EN}(2n-i)
=2n a_1-\#N.
\tag{178.4}
\]
每个 ballot 字首步均为 N，所以 \(a_1=1\)，右式等于 \(2n-\#N=\#E=\operatorname{neg}(D)\)。代回 (178.3) 即得以下结论。

**定理178.1（反向 major 恒等式）。** 对任意阶 ballot 字 \(D\)，
\[
\boxed{m(D)=\operatorname{maj}_{EN}(D^R).}
\tag{178.5}
\]
证明就是 (178.3)—(178.4) 与首步条件；不依赖穷举。∎

这一区分是必要的：若只把原字 EN 位置倒序，会漏掉 NE／EN 转移差，并得到错误恒等式。主端和独立端逐路径检查的是完整 (178.4)，不是只比较几个例字。

## 178.3　三个必要端点与统计量一纤维

固定
\[
Z_n=(NE)^n,\qquad F_n=N^{2n},\qquad H_n=N^{2n-1}E.
\tag{178.6}
\]
其面积分别为 \(0,n^2,n^2-1\)。在 \(Z_n\) 中，E 数为 \(n\)，EN 位于 \(2,4,\ldots,2n-2\)，权重和为 \(n(n-1)\)；在 \(F_n,H_n\) 中均没有 EN，而 E 数分别为0、1。因此
\[
\boxed{m(Z_n)=n^2,\qquad m(F_n)=0,\qquad m(H_n)=1.}
\tag{178.7}
\]
当 \(n=1\) 时 \(Z_1=H_1=NE\)，部分端点退化；这不构成反例，也不影响下面的 \(n\ge2\) 排除。三个必要端点全部通过只是相容性，不是 partner 证据。

**定理178.2（统计量一纤维唯一性）。** 对任意 \(n\ge1\)，
\[
\boxed{m(D)=1\iff D=H_n=N^{2n-1}E.}
\tag{178.8}
\]

证明：EN 权重均非负。若 \(\operatorname{neg}(D)=0\)，则 \(D=F_n\) 且 \(m(D)=0\)；若 \(\operatorname{neg}(D)\ge2\)，则 \(m(D)\ge2\)。所以 \(m(D)=1\) 时只能恰有一个 E，且 EN 加权和必须为0。若唯一 E 不在末位，其后只能是 N，从而产生一个正权重 EN，矛盾。故唯一 E 必须在末位。反向显然成立。∎

特别地，\(\#\{D:m(D)=1\}=1\) 对所有 \(n\ge1\) 成立。该量词来自上述证明，不来自一至七阶计算。

## 178.4　面积一纤维的完整闭式

第105节已经证明：对任意 \(n\ge2\)，面积一路径恰有 \(n\) 条，即
\[
A_{n,j}=(NE)^jN^2E^2(NE)^{n-j-2},
\qquad 0\le j\le n-2,
\tag{178.9}
\]
以及
\[
B_n=(NE)^{n-1}N^2.
\tag{178.10}
\]
令 \(r=n-j-2\)。在 \(A_{n,j}\) 中，EN 位置为
\[
\{2,4,\ldots,2j\}
\;\cup\;
\{2j+4+2\ell:0\le\ell<r\},
\tag{178.11}
\]
其中空集按自然约定处理。E 数为 \(n\)，EN 加权和为
\[
\begin{aligned}
&2nj-j(j+1)+r(2n-2j-4)-r(r-1)\\
&\qquad=n^2-3n+2+2j.
\end{aligned}
\]
所以
\[
\boxed{
m(A_{n,j})=(n-1)^2+1+2j,
\qquad0\le j\le n-2.
}
\tag{178.12}
\]
而 \(B_n\) 的 EN 位置为 \(2,4,\ldots,2n-2\)，E 数为 \(n-1\)，故
\[
\boxed{m(B_n)=n-1+n(n-1)=n^2-1.}
\tag{178.13}
\]

例如二阶面积一路径 `NNEE`、`NENN` 的 \(m\) 值分别为2、3；三阶三条面积一路径的值为5、7、8；四阶四条值为10、12、14、15。特别地，\(B_n\) 实现联合单元 \((1,n^2-1)\)，所以第169轮使用的近满转置障碍不适用于本构造；本节真正使用的是一次纤维基数矛盾。

## 178.5　Gaussian 边际与任意阶 partner 排除

Stump Proposition 2.33 给出双倍统计量的生成函数
\[
\sum_Dq^{2m(D)}={2n\brack n}_{q^2}.
\tag{178.14}
\]
作形式变量替换可得
\[
\boxed{\sum_Dx^{m(D)}={2n\brack n}_x.}
\tag{178.15}
\]
这是**明确文献复现**，不是本节的新 partner 定理。它说明该统计量服务于 \(t=q^{-1}\) 的 Gaussian 二项式特殊化；正确 area partner 所需的单变量边际却是面积分布 \(\operatorname{Cat}_{B_n}(q)\)。

事实上，只需比较一次系数。若 \(m\) 是正确 area partner，则由 \(q,t\) 对称性，
\[
\sum_Dt^{m(D)}
=\operatorname{Cat}(B_n;1,t)
=\operatorname{Cat}(B_n;t,1)
=\sum_Dt^{\operatorname{area}(D)}.
\tag{178.16}
\]
比较 \(t^1\) 系数，必须有
\[
\#\{D:m(D)=1\}=\#\{D:\operatorname{area}(D)=1\}.
\tag{178.17}
\]
由定理178.2，左式为1；由第105节的完整分类，右式在 \(n\ge2\) 时为 \(n\)。因此得到本节主结论。

**定理178.3（一次纤维排除）。** 固定统计量 (178.1) 在每个 \(n\ge2\) 都不是 area partner。证毕。∎

该证明不读取保存目标，不使用有限目标系数，不依赖 C002。Gaussian 二项式的一次系数为1，而 Type B 面积多项式的一次系数为 \(n\)，也正是 (178.17) 的边际表述；不能因 (178.15) 是经典恒等式就把 \(m\) 提升为所求第二指数。

## 178.6　计算证书、独立重放与精确有限数据

主实现为 `src/typeb/transport/stump_reverse_major.py`：逐路径检查转移恒等式与反向 major，穷举一至七阶，并以 q-Pascal 递推复核 Gaussian 二项式；端点公式重放一至五十阶，面积一完整字集和闭式重放二至五十阶。

独立端为 `测试/只读Stump反向major验证.py`。它只使用标准库，不导入 `typeb`，以全二进制字加 ballot 过滤独立枚举路径；Gaussian 边际改由所有含 \(n\) 个 N、\(n\) 个 E 的平衡二进制字直接计算普通 EN-major，而不是复制 q-Pascal。普通与 `python3 -O` 均使用显式检查，逐字段、逐规范字节重建整份见证。

一至七阶路径数分别为
\[
2,6,20,70,252,924,3432,
\]
累计4706条。联合单元数分别为2、6、17、50、141、340、706；非对称单元数为0、2、10、42、146、354、780；非对称 L1 总量为0、2、10、44、190、778、3166。只有一阶的联合分布对称，也只有一阶的统计量边际等于面积边际。每阶统计量一纤维恰一条，面积一纤维分别为1、2、3、4、5、6、7条。

二阶首个联合不对称是
\[
(\operatorname{area},m)=(1,2)\quad\text{系数为1},
\qquad(2,1)\quad\text{系数为0}.
\tag{178.18}
\]
以上全部是有限计算验证，不替代定理178.1—178.3的任意阶证明。五十阶公式重放同样只是实现复核。

正式写入前，主端候选与独立端已经逐字段、逐规范字节一致；默认正式路径原先不存在，随后只写入一次，没有覆盖旧见证，也没有使用 `--force`。唯一正式见证为：
```text
见证/运输/stump-reverse-major.json
456732字节
SHA-256 cfc8149f170cbb0360acbc2d96fac2a466b41f3ccf9d88f60b2d17712cf0df8e
```

## 178.7　证据边界与停止裁决

Stump 学位论文 Example 2.31 前的定义段和 Proposition 2.33 属于**明确文献复现**。反向恒等式、统计量一纤维唯一性、面积一闭式及其作为 area-partner 障碍的使用是项目内分析；针对其组合表述的公开检索只记为**公开未检出**，**不构成外部首创**或优先权声明。仓库不保存第三方 PDF 或全文，只保留书目信息、定义要点和链接。

失败的本质不是三个端点未通过，也不是第169轮近满转置单元仍为空，而是固定 major 的单变量分布被锁定为 Gaussian 二项式，其一次纤维过小；对称性所要求的面积一次纤维却有 \(n\) 条路径。端点筛选因此不足以识别 partner。

本节不排除固定公式之外的一般非线性或非局部统计量，不证明自然 area partner 不存在，也未识别实际个体第二指数、任意阶实际保存目标、完整目标分解或原问题答案。第172轮主构造、正式见证和本轮专项均不读取或比较保存目标，不调用求解器；旧专项的历史隔离审计仅按原样回归。

停止当前固定构造，不扫描反转、补字、下降权重、端点修补或其他 major 变体来制造候选。不覆盖唯一正式见证，不集中执行全仓测试，不制作第175轮暂定更新包，不上传 GitHub，不开始第173轮。

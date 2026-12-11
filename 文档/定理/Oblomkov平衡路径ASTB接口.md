# 229. Oblomkov 平衡路径统计量经 AST\(_B\) 的固定接口障碍

> 第223轮正式正文。外部输入为 Alexei Oblomkov《Asymptotic \(q,t\)-Fuss–Catalan numbers for type B》[arXiv:2609.11691v3](https://arxiv.org/abs/2609.11691) 第10节，以及第100节复现的已发表 AST\(_B\) 双射。两者均不记为本项目首创。本轮只判定直接固定接口，不读取保存的 \(q,t\) 目标系数，不调用求解器；自然 area partner、实际个体第二指数、完整目标分解和原问题仍未解决。

## 229.1 平衡字上的两个指数

令 \(\mathcal B_n\) 为长度 \(2n\)、恰有 \(n\) 个1的平衡二进制字。把1读作 N、0读作 E。对 \(w\in\mathcal B_n\)，令 \(e_i\) 为第 \(i\) 个 N 之前的 E 数，并定义
\[
b_i=i-e_i,\qquad
\operatorname{dinv}_1(w)=\#\{i<j:b_i-b_j\in\{0,1\}\}.
\tag{229.1}
\]
再令
\[
A^-=\sum_{b_i\le0}(1-2b_i),\qquad
A^+=\sum_{b_i>0}(2b_i-1),
\tag{229.2}
\]
以及
\[
\boxed{U=\operatorname{dinv}_1+A^-,\qquad V=\operatorname{dinv}_1+A^+.}
\tag{229.3}
\]
这正是 Oblomkov 第10.1节在 \(m=1\) 时的路径统计量。其路径多项式记为
\[
\widehat P_{n,1}(q,t)=\sum_{w\in\mathcal B_n}q^{U(w)}t^{V(w)}.
\tag{229.4}
\]
第100节给出双射 \(\mathfrak b:\mathcal E_n\to\mathcal B_n\)。本轮只检验
\[
\operatorname{area}(D)\stackrel{?}{=}U(\mathfrak b(D))
\quad\text{或}\quad
\operatorname{area}(D)\stackrel{?}{=}V(\mathfrak b(D)),
\tag{229.5}
\]
以及相应的两个联合分布。这里不把第157轮平衡字轨道上的正负高度面积 \(A^\pm\) 与 (229.2) 混同：前者读取原点锚定的旋转高度，后者读取 Oblomkov 的 \((b_i)\)。

用于独立复核的 hook—partition 形式如下。令 \(\alpha=(e_n,\ldots,e_1)\)，\(H_1(\alpha)\) 统计满足 \(0\le a_\alpha(s)-l_\alpha(s)\le1\) 的格子，并令
\[
c_{1,n}(\alpha)=\sum_{i=1}^n
\bigl[2\bigl(\alpha_i-(n+1-i)\bigr)-1\bigr]_+.
\tag{229.6}
\]
Oblomkov 定理10.2在 \(m=1\) 时给出
\[
U=H_1+c_{1,n},\qquad
V=n^2-2|\alpha|+H_1+c_{1,n}.
\tag{229.7}
\]
探索阶段曾漏写 (229.6) 中括号外因子2对边界楼梯项的作用，二阶字 `1001` 立即拒绝了该错误转写；按原文修正后，(229.1)—(229.3) 与 (229.7) 在正式普查中逐字一致。错误转写没有进入正式见证。

反转平衡字对应 Oblomkov 的补路径：
\[
b_i(w^{r})=1-b_{n+1-i}(w).
\tag{229.8}
\]
它保持 \(\operatorname{dinv}_1\)，交换 \(A^-\) 与 \(A^+\)，故交换 \(U,V\)。此外，由 \(|\alpha|=\sum e_i\) 直接得到
\[
U-V=2|\alpha|-n^2.
\tag{229.9}
\]
这些都是外部模型的复现和直接推论，不是新 partner。

## 229.2 任意阶端点障碍

第100节已经证明
\[
\mathfrak b((NE)^n)=0^n1^n,\qquad
\mathfrak b(N^{2n})=0^{n-1}1^n0.
\tag{229.10}
\]
对零路径 \(Z_n=(NE)^n\)，有 \(e_i=n\)、\(b_i=i-n\)、\(\operatorname{dinv}_1=0\)，所以
\[
\boxed{\operatorname{area}(Z_n)=0,\qquad U=n^2,\qquad V=0.}
\tag{229.11}
\]
对满路径 \(F_n=N^{2n}\)，有 \(e_i=n-1\)、\(b_i=i-n+1\)。序列严格递增，故 \(\operatorname{dinv}_1=0\)；非正项贡献前 \(n-1\) 个奇数之和，因而
\[
\boxed{\operatorname{area}(F_n)=n^2,\qquad U=(n-1)^2,\qquad V=1.}
\tag{229.12}
\]
于是得到任意阶结论：

1. \(\operatorname{area}=U\circ\mathfrak b\) 对每个 \(n\ge1\) 都被满路径排除；
2. \(\operatorname{area}=V\circ\mathfrak b\) 对每个 \(n\ge2\) 都被满路径排除；一阶是精确例外，不能外推；
3. 因而固定 AST\(_B\) 接口没有通过“面积等于其中一个现成指数”产生自然 partner。

还有一种不依赖逐点面积等式的排除。若把 \(U\) 当作面积，则相应候选联合多项式是
\[
C_n^-(q,t)=\sum_{D\in\mathcal E_n}
q^{\operatorname{area}(D)}t^{V(\mathfrak b(D))}.
\tag{229.13}
\]
零路径使 \(C_n^-\) 含常数项 \((0,0)\)。但对任意平衡字，
\[
A^-+A^+=\sum_{i=1}^n|2b_i-1|\ge n,
\qquad U+V=2\operatorname{dinv}_1+A^-+A^+\ge n,
\tag{229.14}
\]
所以 \(\widehat P_{n,1}\) 对每个 \(n\ge1\) 都不含常数项。故
\[
\boxed{C_n^-(q,t)\ne\widehat P_{n,1}(q,t)\qquad(n\ge1).}
\tag{229.15}
\]
这排除了该方向仅依靠纤维重排来挽救固定接口的可能。

## 229.3 二阶完整联合分布反例

另一方向把 \(V\) 当作面积。由 (229.8) 的反转对称，\(\widehat P_{n,1}(q,t)=\widehat P_{n,1}(t,q)\)，故交换两个指数后可继续与同一个 \(\widehat P_{n,1}\) 比较。候选为
\[
C_n^+(q,t)=\sum_{D\in\mathcal E_n}
q^{\operatorname{area}(D)}t^{U(\mathfrak b(D))}.
\tag{229.16}
\]
完整的二阶计算给出
\[
\widehat P_{2,1}
=t^4+qt+qt^3+q^2t^2+q^3t+q^4,
\tag{229.17}
\]
而
\[
C_2^-=1+qt+qt^3+q^2t^2+q^3t^4+q^4t,
\tag{229.18}
\]
\[
C_2^+=t^4+qt+qt^3+q^2t^2+q^3+q^4t.
\tag{229.19}
\]
三者两两不同。特别是 \(C_2^-\) 有常数项而 \(\widehat P_{2,1}\) 没有；\(C_2^+\) 含 \(q^3\)，而 \(\widehat P_{2,1}\) 含 \(q^3t\) 而非 \(q^3\)。因此两种固定接口联合分布都在二阶有精确反例。这里不声称 (229.16) 的差式已按任意 \(n\) 证明；作为一般构造的否定，一个完整二阶反例已经足够。

## 229.4 有限边际巧合不能升级为接口相容

一至八阶完整普查共17576条实际路径。逐点计数如下；“两者均不等”只统计 \(\operatorname{area}\ne U,V\) 的路径。

| 阶 \(n\) | 路径数 | \(\operatorname{area}=U\) | \(\operatorname{area}=V\) | 两者均不等 |
|---:|---:|---:|---:|---:|
| 1 | 2 | 0 | 2 | 0 |
| 2 | 6 | 2 | 3 | 2 |
| 3 | 20 | 2 | 5 | 13 |
| 4 | 70 | 4 | 13 | 54 |
| 5 | 252 | 8 | 23 | 221 |
| 6 | 924 | 24 | 67 | 838 |
| 7 | 3432 | 90 | 182 | 3160 |
| 8 | 12870 | 270 | 533 | 12082 |

尽管逐点和联合分布失败，有限计算同时给出
\[
\sum_{D\in\mathcal E_n}x^{\operatorname{area}(D)}
=\sum_{D\in\mathcal E_n}x^{U(\mathfrak b(D))}
=\sum_{D\in\mathcal E_n}x^{V(\mathfrak b(D))},
\qquad 1\le n\le8.
\tag{229.20}
\]
**这只是八阶以内的精确有限边际恒等式，不是任意阶定理。** 它说明固定接口的错误不能靠单变量面积边际发现；也没有给出保持面积的显式双射，更不能据此指定第二指数。

## 229.5 正式证据与停止边界

主模块为 `src/typeb/transport/oblomkov_astb_interface.py`，独立端为 `测试/只读Oblomkov_ASTB接口验证.py`，专项为 `测试/test_oblomkov_astb_interface.py`，唯一正式见证为 `见证/运输/oblomkov-astb-interface.json`。

独立端只使用标准库，不导入项目模块；它独立枚举 ballot 路径，重算中心提升、Exc 逆、RSK、匹配及平衡字，再以 Oblomkov 原始定义和 hook—partition 定义交叉计算。主端普通／优化与独立端普通／优化输出逐规范字节一致。正式证据包括：

- 一至八阶17576条路径的全部 AST\(_B\) 像、面积、\(U,V\)、hook 恒等式、反转补路径对称性及 (229.9)；
- 每阶的完整 \((U,V)\)、两种候选联合分布和三种单变量边际；
- 二阶六条路径的完整记录；
- 一至二十五阶及五十、一千阶共27个端点公式重放，高阶只计算显式端点，不展开全路径。

任意阶排除来自 (229.10)—(229.15)，有限普查不是其逻辑前提。二阶反例和八阶边际另账保存。此结果**不证伪 Oblomkov 猜想10.5，不排除其他双射、旋转或其他预处理，也不证明或否证目标多项式与 \(\widehat P_{n,1}\) 的一般恒等式**。本轮在固定接口被排除处停止，不添加端点补项，不继续扩张为 rooted basis 或 wreath Macdonald 工程，不打包、不上传 GitHub、不集中执行全仓测试。

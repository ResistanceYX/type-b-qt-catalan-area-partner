# 第191节：跨类型 zeta 余面积复合的近满纤维障碍

## 191.1 固定构造、来源与结论

第184轮排除了 Rubey–Stump 源文固定秩和 nesting／NN crossing。本轮离开这些固定统计量，改用已经复现的两种不同类型 zeta 双射。记普通平衡字集合为 \(\mathcal L_{n,n}\)，原移位 ballot 路径集合为 \(\mathcal E_n\)，固定 Sulzgruber–Thiel 的双射
\[
\zeta_B,\zeta_C:\mathcal L_{n,n}\longrightarrow\mathcal E_n.
\]
它们给出原路径上的跨类型运输
\[
\boxed{\Phi_{CB}=\zeta_C\circ\zeta_B^{-1}:\mathcal E_n\longrightarrow\mathcal E_n.}
\]
本轮唯一问题是：这一固定运输的面积读数能否提供 area partner。两个唯一端点迫使只需审计余面积读数
\[
\boxed{s_{CB}(D)=n^2-\operatorname{area}(\Phi_{CB}(D)).}
\]
结论仍是否定的：对每个 \(n\ge2\)，唯一近满面积路径 \(H_n\) 上的实际值为 \(n+1\)，而任何 partner 的必要值为1。证明只用显式源字、两套源文拼字规则和一次面积求和，不读取保存目标，也不调用求解器。

文献接口为 Robin Sulzgruber、Marko Thiel 的 *Type C parking functions and a zeta map*（[arXiv:1411.3885](https://arxiv.org/abs/1411.3885)）以及 *On parking functions and the zeta map in types B, C and D*（[arXiv:1609.03128](https://arxiv.org/abs/1609.03128)）。zeta 双射和拼字规则属于明确文献输入；本轮只登记该固定复合的显式端点运输与新障碍，不主张对源文构造的优先权。

## 191.2 唯一面积端点与两种读数的方向

唯一零面积、唯一满面积及 \(n\ge2\) 时唯一近满面积路径分别为
\[
Z_n=(NE)^n,\qquad F_n=N^{2n},\qquad H_n=N^{2n-1}E,
\]
面积分别为 \(0,n^2,n^2-1\)。由纤维唯一性和 \(q,t\) 对称性，任何 area partner 必须满足
\[
s(Z_n)=n^2,\qquad s(F_n)=0,\qquad s(H_n)=1.
\]
这只是必要条件，不读取保存目标系数。

下文证明
\[
\Phi_{CB}(Z_n)=Z_n,\qquad \Phi_{CB}(F_n)=F_n.
\]
所以原始面积读数 \(\operatorname{area}\circ\Phi_{CB}\) 在两个端点分别取值 \(0,n^2\)，在每个 \(n\ge1\) 都与必要值相反。对这一固定运输而言，唯一还能同时通过零、满端点的面积／余面积读数就是 \(s_{CB}\)。采用它不是扫描补量或端点补丁，而是对称性对面积方向的强制；它仍须通过近满端点。

## 191.3 Type B 源字、面积向量与拼字恒等式

对平衡字 \(\pi\)，令 \(e_i\) 为第 \(i\) 个 N 之前的 E 数。按已实现并核对的源文约定，Type B 向量 \(\mu=\mu_B(\pi)\) 满足
\[
\mu_i=e_i-i\qquad(1\le i<n),
\]
末项按阶数分为
\[
\mu_n=
\begin{cases}
e_n-n,&n\bmod4\in\{0,3\},\\
n+1-e_n,&n\bmod4\in\{1,2\}.
\end{cases}
\]
源文拼字规则对每个 \(j\) 分别在倒序 \(\mu\) 中把 \(-j,-j-1\) 读成 N,E，在正序 \(\mu\) 中把 \(j,j+1\) 读成 N,E；最后另读 \(j=0\) 的两段，其中正段按源文删去末字符。

**定理191.1（三个端点的 Type B 显式原像）。** 对每个 \(n\ge1\)，
\[
\boxed{\zeta_B(N^nE^n)=Z_n,\qquad \zeta_B((EN)^n)=F_n.}
\]
对每个 \(n\ge2\)，令
\[
W_n=(EN)^{n-2}E^2N^2,
\]
则
\[
\boxed{\zeta_B(W_n)=H_n.}
\]
由于 \(\zeta_B\) 是双射，这三个源字也就是相应的唯一原像。

**证明。** 三个源字的 \((e_i)\) 分别为
\[
(0^n),\qquad(1,2,\ldots,n),\qquad(1,2,\ldots,n-2,n,n).
\]
因此零端点的 \(\mu\) 在普通末项分支为 \((-1,-2,\ldots,-n)\)，在特殊分支为 \((-1,\ldots,-(n-1),n+1)\)。普通分支的拼字段依次为
\[
N,(EN)^{n-1},E,
\]
特殊分支为
\[
N,E,N,(EN)^{n-2},E,
\]
两者都等于 \((NE)^n\)。一阶特殊分支没有负项，仍直接给出 NE。

满端点的 \(\mu\) 在普通分支全为0，在特殊分支为 \((0^{n-1},1)\)。普通分支的最后两个零段各给 \(N^n\)；特殊分支的 \(j=1\) 正段给 N，倒序零段给 \(N^{n-1}\)，最后正段删尾后给 \(N^n\)。故两种分支均输出 \(N^{2n}\)。

近满源字的 \(\mu\) 为
\[
\boxed{
\mu_B(W_n)=
\begin{cases}
(0^{n-2},1,0),&n\bmod4\in\{0,3\},\\
(0^{n-2},1,1),&n\bmod4\in\{1,2\}.
\end{cases}}
\]
普通分支中，\(j=1\) 正段给 N，倒序零段给 \(N^{n-1}\)，最后正段删尾后给 \(N^{n-1}E\)。特殊分支中，相应三段分别为 \(N^2,N^{n-2},N^{n-1}E\)。合计均为 \(N^{2n-1}E\)。证毕。

这一证明显式覆盖 \(n\bmod4\) 的两个分支，不能把普通末项公式无分支地套到所有阶数。

## 191.4 Type C 像与近满面积闭式

Type C 使用正序向量
\[
a_i=i-e_i.
\]
其拼字规则在外层指标 \(i\) 上，正序把 \(-i-1,-i\) 读成 E,N，倒序把 \(i+1,i\) 读成 E,N。

对 \(N^nE^n\) 有 \(a=(1,2,\ldots,n)\)，拼字输出 \(N(EN)^{n-1}E=(NE)^n\)。对 \((EN)^n\) 有 \(a=(0^n)\)，最后正序与倒序各输出 \(N^n\)。结合定理191.1得到
\[
\boxed{\Phi_{CB}(Z_n)=Z_n,\qquad\Phi_{CB}(F_n)=F_n\qquad(n\ge1).}
\]

对近满源字 \(W_n\)，有
\[
a(W_n)=(0^{n-2},-1,0).
\]
外层 \(i=1\) 先由唯一的 \(-1\) 给出一个 N；外层 \(i=0\) 的正段给出 \(N^{n-2}EN\)，倒段给出 \(N^{n-1}\)。因此
\[
\boxed{\zeta_C(W_n)=N^{n-1}EN^n,}
\]
从而
\[
\boxed{\Phi_{CB}(H_n)=N^{n-1}EN^n\qquad(n\ge2).}
\]

记 \(P_n=N^{n-1}EN^n\)。按原移位 ballot 路径的逐 N 步面积规则，其面积向量恰为
\[
(0,1,\ldots,n-2,\;n-2,n-1,\;n-2,n-3,\ldots,1).
\]
第一段是首个 E 之前的贡献；中间两项来自高度 \(n-1,n\) 的两个 N；末段来自反对角线侧容量。于是
\[
\begin{aligned}
\operatorname{area}(P_n)
&=\frac{(n-1)(n-2)}2+(2n-3)+\frac{(n-1)(n-2)}2\\
&=n^2-n-1.
\end{aligned}
\]
所以
\[
\boxed{s_{CB}(H_n)=n^2-(n^2-n-1)=n+1.}
\]

## 191.5 任意阶排除定理

**定理191.2（跨类型余面积的近满端点障碍）。** 对每个 \(n\ge2\)，固定的 \(s_{CB}\) 都不是 area partner；原始面积读数 \(\operatorname{area}\circ\Phi_{CB}\) 则在每个 \(n\ge1\) 已被零、满端点排除。

**证明。** 面积 \(n^2-1\) 的纤维只有 \(H_n\)。若 \(s_{CB}\) 是 partner，则 \(q,t\) 对称性迫使它在该纤维取值1。然而第191.4节给出实际值 \(n+1\)，而 \(n+1>1\)。矛盾。原始面积读数在 \(Z_n,F_n\) 上分别取值 \(0,n^2\)，与必要值 \(n^2,0\) 不同。证毕。

这里的失败不是有限联合分布拟合不足，也不是权重尚未调好：它发生在唯一面积纤维上，任何具有相同跨类型余面积值的定义都继承同一障碍。有限穷举没有进入证明。

## 191.6 有限复核、独立端与正式见证

- 主端：`src/typeb/transport/cross_type_zeta_coarea_obstruction.py`；
- 独立端：`测试/只读跨类型Zeta余面积障碍验证.py`；
- 专项：`测试/test_cross_type_zeta_coarea_obstruction.py`；
- 唯一正式见证：`见证/运输/cross-type-zeta-coarea-obstruction.json`，28608字节，SHA-256 为 `b55e75a6d8dabd532ff562d49f002be7ed9926c4f8cef53d799dcfdff768b77d`。

主端调用既有路径、面积和 Type B／C zeta 接口。独立端只使用标准库，不导入 `typeb`，不读写文件，独立重建平衡字、移位 ballot 路径、逐 N 步面积、两套面积向量与拼字规则。主端、独立端普通模式与 `python3 -O` 输出逐字节一致；主端拒绝优化模式和覆盖既有见证。

一至六阶分别穷尽2、6、20、70、252、924个平衡字和同数路径，共1274个跨类型复合。每阶核对两个 zeta 像集都与完整路径集精确相等、显式源字与穷举逆表一致，并记录余面积联合分布。联合单元数依次为2、6、18、51、120、266，共463个；只有一阶联合对称。二至六阶的首个非对称单元分别为
\[
[1,3,1,0],\ [1,7,1,0],\ [1,14,1,0],\ [1,23,1,0],\ [1,34,1,0].
\]
二至六阶近满单元 \((n^2-1,n+1)\) 的重数均为1，而必要单元 \((n^2-1,1)\) 均为空。三个源字族在一至十、二十、五十阶形成35条重放记录；这些计算只校准实现，不替代第191.3—191.5节的任意阶证明。

```bash
PYTHONPATH=src python3 -u src/typeb/transport/cross_type_zeta_coarea_obstruction.py --verify
python3 测试/只读跨类型Zeta余面积障碍验证.py
python3 -O 测试/只读跨类型Zeta余面积障碍验证.py
PYTHONPATH=src python3 -u 测试/test_cross_type_zeta_coarea_obstruction.py
```

## 191.7 证据边界与本轮停止裁决

本轮只排除固定方向 \(\zeta_C\circ\zeta_B^{-1}\) 的原始面积与余面积读数。结论不覆盖相反方向 \(\zeta_B\circ\zeta_C^{-1}\)，不覆盖所有 zeta 复合、其他非线性泛函或未来独立机制；本轮没有扫描这些方向，也不应以近满障碍为由继续添加权重或端点补丁。

本轮未读取保存目标、未调用求解器，未构造自然 area partner、实际个体第二指数、任意阶实际保存目标或完整目标分解，原问题仍未解决。第185轮完成后，只按用户同一授权制作并逐字节核验第176—185轮更新包；不上传 GitHub，不集中执行全仓测试，不自动开始第186轮。

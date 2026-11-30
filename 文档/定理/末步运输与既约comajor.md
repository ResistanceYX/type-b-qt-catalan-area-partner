# 末步运输、既约 comajor 与联合因子化

> 本页是该主题的正式正文，保留原 [原成果第 35 节](末步运输与既约comajor.md)的稳定编号。当前结论见[成果总览](../../成果.md)；历史试错见 `思维过程/`。

## 35. 最大条目运输、既约 comajor 与联合生成函数因子化

第 3 节已经证明末步 $E\to N$ 给出 E 结尾路径与 N 结尾路径之间的完美匹配。本节不把该旧匹配重新列为新成果，而是研究它在二行标准表、descent 和 cocharge 上的精确运输，并由此推出联合生成函数恒等式；在未完成独立查新前不使用“新恒等式”的原创性措辞。

### 35.1 最大条目换行与 descent 递推

令 $P$ 为任意长度 $2n-1$ 的 ballot 前缀，即奇长度 meander。两个扩字 $PE$ 与 $PN$ 都属于 $\mathcal E_n$，并且每个 $D\in\mathcal E_n$ 都有唯一的这种前缀 $P$ 和末步选择。对任意 ballot 字 $w$，记其 descent 集合、descent 数和 comajor 为

$$
\operatorname{Des}(w)=\{i:w_iw_{i+1}=NE\},\qquad
\operatorname{des}(w)=|\operatorname{Des}(w)|,
$$

$$
\operatorname{cc}(w)=\sum_{i\in\operatorname{Des}(w)}(|w|-i),
\qquad
\operatorname{maj}(w)=\sum_{i\in\operatorname{Des}(w)}i.
$$

这里允许奇长度和空字；空字的三个统计量均为零。令 $\varepsilon(P)=1$ 表示 $P$ 以 N 结尾，否则令 $\varepsilon(P)=0$。

**定理 35.1（最大条目运输）。** 在 $PE$ 对应的二行表中，最大条目 $2n$ 位于第二行末尾；在 $PN$ 对应的二行表中，最大条目位于第一行末尾。从两个表中删去这个最大条目，都得到同一个 $T(P)$。此外，

$$
\operatorname{cc}(PE)=\operatorname{cc}(P)+\operatorname{des}(P)+\varepsilon(P),
\qquad
\operatorname{cc}(PN)=\operatorname{cc}(P)+\operatorname{des}(P),
$$

$$
\operatorname{des}(PE)=\operatorname{des}(P)+\varepsilon(P),
\qquad
\operatorname{des}(PN)=\operatorname{des}(P),
$$

以及

$$
\operatorname{maj}(PE)=\operatorname{maj}(P)+(2n-1)\varepsilon(P),
\qquad
\operatorname{maj}(PN)=\operatorname{maj}(P).
$$

**证明。** 最大条目的位置就是末步字母所在的行；删去它不影响其他条目，故得到同一个前缀表。对任意旧 descent $i$，其位置不变，但 comajor 权重从 $|P|-i$ 变为 $|P|+1-i$，所以每个旧 descent 额外贡献 1。追加 N 不产生新 descent；追加 E 恰在 $P$ 以 N 结尾时于位置 $2n-1$ 产生新 descent，其 comajor 权重为 1、major 权重为 $2n-1$。由此同时得到全部六式。证毕。

特别地，末步覆盖 $PE\to PN$ 满足

$$
\Delta\operatorname{cc}=\Delta\operatorname{des}=-\varepsilon(P),
\qquad
\Delta\operatorname{maj}=-(2n-1)\varepsilon(P).
$$

所以 comajor 恰在 $P$ 以 N 结尾的末步边上减少 1，在其他末步边上保持不变。前一类边共有

$$
\boxed{\binom{2n-2}{n-1}}
$$

条，因为删去 $P$ 的最后一个 N 后得到任意长度 $2n-2$ 的 ballot 前缀。后一类边数为

$$
\binom{2n-1}{n}-\binom{2n-2}{n-1}
=\boxed{\binom{2n-2}{n}}.
$$

这只是末步边对 comajor 的局部分类，不表示所有这些边都能进入目标链分解。

### 35.2 既约 comajor 的不变性及最大值

定义**既约 comajor**

$$
R(w)=\operatorname{cc}(w)-\operatorname{des}(w).
$$

由定理 35.1，对任意非空 ballot 字 $w=Pz$，其中 $z$ 是最后一个字母，都有

$$
\boxed{R(Pz)=\operatorname{cc}(P).}
$$

因此

$$
\boxed{R(PE)=R(PN)=\operatorname{cc}(P),}
$$

即 $R$ 在第 3 节的整个末步完美匹配上不变，而 area 在每一对中增加 1。

为确定 $R$ 的上界，先注意同一字中的两个 descent 不可能相邻：位置 $i$ 的 NE 使下一位为 E，故位置 $i+1$ 不可能再以 N 开始。对长度 $m$ 的字，第 $j$ 个 descent 的位置至少为 $2j-1$，其 comajor 权重至多 $m-2j+1$。于是

$$
\operatorname{cc}(w)\le \left\lfloor\frac{m^2}{4}\right\rfloor .
$$

等号由从位置 1 开始的交替字 $(NE)^{m/2}$（m 为偶数）或 $(NE)^{(m-1)/2}N$（m 为奇数）唯一取得。

**定理 35.2（既约 comajor 的端点）。** 对任意 $D\in\mathcal E_n$，

$$
\boxed{0\le R(D)\le n(n-1).}
$$

最大值恰在

$$
(NE)^n
\qquad\text{与}\qquad
(NE)^{n-1}NN
$$

两条路径取得，它们正是一个末步匹配对。

**证明。** 非负性来自每个 comajor 权重都至少为 1。写成 $D=Pz$，则 $P$ 的长度为 $2n-1$ 且 $R(D)=\operatorname{cc}(P)$。代入上述长度 $m$ 的上界即得 $n(n-1)$。等号要求 $P=(NE)^{n-1}N$，而两种末步扩字都合法，故恰有所列两条路径。证毕。

### 35.3 area 与既约 comajor 的联合因子化

令 $\mathcal P_{2n-1}$ 为所有长度 $2n-1$ 的 ballot 前缀，并定义

$$
M_n(q,t)=\sum_{P\in\mathcal P_{2n-1}}
q^{\operatorname{area}(PE)}t^{\operatorname{cc}(P)}.
$$

**定理 35.3（联合因子化）。** 对任意 $n\ge1$，

$$
\boxed{
\sum_{D\in\mathcal E_n}q^{\operatorname{area}(D)}t^{R(D)}
=(1+q)M_n(q,t).
}
$$

特别地，若 $A_n(q)=\sum_{D\in\mathcal E_n}q^{\operatorname{area}(D)}$，则

$$
\boxed{A_n(q)=(1+q)M_n(q,1),\qquad A_n(-1)=0.}
$$

**证明。** 按唯一分解 $D=PE$ 或 $D=PN$ 分组。两组共享同一个 $P$，由定理 2.1 有 $\operatorname{area}(PN)=\operatorname{area}(PE)+1$，由定理 35.2 前的恒等式有两者相同的 $R=\operatorname{cc}(P)$。每个 $P$ 因而贡献

$$
q^{\operatorname{area}(PE)}t^{\operatorname{cc}(P)}
+q^{\operatorname{area}(PN)}t^{\operatorname{cc}(P)}
=(1+q)q^{\operatorname{area}(PE)}t^{\operatorname{cc}(P)}.
$$

对全部奇长度 meander 求和即得第一式；令 $t=1$ 得第二式。证毕。

在 $q=t=1$ 处，这也回到已知计数

$$
M_n(1,1)=\binom{2n-1}{n},
\qquad
(1+1)\binom{2n-1}{n}=\binom{2n}{n}.
$$

### 35.4 精确反例、见证与证据边界

$R$ 的运输不变性并不使它成为目标 partner。二阶唯一零面积路径为 NENE，其

$$
R(\mathrm{NENE})=\operatorname{cc}(\mathrm{NEN})=2,
$$

而固定二阶参考目标在零面积处要求的 partner 指数为 4。因此 $R$ 本身在二阶即被排除。该反例只否定 $R$ 本身，不否定其他跨形状 cocyclage、晶体能量或更复杂的运输统计量。

`src/typeb/transport/terminal_transport.py` 固化上述定义和恒等式，`见证/运输/terminal-transport.json` 记录一至九阶 66196 条路径、33098 个末步匹配对、全部 descent／cocharge 运输、联合分布因子化和端点检查。`测试/只读末步运输验证.py` 仅用标准库独立重算全部四个顶层字段，不导入项目模块、不读取目标文件、不写文件；固定二阶数值 4 只用于证伪。见证 SHA-256 为

```text
07d2e56a6bbb87c274e5b87f1c2cb616eefc329fe167cabdb30f2047163eee5a
```

本段没有新增正式链，链数、覆盖数和覆盖率均不变。既约 comajor 的有限分布还显示一至六阶填满 $[0,n(n-1)]$，但本段没有给出任意阶无空缺证明，故不把这一观察登记为定理。

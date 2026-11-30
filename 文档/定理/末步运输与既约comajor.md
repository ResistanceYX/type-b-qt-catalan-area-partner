# 末步运输、既约 comajor 与联合因子化

本模块对应 [`成果.md`](../../成果.md) 第 35 节。第 3 节的 E／N 结尾完美匹配是旧成果；本模块新增它在二行表与 cocharge 上的运输规律，不提供 area partner，也不增加正式链。

## 1. 最大条目运输

对每个奇长度 meander $P$，扩字 $PE$ 与 $PN$ 都是 Type B 路径。在二行标准表中，最大条目 $2n$ 分别位于第二行末尾与第一行末尾；删去最大条目后，两表都等于 $T(P)$。

令 $\varepsilon(P)=1$ 表示 $P$ 以 N 结尾，否则为 0。定理 35.1 给出

$$
\operatorname{cc}(PE)=\operatorname{cc}(P)+\operatorname{des}(P)+\varepsilon(P),
\qquad
\operatorname{cc}(PN)=\operatorname{cc}(P)+\operatorname{des}(P),
$$

以及 descent 数和 major 的对应递推。因此末步覆盖 $PE\to PN$ 使 comajor 减少 $\varepsilon(P)$：恰有 $\binom{2n-2}{n-1}$ 条末步边使其减少 1，另有 $\binom{2n-2}{n}$ 条使其不变。

## 2. 既约 comajor

定义

$$
R(w)=\operatorname{cc}(w)-\operatorname{des}(w).
$$

若 $w=Pz$，则

$$
\boxed{R(Pz)=\operatorname{cc}(P).}
$$

所以 $R(PE)=R(PN)$，而两条路径的 area 相差 1。任意长度 $m$ 的 ballot 字满足 $\operatorname{cc}\le\lfloor m^2/4\rfloor$，证明只利用 NE descent 互不相邻。由此

$$
0\le R(D)\le n(n-1),
$$

且上界恰由 $(NE)^n$ 与 $(NE)^{n-1}NN$ 取得。

## 3. 联合生成函数

令

$$
M_n(q,t)=\sum_{P\in\mathcal P_{2n-1}}q^{\mathrm{area}(PE)}t^{\mathrm{cc}(P)}.
$$

定理 35.3 证明

$$
\boxed{\sum_{D\in\mathcal E_n}q^{\mathrm{area}(D)}t^{R(D)}=(1+q)M_n(q,t).}
$$

取 $t=1$ 得面积总生成函数的 $1+q$ 因子及 $A_n(-1)=0$。这是匹配与运输恒等式的推论，不是目标链分解。

## 4. 止损边界与计算入口

二阶唯一零面积路径 NENE 有 $R=2$，而固定参考目标要求 partner 指数 4，所以 $R$ 本身不是答案。这不排除其他跨形状晶体能量或运输统计量。一至六阶 $R$ 填满整数区间只是有限观察，本模块没有任意阶无空缺定理。

```bash
python3 测试/只读末步运输验证.py terminal-transport.json
python3 terminal_transport.py --verify terminal-transport.json
python3 -m unittest 测试/test_第31轮A.py -v
```

正式见证记录一至九阶 66196 条路径和 33098 个匹配对。只读验证器独立重算全部四个顶层字段，不导入项目模块、不读取目标文件、不写文件；有限回归不代替第 35 节的一般证明。

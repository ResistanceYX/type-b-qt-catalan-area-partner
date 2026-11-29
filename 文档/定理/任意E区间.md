# 任意 E 数 NDN 坐标

本页导航 [`成果.md`](../../成果.md) 第 32 节。第 28 轮把两 E 理论推广到任意 E 数，但没有修改当前链族。第 29 轮的 E 盈余面积公式、任意次提升和孤立换顶纤维是续篇，见 [`E盈余与迭代`](E盈余与迭代.md) 及 `成果.md` 第 33 节。

## 1. N 块面积与换顶格

任意合法路径写为

$$
[a_0,a_1,\ldots,a_e]_e
=N^{a_0}EN^{a_1}E\cdots EN^{a_e},
\qquad
\sum_{i=0}^e a_i=2n-e.
$$

定理 32.1 给出

$$
\mathrm{area}
=n^2-\binom{e+1}{2}-\sum_{i=1}^e i a_i.
$$

若链顶参数为 $(m,L,r)$，推论 32.2 的代数筛选为

$$
\sum_{i=1}^e i a_i=2r+m-\binom{e+1}{2}.
$$

它只核对链顶面积，不证明链存在。

固定 $n,e$ 时，面积保持差向量构成

$$
\Lambda_e=\left\{\delta a\in\mathbb Z^{e+1}:
\sum_i\delta a_i=0,\ \sum_i i\,\delta a_i=0\right\},
\qquad
\operatorname{rank}\Lambda_e=e-1\quad(e\ge1).
$$

两 E 特化为一维滑动 $(-1,2,-1)$。高 E 的额外方向仍须另查路径合法性和链构造。

## 2. 根行与根数坐标

对上端 $[a_0,\ldots,a_e]_e$ 所对应的 NDN 区间，根差集分成 $e+1$ 条行链，长度依次为

$$
a_0-1,\ a_1,\ \ldots,\ a_e.
$$

每行内部顺序固定，异行根两两不可比。因此任意行交错都是饱和区间，精确线性扩展数为

$$
\frac{(2n-e-1)!}{(a_0-1)!\prod_{i=1}^e a_i!}.
$$

强制首根 $(0,1)$ 后，分母首项改为 $(a_0-2)!$，分子改为 $(2n-e-2)!$。

定理 32.6 给出任意根数向量的唯一当前字。末行尚未完成时有 $e+2$ 个 N 块；末行最后一个根执行末步 $E\to N$，E 数减 1，末两块合并。两 E 时精确恢复第 29.1 节坐标。

## 3. 参数步与奇偶边界

连续固定 E 数、保持最小面积 $m$ 的 NDN 提升满足

$$
L_{\mathrm{new}}=L_{\mathrm{old}}+2n-e-1,
\qquad
r_{\mathrm{new}}=r_{\mathrm{old}}+\frac e2,
\qquad
k_{\mathrm{new}}=k_{\mathrm{old}}+\frac e2.
$$

若要求相邻两步的 $r$ 都为整数，则这种提升要求 $e$ 为偶数。该整性筛选不表示奇 E 链不存在。第 29 轮已证明任意次提升可经过半整数参数步骤继续进行，并给出精确同余判据，见 [`E盈余与迭代`](E盈余与迭代.md)。

## 4. 复现入口

```bash
python3 ndn_coordinates.py \
  --max-n 9 --exhaustive-max-n 6 --parameter-max-n 30 \
  --output ndn-coordinates.rebuilt.json
python3 ndn_coordinates.py --verify ndn-coordinates.json
python3 测试/只读NDN验证.py ndn-coordinates.json
python3 -O 测试/只读NDN验证.py ndn-coordinates.json
```

项目侧入口确定性重建全部聚合记录；标准库只读入口独立实现路径、area、根理想和覆盖，并重新重放所有登记状态。重新生成必须写入新文件，已有文件只有显式 `--force` 才能覆盖。

## 5. 证据边界

- 任意阶依据是第 32 节代数与根偏序证明，不是有限路径数量。
- 本轮新增链数为 0，六至九阶链数和覆盖公式均不变。
- 面积端点筛选不给出基例、饱和区间或不相交性。
- 完整稳定区、完整路径分解、稳定分拆公式和自然 area partner 仍未解决。

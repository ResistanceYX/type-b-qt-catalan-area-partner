# E 盈余与 NDN 迭代

本页导航 [`成果.md`](../../成果.md) 第 33 节。第 29 轮改写第 28 轮面积坐标，证明任意次 NDN 提升闭式，并给出局部换顶滑动的无穷孤立顶族；正式链族没有修改。

## 1. 普通路径的 E 盈余

有 $e\ge1$ 个 E 的合法路径写为 $[a_0,\ldots,a_e]_e$。定义

$$
P_j=\sum_{i=0}^{j-1}a_i,
\qquad u_j=P_j-j.
$$

合法路径与满足下式的整数向量一一对应：

$$
u_j\ge0,
\qquad u_{j+1}\ge u_j-1,
\qquad u_e\le2(n-e).
$$

签名重建为

$$
a_0=1+u_1,
\qquad a_i=1+u_{i+1}-u_i\quad(1\le i<e),
\qquad a_e=2(n-e)-u_e.
$$

定理 33.1 给出

$$
\boxed{\mathrm{area}=(n-e)^2+\sum_{j=1}^e u_j.}
$$

零 E 时 area 为 $n^2$。这比第 32 节加权块和更直接：固定阶与 E 数后，面积只由盈余总和决定。

## 2. NDN 盈余和两端面积

NDN 上端要求 $u_j\ge1$，故写 $v_j=u_j-1$。向量 $v$ 正是旧顶在低一阶的普通盈余。令

$$
V=\sum_jv_j,
\qquad R=2n-e-1.
$$

定理 33.2 给出

$$
\mathrm{area}(NTN)=(n-e)^2+e+V,
$$

$$
\mathrm{area}(NET)=(n-1-e)^2+V=\mathrm{area}(T),
$$

两端面积差为 $R$。稳定端点筛选等价于

$$
V+2r+m=eR.
$$

它仍只是参数条件，不是基例或不相交链存在定理。

## 3. 任意次提升

旧链阶为 $n_0$，顶签名为 $b$，E 数固定为 $e$。经过 $\ell$ 次提升后，顶签名为

$$
b^{(\ell)}=b+\ell(1,0,\ldots,0,1),
\qquad N=n_0+\ell.
$$

定义

$$
\Delta_\ell=\ell(2n_0-e)+\ell^2.
$$

定理 33.4 给出

$$
L_\ell=L_0+\Delta_\ell,
\qquad r_\ell=r_0+\frac{\ell e}{2},
\qquad k_\ell=k_0+\frac{\ell e}{2}.
$$

顶面积同样增加 $\Delta_\ell$。证明只需归纳使用 NE 面积保持、NDN 两端面积恒等式和第 32 节根行饱和性。

参数整性精确等价于

$$
2r_0+\ell e\equiv0\pmod2.
$$

奇 E 在整数 $r_0$ 下呈现“半整数、整数”的两步周期，但半整数步骤的链仍然存在。

第 $\ell$ 步区间的行长为

$$
b_0+\ell-1,
\quad b_1,\ldots,b_{e-1},
\quad b_e+\ell.
$$

总根数为 $R_\ell=2(n_0+\ell)-e-1$，全部行交错数由定理 33.6 的多项式公式给出。

## 4. 相邻滑动有无穷孤立顶

签名滑动

$$
S_i(a)=a-e_i+2e_{i+1}-e_{i+2}
$$

在盈余中只是相邻单位运输。对每个 $e\ge5$，在阶 $e+1$ 取

$$
\widehat v=(2,2,1,0^{e-3}),
\qquad
\widetilde v=(0,2,2,1,0^{e-4}).
$$

两者均为合法 NDN 顶，面积均为 $e+6$。定理 33.7 逐移动证明 $\widehat v$ 没有任何合法相邻运输，所以同面积纤维不连通。

最小反例：

```text
n = 6, e = 5, area = 11
isolated = [4,1,0,0,1,1]_5
other    = [2,3,1,0,0,1]_5
components = [4,1]
```

这只否定“用相邻滑动遍历全部换顶”的设想，不否定全局换顶、跨 E 数递推或其他链构造。

## 5. 复现入口

```bash
python3 ndn_slack.py \
  --max-n 9 --iteration-base-max-n 6 --iteration-steps 3 \
  --parameter-max-n0 12 --parameter-steps 30 \
  --isolated-max-e 30 --component-max-e 9 \
  --output ndn-slack.rebuilt.json
python3 ndn_slack.py --verify ndn-slack.json
python3 测试/只读NDN盈余验证.py ndn-slack.json
python3 -O 测试/只读NDN盈余验证.py ndn-slack.json
```

项目侧入口确定性重建紧凑见证；标准库入口独立实现路径、area、根坐标、实际迭代链和孤立纤维，不导入项目模块、不读取目标、不写文件。已有输出只有显式 `--force` 才能覆盖。

## 6. 证据边界

- 任意阶依据是定理 33.1—33.7，不是有限路径数量。
- 不同迭代行交错共享端点，不能计作新增两两不相交链。
- 本轮新增正式链数为 0，链数、覆盖数和相对覆盖率均不变。
- 半整数参数不妨碍饱和链存在，整数标签与链存在必须分开表述。
- 完整稳定区、完整路径分解、稳定分拆公式和自然 area partner 仍未解决。

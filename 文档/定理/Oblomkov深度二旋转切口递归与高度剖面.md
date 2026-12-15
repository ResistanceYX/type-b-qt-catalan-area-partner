# 264. Oblomkov 深度二旋转切口递归与高度剖面

**第258轮。** 本轮把第257轮的旋转首返律改写为显式逆纤维，联合标记高度、本原分量数与 \(\ell\)，并把完整高度剖面接入带组件切口的生成状态。所得结果包含有限相邻递推、\(q\)-泛函方程、含 \(\ell\) 的高平移尾，以及星号实际核必须保留 \(N_2\) 的四阶反例；不把双边切口表示提升为基层完整闭式。

## 264.1 旋转逆纤维与超额律

沿用第257轮的 Dyck 字、坐标 \(b\)、高度 \(h\)、本原分量数 \(c\)、总超额 \(e=h-c\) 和统计量 \(\ell\)。非空 Dyck 字唯一分解为

\[
A=(1W0)A_0,
\]

其中 \(1W0\) 是首个本原分量，\(A_0\) 是其余本原分量的拼接。旋转首返中的另一个字为

\[
B=A_0W.
\]

### 引理264.1（逆纤维与超额律）

对任意 Dyck 字 \(B\) 和整数 \(0\le r\le c(B)\)，把 \(B\) 的前 \(r\) 个本原分量记为 \(A_0\)，其余部分记为 \(W\)，并定义

\[
\tau_r(B)=(1W0)A_0.
\]

则 \(\tau_r(B)\) 穷尽旋转 \(A\mapsto A_0W\) 的全部逆像，且每个逆像恰出现一次；逆纤维的大小为 \(c(B)+1\)。若 \(n=h(B)\)、\(r=c(A_0)\)，则

\[
h(A)=n+1,\qquad c(A)=r+1,\qquad e(A)=n-r,
\]

并且

\[
\boxed{\ell(A)=\ell(B)+n-r=\ell(B)+e(A).}
\]

**证明。** 首本原分量分解的唯一性给出 \(\tau_r\) 的逆运算，故没有重复或遗漏。第257轮旋转首返律给出

\[
\ell(A)=\ell(B)+h(W)+e(A_0).
\]

而

\[
h(W)+e(A_0)=h(W)+h(A_0)-c(A_0)=n-r.
\]

同时 \(h(A)=n+1\)、\(c(A)=r+1\)，所以 \(n-r=e(A)\)。证毕。

这条超额律很关键：旋转增加的 \(\ell\) 只依赖目标字的 \(h-c\)，不再依赖 \(W\) 与 \(A_0\) 的分别高度。

## 264.2 联合 \((h,c,\ell)\) 的有限递归

定义

\[
G_{n,c}(q)=\sum_{\substack{h(A)=n\\c(A)=c}}q^{\ell(A)},
\qquad G_{0,0}=1.
\]

对 \(n\ge1\)，有 \(G_{n,0}=0\)；对 \(c>n\)，有 \(G_{n,c}=0\)。

### 定理264.2（后缀和递推、相邻递推与泛函方程）

对 \(n\ge0\)、\(0\le r\le n\)，

\[
\boxed{G_{n+1,r+1}(q)=q^{n-r}\sum_{s=r}^{n}G_{n,s}(q).}
\]

等价地，对 \(n,c\ge1\)，

\[
\boxed{G_{n,c}=q^{n-c}G_{n-1,c-1}+qG_{n,c+1}.}
\]

令

\[
\mathcal G(z,q,t)=\sum_{n,c}G_{n,c}(q)z^n t^c,
\]

则形式级数满足

\[
\boxed{(q-t)\mathcal G(z,q,t)
=q-t+zqt\,\mathcal G(zq,q,1)-zt^2\,\mathcal G(zq,q,t/q).}
\]

**证明。** 第一式直接来自引理264.1：固定 \(B\) 时，\(c(B)\) 取遍可能的 \(s\)，而每个 \(B\) 对每个 \(0\le r\le s\) 恰有一个逆像。把第一式中的 \((n+1,r+1)\) 改写为 \((n,c)\)，再将 \(c\) 换成 \(c+1\)，两式作差即得相邻递推。

对第一式乘以 \(z^{n+1}t^{r+1}\) 求和，并使用

\[
\sum_{r=0}^{c}q^{n-r}t^{r+1}
=q^n\left[\frac{t}{1-t/q}-\frac{t^2}{q}\frac{(t/q)^c}{1-t/q}\right],
\]

整理后得到泛函方程。右侧代入 \(zq\) 会提高 \(z\)-阶；逐系数验证必须先固定 \(z\)-阶截断。证毕。

低阶系数为

\[
\begin{gathered}
G_{1,1}=1,\qquad G_{2,1}=q,\qquad G_{2,2}=1,\\
G_{3,1}=q^2+q^3,\qquad G_{3,2}=q+q^2,\qquad G_{3,3}=1,\\
G_{4,1}=q^3+q^4+2q^5+q^6,\\
G_{4,2}=q^2+q^3+2q^4+q^5,\\
G_{4,3}=q+q^2+q^3,\qquad G_{4,4}=1.
\end{gathered}
\]

当 \(q=1\) 时，泛函方程退化到本原分量 Catalan 分解，并有

\[
\mathcal G(z,1,t)=\frac1{1-ztC(z)}.
\]

因此本轮递推确实包含顺序敏感的 \(\ell\)，不是把 \(\ell\) 错并入第257轮已经排除的高度线性平移塔。

## 264.3 全高度剖面的旋转切口表示

记 \(N_W(t)\) 为 \(b(W)\) 中高度 \(t\) 的重数，定义

\[
P_{\mathbf u}(W)=\prod_{t\ge1}u_t^{N_W(t)}.
\]

对 \(A=(1W0)A_0\)，坐标满足

\[
b(A)=(1,)+\bigl(b(W)+1\bigr)+b(A_0),
\]

故

\[
N_A(1)=1+N_{A_0}(1),\qquad
N_A(t)=N_W(t-1)+N_{A_0}(t)\quad(t\ge2).
\]

引入全高度剖面生成函数和带组件边界的双边切口变换

\[
\mathcal F_{\mathbf u}(z,q)
=\sum_W z^{h(W)}q^{\ell(W)}P_{\mathbf u}(W),
\]

\[
\mathcal C_{\mathbf p,\mathbf s}(z,q)
=\sum_{A,B}z^{h(AB)}q^{\ell(AB)}P_{\mathbf p}(A)P_{\mathbf s}(B).
\]

再令

\[
R_q\mathbf u=(u_1/q,u_2,u_3,\ldots),\qquad
S\mathbf u=(u_2,u_3,\ldots).
\]

### 定理264.3（切口表示与含 \(\ell\) 的高平移尾）

全高度剖面生成函数满足

\[
\boxed{\mathcal F_{\mathbf u}(z,q)
=1+zu_1\,\mathcal C_{R_q\mathbf u,S\mathbf u}(zq,q).}
\]

特别地，固定后缀 \(Z\) 时，令

\[
u_t^{(Z,k)}=v^{\varepsilon(t+k)}x^{\lambda_Z(t+k)}y^{\mu_Z(t+k)},
\]

其中 \(\lambda_Z,\mu_Z,\varepsilon\) 沿用第257轮。则

\[
\mathcal F_{\mathbf u^{(Z,k)}}(z,q)
=\sum_W z^{h(W)}q^{\ell(W)}
v^{H_{\varepsilon_k}(W)}x^{H_{\lambda_{Z,k}}(W)}y^{H_{\mu_{Z,k}}(W)}.
\]

当 \(k\ge K(Z)=1+\max b(Z)\) 时（空集最大值按 \(0\) 计），

\[
u_t^{(Z,k)}=\omega:=v(xy)^{h(Z)}
\]

为常数，从而

\[
\boxed{\mathcal F_{\mathbf u^{(Z,k)}}(z,q)
=\mathcal G\!\left(zv(xy)^{h(Z)},q,1\right).}
\]

**证明。** 非空 \(A\) 用引理264.1的逆纤维表示。旋转律中的 \(q^{n-r}\) 与 \(u_1^{N_{A_0}(1)}\) 合并为 \((u_1/q)^r\)，而 \(q^nz^n\) 使切口变换在 \(zq\) 处求值；高度平移恰好给出 \(S\mathbf u\)。空字贡献常数项 \(1\)。

高平移层中，所有依赖 \(Z\) 的坐标重数均为零，只剩 \(\varepsilon=1\) 和 \(\lambda_Z=\mu_Z=h(Z)\)，故每个高度为 \(n\) 的字统一贡献 \(\omega^n\)。对 \(c\) 求和即得 \(\mathcal G(z\omega,q,1)\)。证毕。

这里推进的是**尾部**：第257轮的普通 Catalan 尾被替换为含 \(\ell\) 的显式 \(\mathcal G\) 尾。基层 \(k=0\) 仍需递归求值双边切口变换，不能借尾部宣称完整闭合。

## 264.4 空后缀、星号源核与星号实际核

### 推论264.4（可由标量三角决定的两侧特殊核）

空后缀时，

\[
\mathfrak s_\varnothing(A)=\ell(A)+h(A),\qquad
\mathfrak a_\varnothing(A)=\ell(A)+e(A),
\]

所以

\[
S^\varnothing_{n,c}=q^nG_{n,c},\qquad
A^\varnothing_{n,c}=q^{n-c}G_{n,c}.
\]

星号 \(Z=\star=`10`\) 时，\(X(\star,A)=e(A)\)，故星号源核满足

\[
\mathfrak s_\star(A)=\ell(A)+h(A)+e(A),
\qquad
\boxed{S^\star_{n,c}(q)=q^{2n-c}G_{n,c}(q).}
\]

因此空后缀两侧核和星号源核都可由定理264.2的标量递推直接计算。

反向交叉并不是同一情形。由第257轮公式，

\[
X(A,\star)=e(A)-N_A(2),
\qquad
\mathfrak a_\star(A)=\ell(A)+2e(A)-N_A(2).
\]

### 命题264.5（星号实际核的 \(N_2\) 障碍）

标量联合三角 \((h,c,\ell)\) 不能决定星号实际核。最小反例出现在四阶：

\[
A_1=`10110100`,\qquad A_2=`11100010`.
\]

二者满足

\[
(h,c,\ell)(A_1)=(h,c,\ell)(A_2)=(4,2,4),
\qquad e(A_1)=e(A_2)=2,
\]

但

\[
b(A_1)=(1,1,2,2),\qquad b(A_2)=(1,2,3,1),
\]

从而

\[
N_{A_1}(2)=2,\qquad N_{A_2}(2)=1.
\]

星号源核都为 \(10\)，星号实际核却分别为

\[
\mathfrak a_\star(A_1)=6,\qquad
\mathfrak a_\star(A_2)=7.
\]

等价地，\(X(\star,A_1)=X(\star,A_2)=2\)，而 \(X(A_1,\star)=0\)、\(X(A_2,\star)=1\)。前三阶逐字枚举没有同类反例。

所以，下一步至少需要 \(N_2\)-标记的切口状态，再推广到有限高度剖面；该反例不否定保留 \(N_2\) 后的递归，只否定仅保留 \((h,c,\ell)\) 的方案。

## 264.5 严格边界与本轮结论

本轮已经得到：

1. 旋转首返的显式逆纤维与 \(\ell(A)=\ell(B)+e(A)\)；
2. \((h,c,\ell)\) 的后缀和递推、有限相邻递推及 \(q\)-泛函方程；
3. 全高度剖面与 \(\ell\) 耦合的旋转切口生成表示；
4. 含 \(\ell\) 的高平移层显式 \(\mathcal G\) 尾；
5. 空后缀两侧核与星号源核的标量递推；
6. 星号实际核必须保留 \(N_2\) 或等价切口信息的四阶反例。

本轮**没有**证明：

- 基层双边高度剖面切口变换已经递归闭合；
- 完整 \(\ell\) 与两个有序交叉权的 Catalan 闭式；
- 完整源—实际核递归或 Catalan 闭式；
- 跨缺陷 Catalan 望远镜或任意缺陷源—实际相消；
- 缺陷7及以上的任意阶恒等式或闭式；
- 短高斯公式；
- 一般固定 \((j,a)\)、固定 \((j,a,S)\)、全局零缺陷或共同目标值；
- 任意 \(k\) 核公式、目标四支递归、一般边际；
- 自然 area partner 或原问题。

## 264.6 工程证书与定向验收

唯一正式见证为：

`见证/运输/oblomkov-depth-two-rotation-cut-recursion.json`

其封版信息为：

- 字节数：`32820`；
- SHA-256：`0569371128a63998bb441ce88e51ee4321ff875c8c8e0bae4e082b9dce3d094d`。

主端与独立端分别为：

- `src/typeb/transport/oblomkov_depth_two_rotation_cut_recursion.py`；
  SHA-256：`62eafc68838d4e83cd3c5d81579f2179828205edcda288d607c9bccd06138338`；
- `测试/只读Oblomkov深度二旋转切口递归验证.py`；
  SHA-256：`614bbc11c0a558298dd8ee6e1448cc5901e710251b89ba407e620a5a969856a2`。

独立端不导入项目模块，从平衡二进制字重新实现 Dyck 枚举、路径高度、\(b\)-坐标、\(\ell\)、交叉权、旋转逆纤维、递推、高度剖面、固定后缀核、星号核和尾部。

唯一见证保存：

- 6917条旋转逆纤维记录和27337项高度剖面坐标检查；
- 46个 \((h,c,\ell)\) 分布检查、6918个字级检查和466行分布；
- 10阶截断的 \(q\)-泛函方程空缺陷；
- 18495项固定后缀源—实际核检查；
- 星号源核与实际核重放、\(N_2\) 反例；
- 72个含 \(\ell\) 高平移尾分布检查和5634个字级检查；
- 全部严格未解边界。

只读复验命令为：

```bash
PYTHONPATH=src python -W error -m typeb.transport.oblomkov_depth_two_rotation_cut_recursion --verify
PYTHONPATH=src python -W error -O -m typeb.transport.oblomkov_depth_two_rotation_cut_recursion --verify
python -W error 测试/只读Oblomkov深度二旋转切口递归验证.py --verify
python -W error -O 测试/只读Oblomkov深度二旋转切口递归验证.py --verify
python -W error -m unittest 测试.test_oblomkov_depth_two_rotation_cut_recursion -v
python -W error -O -m unittest 测试.test_oblomkov_depth_two_rotation_cut_recursion -v
```

实际验收结果：四端普通／优化 `-W error --verify` 全部通过；本轮九项专项普通／优化分别为 `Ran 9 tests in 13.107s`、`Ran 9 tests in 26.993s`，均为 `OK`；第257轮九项直接前序回归双模式分别为 `Ran 9 tests in 9.340s`、`Ran 9 tests in 10.654s`，均为 `OK`。写后首次复验曾发现独立端项目根目录多取两级，已只修正该路径常量，独立端规范输出与正式见证均未改变。

第257轮专项是唯一需要例行执行的直接前序回归。不集中执行全仓测试，不覆盖唯一正式见证，不例行使用 `--force`，不制作更新包、不合并主项目、不上传，不自动开始第259轮。

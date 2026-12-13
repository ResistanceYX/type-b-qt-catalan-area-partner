# 上移位二项式几何包络与 Fibonacci 黄金渐近

分支01第016轮，2026-12-12。状态：任意参数数学证明、最小可执行形式化、独立标准库复核和针对性专项完成。

本轮主张编号：B01-T071—B01-T073。

## 1. 模型、精确比值与向上封闭

固定非负实数列 \(A_1,A_2,\ldots\)。对整数
\[
m\ge1,\qquad 1\le d\le m,\qquad r\ge m,
\]
定义上移位二项式类型和周期项
\[
V_{m,d}(r)=A_d\binom{r}{m-d},\qquad P_m(r)=\binom rm.
\]
称周期项在秩 \(r\) 支配类型 \(d\)，是指 \(P_m(r)\ge V_{m,d}(r)\)。固定类型和全族的首次支配秩分别记为
\[
R_d(m)=\min\{r\ge m:P_m(r)\ge V_{m,d}(r)\}\quad(m\ge d),
\]
\[
R^*(m)=\min\{r\ge m:P_m(r)\ge V_{m,d}(r)\ \text{对所有 }1\le d\le m\}.
\]
二项式比值随 \(r\to\infty\) 趋于0，且每个 \(m\) 只涉及有限多个类型，所以这两个最小值均存在。

由阶乘直接得到
\[
\boxed{
\frac{\binom{r}{m-d}}{\binom rm}
=\prod_{\ell=0}^{d-1}\frac{m-\ell}{r-m+d-\ell}.
}
\tag{1}
\]
固定 \(m,d\) 时，每个因子都随 \(r\) 严格下降。因此单类型支配向上封闭，并在下一个秩变为严格；全族支配也向上封闭。

该模型还可写成固定生成剖面
\[
W_d(z)=(1+z)A_dz^d,
\]
因为
\[
[z^m](1+z)^{r-1}W_d(z)
=A_d[z^{m-d}](1+z)^r
=A_d\binom{r}{m-d}.
\tag{2}
\]
这说明它与第015轮的卷积极限采用同一二项式语言，但系数列和统一包络是新的，不依赖接触路径或保存目标。

## 2. 定理 B01-T071：几何包络—增长双向判据

### 2.1 几何包络给出统一严格证书

设 \(\lambda>0\)，并且
\[
A_d\le\lambda^d\qquad(d\ge1).
\]
若整数 \(r\ge(1+\lambda)m\)，则对 \(0\le\ell<d\) 有
\[
r-m+d-\ell\ge\lambda m+d-\ell\ge\lambda m+1,
\]
而 \(0<m-\ell\le m\)。故
\[
0<\frac{m-\ell}{r-m+d-\ell}
\le\frac{m}{\lambda m+1}<\frac1\lambda.
\tag{3}
\]
将 \(d\) 个因子相乘，得到
\[
\frac{V_{m,d}(r)}{P_m(r)}
=A_d\prod_{\ell=0}^{d-1}\frac{m-\ell}{r-m+d-\ell}
<\frac{A_d}{\lambda^d}\le1.
\tag{4}
\]
所以
\[
\boxed{R^*(m)\le\left\lceil(1+\lambda)m\right\rceil,}
\tag{5}
\]
而且该秩及其后的所有非周期类型均被周期项严格支配。证明不需要区分 \(\lambda<1\) 与 \(\lambda\ge1\)。

### 2.2 固定类型的增长给出反向障碍

固定 \(d\)，若整数秩列满足
\[
\frac{r_m}{m}\longrightarrow\alpha>1,
\]
则由式(1)的每个因子分别取极限，
\[
\boxed{
\frac{A_d\binom{r_m}{m-d}}{\binom{r_m}{m}}
\longrightarrow A_d x^d,
\qquad x=\frac1{\alpha-1}.
}
\tag{6}
\]
这里 \(d\) 固定是必要条件；不能未经额外论证就把固定 \(d\) 极限与 \(d\) 随 \(m\) 增长交换。

再假设对每个 \(x>1/\lambda\)，都存在某个固定 \(d\) 使
\[
A_dx^d>1.
\tag{7}
\]
任取 \(1<\alpha<1+\lambda\)，则 \(x=1/(\alpha-1)>1/\lambda\)。先由式(7)选定 \(d\)，再沿 \(r_m=\lfloor\alpha m\rfloor\) 使用式(6)，可知充分大的 \(m\) 在该秩仍有类型 \(d\) 未被支配，即
\[
R^*(m)>\lfloor\alpha m\rfloor.
\]
故 \(\liminf R^*(m)/m\ge\alpha\)。令 \(\alpha\uparrow1+\lambda\)，与式(5)合并即得
\[
\boxed{\frac{R^*(m)}m\longrightarrow1+\lambda.}
\tag{8}
\]
这是一阶线性渐近的尖锐性，不是逐 \(m\) 精确首次秩公式。

## 3. 定理 B01-T072：固定正类型的临界常数

设 \(d\) 固定且 \(A_d>0\)，定义
\[
\boxed{\alpha_d=1+A_d^{1/d}.}
\tag{9}
\]
在 \(\alpha=\alpha_d\) 处，式(6)的极限恰为1；当 \(\alpha<\alpha_d\) 时极限大于1，当 \(\alpha>\alpha_d\) 时极限小于1。

对任意充分小的 \(\varepsilon>0\)，沿
\[
r_m^-=\lfloor(\alpha_d-\varepsilon)m\rfloor
\]
最终支配失败，故 \(R_d(m)>r_m^-\)；沿
\[
r_m^+=\lceil(\alpha_d+\varepsilon)m\rceil
\]
最终支配成立，故 \(R_d(m)\le r_m^+\)。两边除以 \(m\) 后令 \(m\to\infty\)，再令 \(\varepsilon\downarrow0\)，得到
\[
\boxed{\frac{R_d(m)}m\longrightarrow1+A_d^{1/d}.}
\tag{10}
\]
由于 \(R_d(m)\le R^*(m)\)，固定类型常数也给出全族首次秩的下界障碍；但不同 \(d\) 的首次控制者可以漂移，不能任意取单一类型的常数充当全族阈值。

## 4. 定理 B01-T073：Fibonacci 实例的黄金比统一渐近

### 4.1 系数、几何包络与正确指标的 Binet 公式

采用
\[
\mathcal F_0=\mathcal F_1=1,\qquad
\mathcal F_{d+2}=\mathcal F_{d+1}+\mathcal F_d,
\]
即 \(1,1,2,3,5,8,\ldots\)，并令 \(A_d=\mathcal F_d\)。记
\[
\varphi=\frac{1+\sqrt5}{2},\qquad
\psi=\frac{1-\sqrt5}{2}=-\frac1\varphi,
\qquad \varphi^2=\varphi+1.
\]
由初值和递推归纳可得
\[
\mathcal F_d\le\varphi^d\quad(d\ge0),
\qquad
\mathcal F_d<\varphi^d\quad(d\ge1).
\tag{11}
\]
因此可在一般判据中取 \(\lambda=\varphi\)。

与上述初值约定相匹配的 Binet 公式是
\[
\boxed{
\mathcal F_d=\frac{\varphi^{d+1}-\psi^{d+1}}{\sqrt5}.
}
\tag{12}
\]
指数必须是 \(d+1\)，不是 \(d\)；后者对应 \(\mathcal F_0=0,\mathcal F_1=1\) 的另一编号。由
\[
\mathcal F_d=\frac{\varphi^{d+1}}{\sqrt5}
\left(1-(\psi/\varphi)^{d+1}\right),
\qquad |\psi/\varphi|=\varphi^{-2}<1,
\]
得到
\[
\boxed{\mathcal F_d^{1/d}\longrightarrow\varphi.}
\tag{13}
\]
并且当 \(x>1/\varphi\) 时，
\[
\mathcal F_dx^d
=\frac{(\varphi x)^d}{\sqrt5}
\left[\varphi-\psi(\psi/\varphi)^d\right]
\longrightarrow\infty.
\tag{14}
\]
所以式(7)在 \(\lambda=\varphi\) 时成立。定义本实例的实际统一首次秩为 \(R_{\mathrm F}^*(m)\)，则
\[
\boxed{
\frac{R_{\mathrm F}^*(m)}m\longrightarrow1+\varphi
=\varphi^2=\frac{3+\sqrt5}{2}.
}
\tag{15}
\]
固定类型常数则为
\[
\alpha_d=1+\mathcal F_d^{1/d}\longrightarrow1+\varphi,
\]
例如
\[
\alpha_1=2,\qquad
\alpha_2=1+\sqrt2,\qquad
\alpha_3=1+\sqrt[3]3,\qquad
\alpha_4=1+\sqrt[4]5.
\]

### 4.2 无浮点的显式充分阈值

由式(4)和式(11)，任意整数
\[
r\ge U_{\mathrm F}(m):=\left\lceil\varphi^2m\right\rceil
=\left\lceil\frac{(3+\sqrt5)m}{2}\right\rceil
\tag{16}
\]
都给出全族严格支配，因此 \(R_{\mathrm F}^*(m)\le U_{\mathrm F}(m)\)。

该阈值可以完全用整数计算。因为 \(5m^2\) 对 \(m\ge1\) 从不是完全平方数，
\[
k:=\operatorname{isqrt}(5m^2)+1
=\lfloor m\sqrt5\rfloor+1
=\lceil m\sqrt5\rceil.
\]
令 \(s=m\sqrt5\)，则 \(k-1<s<k\)。对整数 \(3m+k\) 分奇偶讨论可得
\[
\left\lceil\frac{3m+s}{2}\right\rceil
=\left\lceil\frac{3m+k}{2}\right\rceil,
\]
从而
\[
\boxed{
U_{\mathrm F}(m)=\left\lfloor\frac{3m+k+1}{2}\right\rfloor
=\texttt{(3*m+k+1)//2}.
}
\tag{17}
\]
等价地，\(r=U_{\mathrm F}(m)\) 当且仅当 \(q=2r-3m\) 满足
\[
q\ge0,\quad q^2\ge5m^2,
\]
且
\[
q-2<0\quad\text{或}\quad(q-2)^2<5m^2.
\]
这为整数复核提供了不使用浮点近似的充要条件。

### 4.3 充分阈值并非逐 \(m\) 最优

直接计算前三个定义域：

| \(m\) | \(R_{\mathrm F}^*(m)\) | \(U_{\mathrm F}(m)\) | 首次秩处的 \((P;V_1,\ldots,V_m)\) |
|---:|---:|---:|:---|
| 1 | 1 | 3 | \((1;1)\) |
| 2 | 3 | 6 | \((3;3,2)\) |
| 3 | 5 | 8 | \((10;10,10,3)\) |

在 \(m=2\) 的前一秩 \(r=2\)，两个非周期类型都等于2而周期项为1；在 \(m=3\) 的前一秩 \(r=4\)，两个类型分别为6、8而周期项为4。因此上述首次秩确为最小，同时三个黄金充分秩均不最优。

## 5. 独立价值与停止边界

本轮定理只使用二项式比值、非负系数、几何包络和固定类型极限，可脱离ballot字、接触路径和原保存目标使用。Fibonacci数列给出了一个显式的上移位二项式支配实例：统一渐近常数、固定类型常数和整数充分阈值都得到证明。

但它不被登记为旧“路径覆盖—收费选择系统的第二独立实例”：后者还需要满足覆盖、收费、饱和和达到等额外公理。本轮也没有给出 \(R_{\mathrm F}^*(m)\) 的逐 \(m\) 闭式，没有解决接触族逐 \(m\) 最优阈值、unrestricted gap \(3m\) 纤维、任意gap统一重数、自然area partner或原问题。有限扫描仅是证明后的定向审计，不承担任意参数证明。

# 第183节　Mamede 秩三面积可加性与支持集接口修正

## 183.1　结论

第177轮研究三根非嵌套（NN）反链。继续固定第181—182节的根系、Coxeter 元、Kreweras 对偶和 Stump 面积约定。对任意 \(n\ge3\) 和任意有序三根反链 \(\alpha=(\alpha_1,\alpha_2,\alpha_3)\)，若 \(f\) 是 Mamede 的 NN—NC 双射，则
\[
\boxed{\operatorname{area}(f(\alpha))
=A(\alpha_1)+A(\alpha_2)+A(\alpha_3)},
\qquad A(\beta):=\operatorname{area}(s_\beta).
\tag{183.1}
\]
等价地，若 \(\delta(\alpha)\) 是输入中和根 \(e_i+e_j\) 的个数，则
\[
\boxed{\operatorname{area}(f(\alpha))
=2\sum_{j=1}^3\operatorname{ht}(\alpha_j)-3-\delta(\alpha)}.
\tag{183.2}
\]
所以秩三面积也只由根型与高度决定。证明不使用逐根型的有限分类，而使用 NC 正循环面积恒等式和逆映射的指标重配恒等式。

本节登记的是**任意阶、秩三**定理，不是任意秩定理。自然 area partner、实际个体第二指数、任意阶保存目标和原问题均未因此解决。

## 183.2　普通交与 d-交：六阶假碰撞的来源

文献接口仍来自 Ricardo Mamede，*A bijection between noncrossing and nonnesting partitions of types A and B*，FPSAC 2009，DMTCS Proceedings AK，597–610，公开页面为 <https://dmtcs.episciences.org/2686>，arXiv:0810.1422。

对
\[
\alpha=2r_1+\cdots+2r_t+r_{t+1}+\cdots+r_l
\]
必须区分两种支持：
\[
\operatorname{supp}(\alpha)
=\{2r_1,\ldots,2r_t,r_{t+1},\ldots,r_l\},
\qquad
\overline{\operatorname{supp}}(\alpha)=\{r_1,\ldots,r_l\}.
\]
Definition 2 的普通交与 d-交分别为
\[
\operatorname{supp}(\alpha\cap\beta)
=\overline{\operatorname{supp}}(\alpha)\cap\operatorname{supp}(\beta),
\qquad
\operatorname{supp}(\alpha\cap^d\beta)
=D_\alpha\cap\operatorname{supp}(\beta),
\tag{183.3}
\]
其中 \(D_\alpha=\{r_2,\ldots,r_t\}\)。因此，普通交会把左根中双重根所占的位置恢复为单根；只有 d-交才删去 \(r_1\) 并只保留指定的双重根区间。二者不能合并成一个“只保留系数1”的操作。

此前临时实现把普通交错误地写成精确支持交。它在六阶制造了假碰撞。修正后，两条输入及其像为
\[
\begin{array}{c|c|c|c}
\alpha&f(\alpha)\text{ 的反射乘积}&\text{带号排列}&\operatorname{area}(f(\alpha))\\ \hline
(e_4+e_3,e_5-e_1,e_6-e_2)&(e_6+e_5)(e_3-e_2)(e_4-e_1)&(4,3,2,1,-6,-5)&26\\
(e_4+e_3,e_5-e_2,e_6-e_3)&(e_6+e_5)(e_3-e_2)(e_4-e_3)&(1,3,4,2,-6,-5)&22
\end{array}
\tag{183.4}
\]
两个输入面积和分别为26、22，两个像不同且都可由逆映射回取。关键普通交是
\[
(e_4+e_3)\cap(e_5-e_1)=e_4-e_1,
\]
错误接口却把它缩成 \(e_4-e_3\)。所以旧现象既不能作为面积反例，也不能作为 Mamede 双射失败的证据。

根乘积仍表示反射乘积，`product_roots` 从恒等元开始依次右乘列表中的反射；带号排列作为函数从右向左作用。第176轮二根显式表的812条回归像均未改变。

## 183.3　引理一：NC 正循环的面积

设 \(w\) 是秩三 NC 元素。按 Mamede Theorem 3.4 的正循环结构，把每个正循环换成相邻交换所对应的正根，混合交换移到左侧，再按最小正绝对指标排序，得到反射序列 \(R(w)\)。其乘积等于 \(w\)。

**引理183.1。**在上述约定下，
\[
\operatorname{area}(w)=\sum_{\rho\in R(w)}A(\rho).
\tag{183.5}
\]

证明按正循环的三种非单点形状计算。记
\[
\operatorname{area}(w)=\operatorname{inv}(w_+)+
\sum_{p:w_p<0}(p-1-w_p).
\tag{183.6}
\]
NC 块不交叉，故各块的正值逆序与负项可按块求和。

1. **纯正循环。**若循环为 \((i_1,\ldots,i_k)\)，\(i_1<\cdots<i_k\)，则相邻差根面积和为
   \[
   \sum_{j=1}^{k-1}\bigl(2(i_{j+1}-i_j)-1\bigr)
   =2(i_k-i_1)-(k-1).
   \tag{183.7}
   \]
   这正是该块对 (183.6) 的正值逆序贡献。
2. **非零混合循环对。**设代表循环有 \(k\) 个绝对指标，正前缀与负后缀在 NC 顺序中分别单调。首个混合交换给出一个和根，正—正弧与负—负弧给出差根。差根中的首端指标在求和时相消，端点伸缩后总面积为
   \[
   2(c_1+c_2)-k,
   \tag{183.8}
   \]
   其中 \(c_1,c_2\) 是该混合块最小、最大元素的绝对值。直接展开 (183.6) 的两个负项和正值逆序得到同一数。
3. **零循环。**若正前缀为 \(i_1<\cdots<i_k\)，零循环只把一个短根和正前缀中的差根各计一次；负—负弧是已计交换的中心对称伴随，不重复计入。面积和为
   \[
   (2i_1-1)+\sum_{j=1}^{k-1}\bigl(2(i_{j+1}-i_j)-1\bigr)
   =2i_k-k,
   \tag{183.9}
   \]
   与 (183.6) 的零块贡献一致。单点正循环不产生根，面积贡献为0。

把所有块相加即得 (183.5)。本证明只使用秩三 NC 元素，不把高秩接口行为混入本引理。□

同样的逐块计算可写成 opener／closer／transient 公式。若 \(op,cl,tr\) 是 Mamede 的三集合，则单点正块、非单点正块、混合块和零块统一给出
\[
\boxed{\operatorname{area}(w)
=2\Big(\sum_{i\in cl}i-\sum_{i\in op}i\Big)
-|tr|-|cl\setminus op|}.
\tag{183.10}
\]
这里 \(|cl\setminus op|\) 在非单点正块、非零混合块、零块上分别贡献1、2、1，单点正块贡献0。该式是独立交叉检查，不把 Stump 面积改名为另一个统计量。

## 183.4　引理二：逆映射只重配面积指标

取一个连通的正循环根序列 \(R\)。按 Theorem 3.4，把含双重根的子序列记为 \(\Gamma_d\)，其余记为 \(\Gamma\)。逆映射循环选中 \(\Gamma'_d\subseteq\Gamma_d\) 和 \(\Gamma'\subseteq\Gamma\)，两者基数相同。记
\[
d=|\Gamma_d|,\qquad u=|\Gamma|.
\]
定义 \(T,F_{st},L_{st}\) 与原文一致：\(T\) 收集未选双重根的末双重指标及 \(\Gamma'\) 的末指标；\(F_{st}\) 收集 \(\Gamma\) 的首指标；\(L_{st}\) 收集 \(\Gamma\setminus\Gamma'\) 与 \(\Gamma_d\) 的末指标以及 \(\Gamma'_d\) 的末双重指标。于是
\[
|T|=d,\qquad |F_{st}|=u,\qquad |L_{st}|=d+u.
\tag{183.11}
\]

首指标 \(f\)、末指标 \(l\) 的无双重根面积可统一写为
\[
A(r_f+\cdots+r_l)=2(l-f)+1;
\]
末双重指标 \(t\)、末指标 \(l\) 的和根面积为
\[
A(2r_1+\cdots+2r_t+r_{t+1}+\cdots+r_l)=2l+2t-2.
\]
因此，逆映射输出根的面积总和为
\[
\sum A(g(R))
=2\sum L_{st}+2\sum T-2\sum F_{st}-2d+u.
\tag{183.12}
\]
另一方面，输入序列的面积总和为
\[
\sum A(R)
=2\sum_{\beta\in\Gamma}\operatorname{last}(\beta)
+2\sum_{\beta\in\Gamma_d}\operatorname{last}(\beta)
+2\sum_{\beta\in\Gamma_d}\operatorname{lastdouble}(\beta)
-2\sum F_{st}-2d+u.
\tag{183.13}
\]
而由 \(T,L_{st}\) 的定义，有多重集恒等式
\[
L_{st}\uplus T
=\{\operatorname{last}(\beta):\beta\in\Gamma\}
\uplus\{\operatorname{last}(\beta):\beta\in\Gamma_d\}
\uplus\{\operatorname{lastdouble}(\beta):\beta\in\Gamma_d\}.
\tag{183.14}
\]
代入 (183.12)—(183.13)，得到
\[
\boxed{\sum A(g(R))=\sum A(R)}.
\tag{183.15}
\]
不同连通分量分别映射，面积和相加，故连通假设不影响结论。这里不需要列出三根反链的根型分支，也不需要知道每次链接的具体形状；只使用指标多重集的守恒。□

## 183.5　任意阶秩三定理的证明

**定理183.2。**对任意 \(n\ge3\) 和任意三根 NN 反链 \(\alpha\)，(183.1)—(183.2) 成立。

令 \(w=f(\alpha)\)，并取 \(R(w)\)。Mamede Theorem 3.4 给出 \(g=f^{-1}\)，故 \(g(R(w))=\alpha\)。依次使用 (183.5) 与 (183.15)，得
\[
\operatorname{area}(f(\alpha))
=\operatorname{area}(w)
=\sum_{\rho\in R(w)}A(\rho)
=\sum_{\beta\in\alpha}A(\beta).
\]
最后，短根和差根满足 \(A(\beta)=2\operatorname{ht}(\beta)-1\)，和根满足 \(A(\beta)=2\operatorname{ht}(\beta)-2\)；对三根求和即得 (183.2)。证明对 \(n\) 没有上界，有限枚举不参与逻辑推导。□

这也说明第182节的秩二面积定理不是孤立端点巧合，而是同一指标运输规律的低秩表现。不过，本轮只把秩三写入正式定理；不能把这句话替换为“任意秩实现已经验收”。

## 183.6　有限计算、独立端与正式见证

有限计算与上述任意阶证明分账登记：

- 三至七阶分别检查1、16、100、400、1225条三根反链，共1742条；均满足 \(N_3(n)=\binom n3^2\)；
- 1742个像均为互不重复的秩三 NC 元素，并全部通过 \(g(f(\alpha))=\alpha\)；
- 每个像均检查直接 rev＋Brenti 面积、紧凑面积、输入单根面积和、输出单根面积和、根型—高度公式及 (183.10)；
- 三至六阶另扫描50352个带号排列和1266个 NC 元素，完整匹配517个秩三 NC 元素；
- 二至七阶812条二根回退与第176轮显式表完全一致；
- 六阶两条假碰撞输入作为接口回归永久保留；论文的九阶五根示例也按原像重放，面积65，并由 \(g\) 回取。

主端为 `src/typeb/transport/mamede_rank_three_area.py`。独立端 `测试/只读Mamede秩三面积验证.py` 只使用标准库，以欧氏根向量重新实现根系、正反射、两种交、正反向映射、NC 与面积，不导入 `typeb`，不读写文件。独立端普通模式和 `python3 -O` 均与主端候选逐字节一致。

唯一正式见证为 `见证/运输/mamede-rank-three-area.json`，11425字节，SHA-256 为 `2938acd0c99718611f6aca505607efe5861e382cff411799f109f7969f1cc973`。主端拒绝优化模式，写入函数拒绝覆盖既有路径。第175—176轮旧正式见证保持原哈希，不重建、不覆盖。

## 183.7　证据边界与停止裁决

Mamede 双射、支持集运算、正循环逆构造和三元组保持属于明确文献复现；正循环面积恒等式、逆映射面积恒等式、秩三根型—高度公式及其组装是项目内分析。公开未检出同一表述不构成外部首创声明。

本轮解决了授权的三根关口，并排除了由错误普通交制造的六阶假反例。七阶探索中另见四根逆映射接口尚未完全闭合的现象；它不是面积反例，也不影响上述秩三证明，但足以阻止本轮登记任意秩实现定理。后续若研究任意秩，必须先独立闭合该接口，不得直接复用本轮有限结论。

本轮没有读取保存目标，不构造或扫描第二指数候选，不调用求解器，不制作更新包，不上传 GitHub，不集中执行全仓测试，也不自动开始第178轮。第185轮仍为既定打包点。

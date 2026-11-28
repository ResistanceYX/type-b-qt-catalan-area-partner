# Type B \(q,t\)-Catalan Area Partner

研究 Type B \(q,t\)-Catalan 多项式的 area partner 统计量，并公开覆盖结构、精确计数、可复现链见证、反例与逐轮研究记录。

> **项目状态：研究进行中，原问题尚未解决。**  
> 本仓库不包含自然的 partner statistic，也不宣称完成 Type B \(q,t\)-Catalan 猜想。当前成果由一般性覆盖定理、精确边数公式、NE／NN 前缀区间与稳定单链延拓、逆序数—缺陷与稳定区起点计数恒等式、有限计算见证和系统的失败路线记录组成。

## 1. 研究问题

采用 Stump 的 Type B Catalan 路径模型：长度为 \(2n\) 的 N／E 字，从 \((0,0)\) 出发，始终满足 \(y\ge x\)，终点位于 \(x+y=2n\)。路径总数为 \(\binom{2n}{n}\)。

对从 \((x,y)\) 出发的 N 步，定义

\[
\operatorname{cap}(y)=
\begin{cases}
y,&y<n,\\
2n-y,&y\ge n,
\end{cases}
\qquad
\operatorname{area}(D)=\sum_{\mathrm{N\ steps}}(\operatorname{cap}(y)-x).
\]

目标是寻找自然、目标无关的统计量 \(s(D)\)，使得

\[
\sum_{D\in\mathcal E_n}q^{\operatorname{area}(D)}t^{s(D)}
=\operatorname{Cat}(B_n;q,t).
\]

这里的“目标无关”是指：统计量或链生成规则不能读取待匹配多项式的系数，再反向拟合路径。

## 2. 当前重要进展

### 2.1 已证明：任意 \(n\) 的覆盖图定理

area-cell 根理想 poset 的每条覆盖边恰好是：

1. 相邻山谷 \(EN\toNE\)；
2. 若最后一步是 E，则末步 \(E\to N\)。

两类操作均使 area 恰好增加 1。证明中的关键面积差公式为

\[
\Delta\operatorname{area}=\operatorname{cap}(y)-x+2a,
\]

其中 \(a\) 是后缀中起始高度小于 \(n\) 的 N 步数。完整证明见 [`成果.md`](成果.md)。

### 2.2 已证明：两类边数与总边数

\[
\boxed{\#\{\text{末步 }E\toN\}=\binom{2n-1}{n}}
\]

\[
\boxed{\sum_{D\in\mathcal E_n}\#\mathrm{EN}(D)
=(n-1)\binom{2n-1}{n-1}}
\]

因此

\[
\boxed{\#\{\text{全部覆盖边}\}
=n\binom{2n-1}{n-1}
=\frac n2\binom{2n}{n}}.
\]

山谷计数通过带山谷标记的首返回生成函数证明，不是有限数据拟合。

### 2.3 已证明：NE／NN 前缀与显式稳定链延拓

对旧阶路径 \(D\)，两个前缀嵌入均保持 D 内部覆盖，并满足

\[
\operatorname{area}(NE\,D)=\operatorname{area}(D),\qquad
\operatorname{area}(NN\,D)=\operatorname{area}(D)+2n-1.
\]

更一般地，若 \(P\) 结束于 \((x,x+2)\) 且 \(PEU,PNU\) 均合法，则前者的 area-cell 理想包含于后者，面积差为 \(2(n-x-1)\)。由此得到任意 \(D\) 上的显式饱和区间

\[
\boxed{NE\,D\le NN\,D}.
\]

把旧链的 NE 低面积前缀与链顶区间拼接，可将长度从 L 延拓为 \(L+2n-1\)，且中心缺陷 r 不变。这是任意 n 的单链构造；不同旧链的延拓仍会相撞，所以尚不是完整链划分。证明见 [`成果.md`](成果.md) 第 9 节。

### 2.4 已证明：逆序数—缺陷恒等式与稳定区起点计数

任取 Type B meander 到普通平衡二进制字的双射 \(\Phi\)，令 \(I(D)=\operatorname{inv}_{NE}(\Phi(D))\)，并定义

\[
r=I-\operatorname{area},\qquad
s=n^2+\operatorname{area}-2I.
\]

则对任意双射都有

\[
q^{n^2}\sum_Dq^{\operatorname{area}(D)}(q^{-1})^{s(D)}
={2n\brack n}_{q^2}.
\]

这只自动匹配高斯专门化，不保证完整目标。若恒定缺陷链的最小 area 为 \(m\)、长度为 \(L\)，则其起点参数 \(k=m+r\) 满足 \(2k+L=n^2+1\)，固定 \(k\) 的链数被迫为 \(g_k-g_{k-1}\)。

稳定区分拆标记还满足一般 Euler 恒等式

\[
\sum_\lambda q^{|\lambda|+\lambda_1}
=\prod_{i\ge2}(1-q^i)^{-1}
=(1-q)\sum_{k\ge0}p(k)q^k.
\]

因此其起点数在 \(k\le n-1\) 与高斯差分一致；在 \(k=n\) 时，全分拆计数仍等于高斯差分，而限制 \(r\le n-2\) 后恰好少了唯一的 \(\lambda=(1^{n-1})\)。这是计数定理，不是稳定区路径链分解的证明。完整推导见 [`成果.md`](成果.md) 第 8 节。

### 2.5 可复现计算见证

| 内容 | 当前范围 | 性质 |
|---|---:|---|
| 局部移动与添加一个根理想 cell 的一致性 | \(n\le7\) 回归测试 | 一般定理的有限验证 |
| 完整路径级链分解 | \(n=2,3,4,5,6\) | 目标引导，逐系数匹配 |
| NE 前缀、NN 链顶的递归相容见证 | \(n=3,4,5,6\) | 锚点一般；完整覆盖仍是有限目标引导见证 |
| 对角特殊化决定的长度重数 | 题库全部 \(n\le9\) | 结构检查；高阶数据有来源限制 |
| 链起点 \(k=m+r\) 与高斯差分 | 当前 \(n=2\) 至 \(6\) 全部链 | 一般恒等式的有限见证回归 |
| 稳定区 Euler 起点计数与边界缺口 | 一般证明；\(n\le9\) 回归 | 不依赖条件性高阶目标 |
| 稳定区分拆公式 | 稳定区内与现有目标一致 | 猜想，不是一般证明 |
| 特殊化非唯一性 | \(n=6\) 两组不同替代见证 | 否定“几个特殊化足以唯一恢复” |

### 2.6 已排除的错误方向

- area 意义下统一以 \(n^2/2\) 为中心的普通对称链分解；
- 只按固定优先级选择一条出边的贪心链规则；
- Stump major index 的简单面积修正及有限线性组合；
- 简单的 Type A／Type B 块乘积递推；
- 只用 area 边际与对角特殊化贪心恢复字符串；
- 原样继承 Stump 各前缀块中的旧链，或对全部稳定链固定同一种字典序延拓；
- 只保留相邻面积层的普通匹配而忽略链首尾配对；
- N 优先字典序配对、标准负本原拱双射和行支撑块缺陷；
- 把目标引导的整数规划或整数流链覆盖当作自然统计量。

具体反例见 [`成果.md`](成果.md) 和 [`思维过程`](思维过程/)。

## 3. 仓库结构

```text
type-b-qt-catalan-area-partner/
├── README.md
├── LICENSE.md
├── 成果.md
├── research.py
├── recursive.py
├── defect.py
├── requirements.txt
├── decompositions.json
├── decomposition-n5.json
├── recursive-decompositions.json
├── n6-specialization-nonuniqueness.json
├── specialization-nonuniqueness.json
├── data/
│   ├── README.md
│   └── polynomials.json
└── 思维过程/
    ├── 第01轮-2026-11-28.md
    ├── 第02轮-2026-11-28.md
    ├── 第03轮-2026-11-28.md
    ├── 第04轮-2026-11-28.md
    ├── 第05轮-2026-11-28.md
    ├── 第06轮-2026-11-28.md
    ├── 第07轮-2026-11-28.md
    ├── 第08轮-2026-11-28.md
    └── 第09轮-2026-11-28.md
```

- `成果.md`：独立、正式的当前成果说明与证明。
- `research.py`：路径、area、根理想、覆盖、字符串和链见证的基础复现代码。
- `recursive.py`：NE／NN 前缀区间、一般 E／N 引理、递归锚点和分组整数流求解器。
- `defect.py`：逆序数—缺陷、链起点、稳定区 Euler 计数、第二组非唯一性反例及已否决候选的无求解器复核。
- `decompositions.json`：早期 \(n=2,3,4\) 的完整路径级链见证。
- `decomposition-n5.json`：早期 \(n=5\) 的完整路径级链见证。
- `recursive-decompositions.json`：使用统一递归基例的 \(n=2\) 至 \(n=6\) 完整见证；含六阶 924 路径、58 链。
- `n6-specialization-nonuniqueness.json`：直接分解与第一组替代 string 见证。
- `specialization-nonuniqueness.json`：以 11 删 11 加记录的第二组替代见证；与原分解共享 47 条，保留两个边际和高斯专门化，但完整多项式不同。
- `思维过程/`：按研究任务整理的逐轮实验、错误、修正与反例。

早期交互没有保留可靠的逐轮时间戳，因此思维过程文档按技术任务重组；文件名中的日期是 **2026-11-28 的归档日期**，不是对每项实验实际发生时间的断言。

## 4. 复现方法

建议使用 Python 3.12。安装依赖：

```bash
python3 -m pip install -r requirements.txt
```

在仓库根目录运行以下命令。

### 覆盖图与两类边数

```bash
python3 research.py covers --polynomials data/polynomials.json --n 7
```

程序逐路径检查局部移动与根理想添加一个 cell 的一致性，并分别核对末步边、山谷边和总边数。

### 路径级链见证

```bash
python3 research.py verify \
  --polynomials data/polynomials.json \
  --decompositions decompositions.json

python3 research.py verify \
  --polynomials data/polynomials.json \
  --decompositions decomposition-n5.json

python3 recursive.py verify \
  --polynomials data/polynomials.json \
  --decompositions recursive-decompositions.json
```

最后一条命令验证统一的递归基例、六阶 924 路径／58 链，以及 \(n=3\) 至 \(n=6\) 的 NE 前缀与 NN 链顶锚点。

### 前缀区间与一般 E／N 引理

```bash
python3 recursive.py prefixes --max-n 8
python3 recursive.py lemma --max-n 8
```

一般结论来自文档证明；上述命令只做有限回归。重新搜索六阶目标引导见证可运行：

```bash
python3 recursive.py solve --n 6 --time-limit 60 --save repro-n6.json
```

只有重新求解使用 OR-Tools；读取和验证已有见证不需要调用求解器。七阶条件性模型曾因资源限制被系统终止，没有保存或宣称七阶结果。

### 字符串结构与稳定区检查

```bash
python3 research.py strings --polynomials data/polynomials.json
python3 defect.py stable --max-n 9
```

第二条命令直接枚举分拆，检验稳定区起点计数、\(k=n\) 的全分拆高斯差分以及唯一边界缺口，其计算和断言不使用七至九阶条件性目标。

### 逆序数—缺陷、链起点与候选反例

```bash
python3 defect.py all --max-n 6
python3 defect.py starts --max-n 6
python3 defect.py single-cell --max-n 6
```

`all` 同时回归二至六阶链起点、单 cell 有限规律、稳定区计数、六阶非唯一性，以及字典序、负本原拱和行支撑块三个已否决候选。单 cell 公式只代表现有见证，不是一般定理。

### 六阶非唯一性见证

```bash
python3 research.py nonuniqueness --polynomials data/polynomials.json
python3 defect.py nonunique
```

第一条命令复核第一组替代见证；第二条无需求解器，按显式 11 删 11 加关系复核第二组。两个替代组均有 58 条 string，保留各自声明的边际、对角／高斯特殊化和 \(q,t\) 对称性，但都与完整目标不同；它们彼此也不同。

## 5. 数据可信度边界

| 阶数 | 当前使用方式 | 边界 |
|---|---|---|
| \(n=1\) | 循环 \(B_1=C_2\) 公式 | 题库记录 |
| \(n=2,3,4\) | Stump Appendix A 表格 | 公开文献记录 |
| \(n=5,6\) | 题库记录的直接计算结果 | 缺少独立复现所需的原始计算记录 |
| \(n=7,8,9\) | 条件性 SL2-string 补全 | 不能视为无条件独立真值 |

详细来源说明见 [`data/README.md`](data/README.md)。本仓库中的程序验证的是所提交见证与所给目标之间的一致性，不会把目标本身的来源假设“验证消失”。

## 6. 尚未解决的核心问题

1. 找到不读取目标系数的可逆饱和链匹配或等价自然统计量。
2. 证明该匹配在任意 \(n\) 上划分全部 Type B 路径。
3. 证明链自动具有目标要求的 \((m,L)\) 与中心缺陷 \(r\)。
4. 证明稳定区分拆公式，并解释边界修正项。

下一阶段优先研究不同 NE／NN 前缀区间的相容线性扩展、使 \(r=I-\operatorname{area}\) 在链上恒定的目标无关双射，以及剩余新链在首返回拱／正尾部坐标上的生成。任何候选必须先满足“每个顶点至多一个选中前驱”，再检查字符串参数；不会以更多目标引导覆盖代替这一核心突破。

## 7. 参考文献

- Christian Stump, *\(q,t\)-Fuß-Catalan numbers for finite reflection groups*, Journal of Algebraic Combinatorics 32 (2010). DOI: <https://doi.org/10.1007/s10801-009-0205-0>。
- Lingxi Lu, *Type-B \(q,t\)-Catalan Numbers and Binomial Coefficients*, 2019。
- James Haglund, *The \(q,t\)-Catalan Numbers and the Space of Diagonal Harmonics*, AMS University Lecture Series 41, 2008。
- qtBench，Type B \(q,t\)-Catalan Area Partner 题目及随附数据来源说明。

## 8. 许可证与公开说明

本仓库是研究日志与计算 companion，不是完成证明的公告。覆盖与计数结果在未经系统文献查新前不宣称“首次发现”。

除 `data/polynomials.json` 等已注明来源的第三方材料外，本仓库原创文档、代码与见证数据采用 **Creative Commons Attribution–ShareAlike 4.0 International（CC BY-SA 4.0）**，全文见 [`LICENSE.md`](LICENSE.md)。许可证文本与 [`ResistanceYX/idea-tree`](https://github.com/ResistanceYX/idea-tree) 当前使用的 `LICENSE.md` 一致。

第三方材料的权利与许可仍以其原始来源为准，本仓库不对其另行主张版权。

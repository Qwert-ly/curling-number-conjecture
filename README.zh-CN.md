# 卷曲数猜想的 Lean 证明

**本地短证实验版**　[公开基线](https://github.com/Qwert-ly/curling-number-conjecture/tree/abc72ff1627b3b726e5c64650cf8eeeaf1e658a9)有独立的 Linux 验收记录。本分支的核验范围见[核验记录](docs/VERIFICATION.md)。

[English](README.md) · [中文图文讲解](docs/article.zh-CN.html) · [纸带实验室](docs/index.html) · [英文证明导读](docs/PROOF_OVERVIEW.md) · [R3 对照表](docs/R3_MAP.md)

拿一列有限且非空的整数。每次只看紧贴末尾的连续重复，试遍所有非空块的长度，把能凑出的最多份数写到右边。无论起点怎么选，规则总会写出 1。起点里自带的 1 不算。

```text
 2322232 │ 1
23222323 │ 2 2 2 3 2 … 3 3 2 1
```

第二行末尾多了一个 3，第一笔写出 1 变成了第 59 笔写出 1。中间等了 58 笔。对任意八个整数开局，这已经是最长的等待时间。

## 从哪里读起

- 想看算例，下载后用浏览器打开 [docs/index.html](docs/index.html)。可以试第五笔的分歧，遮住第 56 笔之前的第一格，再把两局从第一个 1 开始对齐。[图文版](docs/article.zh-CN.html)把这些现象和已有文献放在一起讲。
- 想看证明，先读[英文导读](docs/PROOF_OVERVIEW.md)。先问两个相同的末尾为什么会算出不同的数，再看怎样利用这次分歧找到很长的立方。之后的难点是给硬块长度找到统一上界，才能挑出一对总长最大的路标。
- 想对照原 R3 证明，打开[节点对照表](docs/R3_MAP.md)。H1 讨论至少一座路标最终不会连站的情形，H2 讨论两座路标都能反复连站的情形。这里省去了原来 R2 外层的两项假设，选第一对路标时才区分最大反复输出是 3 还是至少为 4。
- 想核对定理，读[独立题面](Challenge.lean)和[五个证明入口](Solution.lean)。除原猜想外，还证明了 1 会反复出现、有限轨迹可由有限字母表重现、固定起点长度时有统一步数上界，以及八格极值。八格极值另有独立的有限证明。

## 这次缩短了什么

原来为了使用二元起点的结论，得先证明能剪掉最后一个例外数字及其左边的整段历史。现在只改变观察的起点。设 $M$ 是反复出现的最大输出，等到比 $M$ 大的数都不再出现，再等规则写出一个 2。这时把眼前**整张纸带**作为新的起点，保留所有旧数字。

为什么旧数字不会添麻烦？第一，后面确实写什么由同一条递推规则决定，换个时刻开始计数不会改变它。第二，能逼出 4 或更大值的重复跨不过最近一个由规则写出的 2。至于可能伸向很远处的平方与立方，仍然可以查看完整历史。这样就能直接使用[统一的准备引理](Curling/Orbit.lean#L535)。后面进入稳定区时对接缝的处理仍然需要。

H2 中最值得比较的是两边都优先换站、且同类站最多连着出现两次的情形。原版要在连续 65 趟里同时找出两段互相冲突的路标。现在先筛 36 趟，留下[八个候选](Curling/Certificates.lean#L1299)。再从候选里挑一小段反复出现的记录，换到它的另一次出现，重新往下查。四个候选接不下去，另四个能分别找到冲突的两段。[整段论证](Curling/Certificates.lean#L1858)每次最多看 36 趟。

为什么还要看 36 趟？把 `212120110110` 循环写下去，任取连续 35 趟都能通过这组局部检验。到 36 趟才凑齐三份相同的记录。[Lean 检查](scripts/Window35.lean)和[独立复算脚本](scripts/check_return_windows.py)都验证了这个例子。这段人为构造的回程记录说明了当前筛法的局限。换一套判据，仍有可能继续缩短。

还有几处可以把不同情形放在一起证明。

- **H1 的首次上升**。从 `z` 第一次升到 `v` 时，`v` 可能恰好是最大值，也可能还没到顶。为了比较两条路线，只要能在任意晚的时候再找到一次 `v`，就能把它们移到足够靠后的位置。[这一步](Curling/Maximum.lean#L856)现在只用到 `v` 反复出现。后面真正用到大小关系时再分情况。
- **H1 的六步和七步**。两个循环都从 `m z v z v v` 开始，七步循环在后面多一个 `b`。把周期记作 `P`，就能[一起检查第一次偏离的位置](Curling/Cycles.lean#L1548)。最后仍要分别说明为什么一个循环能向前追，另一个能往回找。
- **H2 的两种低位出口**。沿同一段路径走，七条转移规则有五条证明相同。[共用引理](Curling/Switch.lean#L1897)只要求两个分支各自交代剩下的两条。在另一处，原来分别检查的六个前缀都能写成若干个 2 后接 `1 2 2 2 2 m`，[一条引理](Curling/Projection.lean#L2456)就够了。

选第一对路标时还有[四个二元算例](Curling/Binary.lean#L463)可以合并。把同一段 21 步的检查记录从两个不同位置开始循环读，就能核到第 65 格。第 66 格由三份相同的 21 格逼出 3。接下来只需证明[后面跟着 2 的片段会反复出现](Curling/Binary.lean#L155)。这里的 67 格数的是纸带上的整数，前面 36 趟数的是路标之间的回程。

## H1 和 H2 怎样共用一条周期覆盖引理

看一段回程记录。`X` 只在最前面出现，从第 1 格开始，预计每圈都是 `B A A`。

```text
格号    0   1 2 3   4 5 6   7
标签    X | B A A | B A A | B
```

末尾两格 `A` 单独拿出来看，很难判断它们在一圈里的位置。`B` 就好认得多，每圈只有一个。第 7 格的 `B` 和第 4 格的 `B` 对齐，间距正好是一圈。

[周期覆盖引理](Curling/Returns.lean#L1027)说的是怎样保证能找到这样的标签。设一圈长 $h\ge3$，只有一种标签可能在一圈内出现多次。若比较完全落在第 0 格之后，末尾三格里的每一格都能[找到相距 $p$ 的副本](Curling/Returns.lean#L1013)。向右找不到时就向左找。两种回程记录都不允许三个相同标签连在一起，所以这三格中至少有一个能确定位置。于是 $p$ 一定是 $h$ 的整数倍。观察范围最多三圈，又得容下至少两份（允许截去一格），所以 $p$ 只能是一圈。

第 0 格需要单独检查。比如 `A B A` 的两个 `A` 相隔两格，中间的 `B` 并没有副本。反过来，如果第 0 格是独一无二的 `X`，就能排除这种比较。这时若还没看满三圈，[唯一可能的时刻](Curling/Returns.lean#L1051)是已经看到 $3h-1$ 格。上例中 $h=3$，恰好是八格。

H1 用它合并了[两种错位排法](Curling/Traces.lean#L2720)，H2 的一留一换分支用它处理[六步](Curling/Mixed.lean#L458)、[七步](Curling/Mixed.lean#L3180)和[变长循环](Curling/Mixed.lean#L2941)。两边都换站的 36 趟筛选仍是另一段论证。

如果一圈里有两种标签会重复呢？看 `X | A B A B C | A B A B`，每圈长 5，末尾四格却能按间距 2 对齐。只有 `C` 能确定位置，这次比较恰好没碰到它。这类情形还可以共用寻找副本的步骤，接着要另证比较覆盖了哪个位置。[四个 Lean 算例](scripts/Coverage.lean)检查的都是局部条件，未假定这些记录能由实际的卷曲数接龙生成。

## 本地复验

安装 Git、Python 3 和 [Elan](https://github.com/leanprover/elan)，在本目录运行以下命令。初次构建需要获取锁定的公开依赖。

```sh
python scripts/cache.py
lake build Solution
python scripts/audit.py
python scripts/check_statement.py
python scripts/check_examples.py
python scripts/check_circle.py
python scripts/check_return_windows.py
lake env lean scripts/Window35.lean
lake env lean scripts/Coverage.lean
```

在装有 bubblewrap 的 Linux 上，运行 `python3 scripts/comparator.py` 即可做沙箱复验。也可以打开 [GitHub Actions](https://github.com/Qwert-ly/curling-number-conjecture/actions/workflows/ci.yml?query=branch%3Amain)，点进对应提交的运行摘要，查看 `sandboxed: true`、五项定理和三个内核的结果。

[题面对照](docs/STATEMENT.md)解释了步数、量词和 1 的含义。[核验记录](docs/VERIFICATION.md)区分了本机实际核验、Linux 沙箱复验和外部审查。题面文件有五处供 Comparator 比对的占位声明。解答独立编译，公理审计只出现 `propext`、`Classical.choice`、`Quot.sound`。

本项目由 Qwert-ly 主持，使用 AI 辅助完成。[来源与分工](docs/DISCOVERY.md)说明了 Formal Conjectures、@para1lel 和原 R3 提交各自的贡献。独立版采用 [Apache-2.0](LICENSE)，当前标为自行核验，尚未送交 Palomar。

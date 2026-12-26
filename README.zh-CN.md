# 卷曲数猜想的 Lean 证明

[![Linux 构建与沙箱核验](https://github.com/Qwert-ly/curling-number-conjecture/actions/workflows/ci.yml/badge.svg?branch=main&event=push)](https://github.com/Qwert-ly/curling-number-conjecture/actions/workflows/ci.yml?query=branch%3Amain)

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
- 想对照原 R3 证明，打开[节点对照表](docs/R3_MAP.md)。H1 讨论至少一座路标最终不会连站的情形，H2 讨论两座路标都能反复连站的情形。独立版保留了较早的 R2 外层归约，那里的 H1 和 H2 分别处理二元起点和输出最终不超过 3。
- 想核对定理，读[独立题面](Challenge.lean)和[五个证明入口](Solution.lean)。除原猜想外，还证明了 1 会反复出现、有限轨迹可由有限字母表重现、固定起点长度时有统一步数上界，以及八格极值。八格极值另有独立的有限证明。

## 本地复验

安装 Git、Python 3 和 [Elan](https://github.com/leanprover/elan)，在本目录运行以下命令。初次构建需要获取锁定的公开依赖。

```sh
python scripts/cache.py
lake build Solution
python scripts/audit.py
python scripts/check_statement.py
python scripts/check_examples.py
python scripts/check_circle.py
```

在装有 bubblewrap 的 Linux 上，运行 `python3 scripts/comparator.py` 即可做沙箱复验。也可以打开 [GitHub Actions](https://github.com/Qwert-ly/curling-number-conjecture/actions/workflows/ci.yml?query=branch%3Amain)，点进对应提交的运行摘要，查看 `sandboxed: true`、五项定理和三个内核的结果。

[题面对照](docs/STATEMENT.md)解释了步数、量词和 1 的含义。[核验记录](docs/VERIFICATION.md)区分了本机实际核验、Linux 沙箱复验和外部审查。题面文件有五处供 Comparator 比对的占位声明。解答独立编译，公理审计只出现 `propext`、`Classical.choice`、`Quot.sound`。

本项目由 Qwert-ly 主持，使用 AI 辅助完成。[来源与分工](docs/DISCOVERY.md)说明了 Formal Conjectures、@para1lel 和原 R3 提交各自的贡献。独立版采用 [Apache-2.0](LICENSE)，当前标为自行核验，尚未送交 Palomar。

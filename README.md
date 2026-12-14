# Excluding Ordered Prime Triples with First Prime in [210000, 444155]

## 首素数在区间 [210000, 444155] 内的有序素数三元组排除定理

**Zian Feng**  
Department of Cardiology, The First Affiliated Hospital of USTC, Division of Life Sciences and Medicine, University of Science and Technology of China, Hefei, Anhui, China.

[English and Chinese PDF · 中英双语论文](paper.pdf) · [LaTeX](paper.tex) · [Lean 4](Proof.lean)

### Result

No primes $x<y<z$ with $210000\le x\le 444155$ satisfy $56111616(x-1)(y-1)(z-1)=56111237xyz+1$.

### 结论

当 $210000\le x\le 444155$ 时，方程 $56111616(x-1)(y-1)(z-1)=56111237xyz+1$ 没有素数解 $x<y<z$。

## Formal proof · 形式化证明

The entry point is `main_result` in [Proof.lean](Proof.lean). The file ends with an axiom audit. The toolchain is Lean 4.36.0 and the dependency is [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

在仓库根目录执行下列命令。最后一行会检查定理，并列出形式化证明所依赖的公理。

```sh
lake update
lake exe cache get
lake env lean Proof.lean
```

## Integer check · 整数复算

Run `python audit.py` with Python 3.9 or later. The expected output is in [counts.txt](counts.txt). The program uses integer arithmetic and the standard library. Where applicable it checks the factor certificates in the Lean source. It performs a second enumeration, so its intermediate counts need not match the evaluation order in Lean.

使用 Python 3.9 或更高版本执行 `python audit.py`，将结果与 [counts.txt](counts.txt) 比较。程序只用标准库及整数运算。涉及因子证书时，程序会读取并核验 Lean 源文件中的证书。两种枚举的剪枝顺序可以不同。

## Typesetting · 论文排版

[English source](english.tex) · [中文正文](chinese.tex) · [Title metadata · 题名](metadata.tex)

Build the bilingual PDF with Tectonic, or run XeLaTeX twice with the Fandol and TeX Gyre fonts installed. Both language versions appear in one file, with links in the running headers.

使用 Tectonic 编译，或在安装 Fandol 和 TeX Gyre 字体的环境中运行两次 XeLaTeX。点击页眉可以在中英文之间切换。

```sh
tectonic -X compile paper.tex
```

## Citation · 引用

Zian Feng. *Excluding Ordered Prime Triples with First Prime in [210000, 444155]*. Research note, December 2026. https://github.com/fengzian0116/prime-triples-210000-444155

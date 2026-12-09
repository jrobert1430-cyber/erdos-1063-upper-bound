# Erdős Problem #1063 — Kernel-Verified $o(k \cdot \operatorname{lcm}(1, \dots, k-1))$ Upper Bound

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25026288.svg)](https://doi.org/10.5281/zenodo.25026288)

- **Zenodo Concept DOI:** [`10.5281/zenodo.25026288`](https://doi.org/10.5281/zenodo.25026288) (Public v2: [`10.5281/zenodo.25026290`](https://zenodo.org/records/25026290))

This repository contains a standalone, zero-dependency Lean 4.36.0 formalization of a sharp elementary upper bound improving Cambie's bound for **Erdős Problem #1063** (`FormalConjectures/ErdosProblems/1063.lean`, `erdos_1063.better_upper`).

> **Scope & Prior Art Note:** Stronger *subexponential* bounds ($\exp\!\bigl(\tfrac{k}{\log k}(\log\log k + \log\log\log k + \log 2)\bigr)$ by LEAP `[Ku+26]`, merged as `erdos_1063.variants.subexponential_upper_bound`, and $\exp(12 k \log\log k / \log k)$ in open PR [`google-deepmind/formal-conjectures#9326`](https://github.com/google-deepmind/formal-conjectures/pull/9326)) already supersede this bound asymptotically. The value of this artifact is a completely self-contained, single-file, **zero-Mathlib** Lean 4.36.0 elementary proof showing $n_k < 2\operatorname{lcm}(1, \dots, k-1) + k = o(k \cdot \operatorname{lcm}(1, \dots, k-1))$ via a single prime in $(k/2, 2(k-1)/3]$.

## Problem Statement

For $k \ge 2$, let $n_k$ be the least integer $n \ge 2k$ such that all but one of $n, n-1, \dots, n-(k-1)$ divide $\binom{n}{k}$.

Stijn Cambie proved the upper bound
$$n_k \le k \cdot \operatorname{lcm}(1, \dots, k-1),$$
and `erdos_1063.better_upper` asks whether $n_k = o(k \cdot \operatorname{lcm}(1, \dots, k-1))$.

## Main Result

**Theorem (`Erdos1063UpperBound.erdos_1063_of_prime_in_interval`).**
For every $k \ge 6$ and every prime $p$ satisfying
$$\frac{k}{2} < p \le \frac{2(k-1)}{3},$$
there exist $n \ge 2k$ and $i_0 < k$ such that:
1. $n < 2 \cdot \operatorname{lcm}(1, \dots, k-1) + k$,
2. $(n - i_0) \nmid \binom{n}{k}$, and
3. $(n - i) \mid \binom{n}{k}$ for every $0 \le i < k$ with $i \ne i_0$.

### Corollary ($n_k = o(k \cdot \operatorname{lcm}(1, \dots, k-1))$)

By Nagura's Theorem (1952) — for every real $x \ge 25$ there exists a prime in $(x, \tfrac{6}{5}x)$ — taking $x = k/2$ guarantees a prime $p \in (k/2, \tfrac{3}{5}k) \subseteq (k/2, \tfrac{2}{3}(k-1)]$ for all $k \ge 50$ (and direct check covers $27 \le k \le 49$). Hence for every $k \ge 27$,
$$n_k < 2 \cdot \operatorname{lcm}(1, \dots, k-1) + k = o\!\left(k \cdot \operatorname{lcm}(1, \dots, k-1)\right),$$
improving Cambie's upper bound by a factor of $k/2$.

## Construction Summary

Let $L = \operatorname{lcm}(1, \dots, k-1)$ and $M = k L / p$. Since $k/2 < p < k$, we have $p \nmid k$ and $p^2 \nmid L$, so $p \nmid M$ and $r := M \bmod p \in \{1, \dots, p-1\}$.

- **Case 1 ($r \le (p-1)/2$):** Set $n = M$ and $i_0 = 0$. Both $r$ and $r + p$ lie in $[1, k-1]$ and satisfy $p \mid (M - j)$, so after skipping any $i \in \{1, \dots, k-1\}$ at least one remains to supply the factor $p$ of $k!$, while $M$ and the remaining factors supply $k!/p$.
- **Case 2 ($r > (p-1)/2$):** Set $n = M + (k-1)$ and $i_0 = k-1$. Letting $s = p - r$, both $s$ and $s + p$ lie in $[1, k-1]$ and satisfy $p \mid (M + j)$, giving the dual divisibility.
- **Exactness at $i_0$:** Picking any prime $q \mid k$ (necessarily $q \ne p$), we have $v_q(j) < v_q(M)$ for all $1 \le j \le k-1$, so $v_q(\prod_{j \ne i_0} (n - j)) = v_q((k-1)!) < v_q(k!)$, proving $(n - i_0) \nmid \binom{n}{k}$.

## Verification

### 1. Lean 4.36.0 Kernel Verification (Zero Mathlib, Zero `sorry`, Zero `native_decide`)

```bash
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean Erdos1063UpperBound.lean
```

Expected output:
```text
'Erdos1063UpperBound.erdos_1063_of_prime_in_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2. Independent Python Verification (`math.comb`)

```bash
python3 verify.py
```

Checks prime existence in $(k/2, 2(k-1)/3]$ for all $k \in [27, 500]$ and verifies the exact $\binom{n}{k}$ divisibility condition for all $k \in [27, 50]$.

## License

MIT License (see `LICENSE`).

# Five cyclotomic coset formulas modulo powers of ten

**A unified arithmetic proof of five conjectured OEIS formulas, with Lean formalization.**

This project counts the orbits of multiplication by $q$ on the residue classes modulo $10^n$, for $q=3,7,9,11,13$. A single argument explains why all five orbit counts eventually become quadratic polynomials.

The work was developed with AI assistance. The original formulas are credited to their conjecturers, including Colin Barker; no claim of priority is made. These results were developed thanks to the [OEIS](https://oeis.org/).

> **Verification status:** All five final theorem declarations passed the reported local native Lean replay. Independent external review and reproduction remain pending.

[Results](#results) · [Mathematical proof](#mathematical-proof) · [Formal verification](#formal-verification) · [Reproduction](#reproduction-and-limitations) · [Releases](https://github.com/RyanAteser/cyclotomic-coset-certificates/releases)

## Results

Let $C_q(n)$ denote the number of cyclotomic cosets of $q$ modulo $10^n$, including the orbit of zero.

| OEIS entry | Multiplier $q$ | Closed formula for $C_q(n)$ | Valid for | Lean theorem |
| :--- | ---: | :--- | :---: | :--- |
| [A220018](https://oeis.org/A220018) | 3 | $8n^2-14n-1$ | $n\ge 3$ | [`orbit_count_3`](Proofs/FinalQ3V3.lean) |
| [A220019](https://oeis.org/A220019) | 7 | $80n^2-300n+185$ | $n\ge 4$ | [`orbit_count_7`](Proofs/FinalRemainingV3.lean) |
| [A220020](https://oeis.org/A220020) | 9 | $16n^2-28n-4$ | $n\ge 3$ | [`orbit_count_9`](Proofs/FinalRemainingV3.lean) |
| [A220021](https://oeis.org/A220021) | 11 | $8n^2-2n-1$ | $n\ge 2$ | [`orbit_count_11`](Proofs/FinalRemainingV3.lean) |
| [A221855](https://oeis.org/A221855) | 13 | $8n^2-14n$ | $n\ge 3$ | [`orbit_count_13`](Proofs/FinalRemainingV3.lean) |

**Key idea.** Rather than enumerate individual orbits, partition the residues by additive order. The contribution from each stratum stabilizes along both prime-power directions. Summing this stabilized grid gives an exact quadratic formula.

---

## Mathematical proof

### 1. Partition by additive order

Put $N=10^n$. Each residue $x$ has additive order

$$
d=\frac{N}{\gcd(N,x)}.
$$

The residues of additive order $d$ are exactly $x=(N/d)v$, where $0\le v<d$ and $\gcd(v,d)=1$. There are $\varphi(d)$ such residues, including one when $d=1$.

Since $q$ is coprime to $N$, multiplication by $q$ preserves additive order. Moreover,

$$
q^m x=x\pmod N
\quad\Longleftrightarrow\quad
d\mid(q^m-1).
$$

Consequently, every orbit in the order-$d$ stratum has length $\mathrm{ord}_d(q)$. Set $\mathrm{ord}_1(q)=1$.

Every divisor of $10^n$ has a unique representation $2^a5^b$, with $0\le a,b\le n$. The Chinese remainder theorem and multiplicativity of the totient yield the orbit-count identity:

$$
C_q(n)=\sum_{a=0}^{n}\sum_{b=0}^{n}
\frac{\varphi(2^a)\varphi(5^b)}
{\mathrm{lcm}(\mathrm{ord}_{2^a}(q),\mathrm{ord}_{5^b}(q))}.
$$

### 2. Determine the exact orbit periods

Write $v_p$ for the $p$-adic valuation.

**Powers of two.** For odd $q$ and odd $m$, the geometric sum gives

$$
v_2(q^m-1)=v_2(q-1).
$$

If $m=2^j h$, with $h$ odd and $j\ge1$, repeated difference-of-squares factorization gives

$$
v_2(q^m-1)=v_2(q-1)+v_2(q+1)+j-1.
$$

Every factor after the first squaring has valuation one, because $q^2\equiv1\pmod 8$. Thus, setting $s=v_2(q-1)$ and $t=v_2(q+1)$, the exact period is

$$
\mathrm{ord}_{2^a}(q)=
\begin{cases}
1 & a\le1,\\
2^{\max(a-s,0)} & a\ge2,\ q\equiv1\pmod4,\\
2^{\max(1,a-t)} & a\ge2,\ q\equiv3\pmod4.
\end{cases}
$$

**Powers of five.** Let $\rho=\mathrm{ord}_5(q)$ and $c=v_5(q^\rho-1)$. Whenever $5\mid(z-1)$ and $z>1$, the binomial expansion gives

$$
v_5(z^5-1)=v_5(z-1)+1.
$$

The first term has exactly the displayed valuation; all remaining terms have higher valuation. Raising $z$ to a positive exponent coprime to five leaves the valuation unchanged, by the geometric sum modulo five. Iteration therefore gives

$$
\mathrm{ord}_{5^b}(q)=
\begin{cases}
1 & b=0,\\
\rho\,5^{\max(b-c,0)} & b\ge1.
\end{cases}
$$

**Combined period.** For the five multipliers, put $r=\log_2\rho$ and define

$$
i=\begin{cases}0&a\le1,\\ f+\max(a-o,0)&a\ge2,\end{cases}
\qquad
j=\begin{cases}0&b=0,\\r&b\ge1.\end{cases}
$$

With $k=\max(b-c,0)$, the period modulo $2^a5^b$ is

$$
\mathrm{ord}_{2^a5^b}(q)=2^{\max(i,j)}5^k.
$$

The parameters below follow by reducing $q$ modulo five, factoring $q^\rho-1$, and applying the two-adic period formula. Here $A,B$ are the stabilization thresholds used in the next step.

| $q$ | $o$ | $f$ | $r$ | $c$ | $q^\rho-1$ | $A$ | $B$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 3 | 1 | 2 | 1 | 80 | 4 | 1 |
| 7 | 4 | 1 | 2 | 2 | 2400 | 5 | 2 |
| 9 | 3 | 0 | 1 | 1 | 80 | 4 | 1 |
| 11 | 3 | 1 | 0 | 1 | 10 | 3 | 1 |
| 13 | 2 | 0 | 2 | 1 | 28560 | 4 | 1 |

### 3. Establish stabilization of the stratum weights

For a fixed multiplier $q$, let

$$
W(a,b)=\frac{\varphi(2^a)\varphi(5^b)}{\mathrm{ord}_{2^a5^b}(q)}.
$$

The numerator is

$$
\varphi(2^a)\varphi(5^b)=
2^{\max(a-1,0)+2\,\mathbf{1}_{b>0}}5^{\max(b-1,0)}.
$$

For $a\ge A$, we have $i\ge j$ and each increment of $a$ increases $i$ by one. This exactly cancels the increase of the totient. For $b\ge B=c$, the five-adic exponent difference is constant at $c-1$, and $j$ is fixed.

Hence the entire infinite grid is determined by a finite rectangle:

$$
\boxed{W(a,b)=W(\min(a,A),\min(b,B)).}
$$

For example, the stabilized grid for $q=3$ is:

| $a\backslash b$ | $0$ | $1$ and above |
| :--- | ---: | ---: |
| 0 | 1 | 1 |
| 1 | 1 | 1 |
| 2 | 1 | 2 |
| 3 | 2 | 4 |
| 4 and above | 2 | 8 |

<details>
<summary>Complete finite weight tables for all five multipliers</summary>

Rows are indexed by $a=0,\ldots,A$; columns by $b=0,\ldots,B$. The last row and column extend indefinitely with unchanged weights.

~~~text
q = 3
  1   1
  1   1
  1   2
  2   4
  2   8

q = 7
  1   1   5
  1   1   5
  1   2  10
  2   4  20
  4   8  40
  4  16  80

q = 9
  1   2
  1   2
  2   4
  4   8
  4  16

q = 11
  1   4
  1   4
  1   4
  2   8

q = 13
  1   1
  1   1
  2   2
  2   4
  2   8
~~~

</details>

### 4. Sum the stabilized grid

Split the square of indices into four disjoint regions:

| Region | Definition | Contribution |
| :--- | :--- | :--- |
| Interior | $P=\sum_{a<A,\ b<B} W(a,b)$ | $P$ |
| Repeated column | $Q=\sum_{a<A} W(a,B)$ | $(n+1-B)Q$ |
| Repeated row | $R=\sum_{b<B} W(A,b)$ | $(n+1-A)R$ |
| Repeated corner | $K=W(A,B)$ | $(n+1-A)(n+1-B)K$ |

Whenever $n+1\ge\max(A,B)$, this gives the exact identity

$$
\begin{aligned}
C_q(n)={}&P+(n+1-B)Q\\
&+(n+1-A)R\\
&+(n+1-A)(n+1-B)K.
\end{aligned}
$$

The finite weights give the following constants:

| $q$ | $P$ | $Q$ | $R$ | $K$ |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 5 | 8 | 2 | 8 |
| 7 | 25 | 80 | 20 | 80 |
| 9 | 8 | 16 | 4 | 16 |
| 11 | 3 | 12 | 2 | 8 |
| 13 | 6 | 8 | 2 | 8 |

**Worked example — A220018.** For $q=3$, substitution of $A=4$, $B=1$, and the corresponding constants yields

$$
\begin{aligned}
C_3(n)&=5+8n+2(n-3)+8n(n-3)\\
&=8n^2-14n-1,\qquad n\ge3.
\end{aligned}
$$

In particular, $C_3(3)=29$, in agreement with the OEIS entry.

Expanding the same identity for the remaining multipliers proves all five formulas in the results table. The domain includes the boundary $n=\max(A,B)-1$, where the corresponding repeated region has zero copies.

The argument is universal, not an extrapolation from finitely many sequence terms.

---

## Formal verification

The formalization uses the actual Mathlib quotient of `ZMod` by the subgroup generated by the canonical unit $q$, rather than a substitute numerical count.

The final declarations belong to the namespace `CyclotomicCosets`:

| Proof source | Final declarations |
| :--- | :--- |
| [FinalQ3V3.lean](Proofs/FinalQ3V3.lean) | `orbit_count_3` |
| [FinalRemainingV3.lean](Proofs/FinalRemainingV3.lean) | `orbit_count_7`, `orbit_count_9`, `orbit_count_11`, `orbit_count_13` |

The accepted proof chain establishes exact periods, disjoint additive-order strata, finite orbit quotient cardinalities, and the final polynomial identities. Historical failed attempts are not certificates.

### Reported native replay results

| Metric | Result |
| :--- | ---: |
| Final theorem declarations checked | 5 |
| Distinct accepted theorem declarations | 125 |
| Accepted proof modules | 19 |
| Reconstructed declarations | 6,208 |
| Reconstructed inductive families | 225 |
| Reachable declarations per target (overlapping closures) | 10,590 |
| Wall time | 32.156 s |
| Job CPU time | 31.125 s |
| Peak job commit (bytes) | 817,483,776 |

All five final declarations were checked in a fresh environment, trusting the pinned Lean Init and Lean kernel. The reported dependency audits list only `Quot.sound`, `Classical.choice`, and `propext`. Forged-proof, missing-dependency, nonpositive-inductive, and low-heartbeat-cap controls were rejected.

### Checked export

- File: `CheckedCyclotomicCertificates.olean`
- Size: 18,215,088 bytes
- SHA-256:

~~~text
b481dead7f3ec07c1f104f9c4b394220dad5f25881ea8dbfb72337573c247f29
~~~

See [Releases](https://github.com/RyanAteser/cyclotomic-coset-certificates/releases) for published binaries and supporting evidence. An absent asset is not a published certificate. Publication and verification of uploaded assets are separate from local proof acceptance.

## Reproduction and limitations

### Pinned environment

| Component | Version or commit |
| :--- | :--- |
| Lean | 4.33.1 |
| Lean commit | `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |
| Mathlib commit | `0df444a360eaa60ab8c11dca51a86af692955474` |

The checked export is a selective logical slice, not an ordinary full Mathlib import; instance-registration metadata is absent. Do not import overlapping slices into one environment.

The following remain unverified:

- Ordinary Lake build and independent conventional statement comparison.
- Authenticated toolchain and Init provenance.
- Immutable external custody and external reproducibility.
- Independent human review or verification using an independent kernel implementation.

Native replay in a fresh environment used the same kernel implementation; it is not independent kernel verification or human review. See `REVIEW.md` when available.

## Acknowledgments

The [On-Line Encyclopedia of Integer Sequences](https://oeis.org/) and the original conjecturers, including Colin Barker, provided the formulas investigated in this project. The contribution here is the mathematical derivation and Lean formalization of those formulas, not their original discovery. No claim of priority is made.

Original private machine-specific records, unrelated research, and credentials are excluded from public distribution; originals remain preserved locally. Upstream Lean and Mathlib are Apache-2.0; their notices accompany distributed artifacts. No new project-wide license is asserted.

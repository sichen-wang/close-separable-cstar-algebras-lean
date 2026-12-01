# Lean 4 formalization of *Close separable C\*-algebras need not be isomorphic*

Every numbered statement of the paper is stated and proved in Lean. The proofs use Lean's standard axioms and fifteen published theorems, which are stated as axioms in `CloseCStarAlgebras/Axioms.lean`.

## Results

The statements are in `CloseCStarAlgebras/Main.lean`, in the namespace `CloseCStarAlgebras`, and are numbered as in the paper. Vignati's conjectures and questions are numbered as in arXiv:1812.01306v3. The objects $\pi_t$, $W_t$, $P_t$, $I$, $F_t$, $T_t$, $p_C$, $E$, $S(D)$, $\mathscr P(A)$ and $D_\alpha$ are those of the paper. The last column gives the axioms each statement uses, by the codes listed under [Axioms](#axioms).

| Paper | Statement | Lean | Axioms |
|---|---|---|---|
| Theorem 1.1 | there are a separable Hilbert space $H$ and a unital separable simple exact C\*-algebra $\mathcal A\subset B(H)$ such that for every $\varepsilon>0$ there are continuum many pairwise nonisomorphic unital separable simple exact C\*-algebras $\mathcal B\subset B(H)$ with $1_{\mathcal B}=1_{\mathcal A}$ and $d_{\mathrm{KK}}^{\mathrm{cb}}(\mathcal A,\mathcal B)<\varepsilon$ | `theorem_1_1` | all except L, CH, DS |
| Corollary 1.2 | there are unital separable simple exact C\*-algebras $\mathcal A$ and $\mathcal B_n\not\cong\mathcal A$ on a separable Hilbert space with $d_{\mathrm{KK}}^{\mathrm{cb}}(\mathcal A,\mathcal B_n)\to0$ such that the coronas of $\bigoplus_n\mathcal A$ and $\bigoplus_n\mathcal B_n$ are isomorphic by a topologically trivial isomorphism but are not algebraically isomorphic | `corollary_1_2` | all except L, CH, DS |
| Section 1 | both parts of Vignati's Conjecture 5.10 fail | `not_conjecture_5_10_1`, `not_conjecture_5_10_2` | all except L, CH, DS |
| Section 1 | Vignati's Conjecture 5.2 fails in ZFC: there are separable C\*-algebras whose coronas are isomorphic by a topologically trivial isomorphism but are not algebraically isomorphic | `not_conjecture_5_2` | all except L, CH, DS |
| Section 1 | condition (ii) of Vignati's Theorem 5.9 fails for the class of unital separable simple exact C\*-algebras | `reduced_product_condition_fails` | all except L, CH, DS |
| Lemma 2.1 | for $0<t\le1/2$, the unitary representation $\pi_t$ satisfies $\langle\pi_t(s_i)\delta_e,\delta_e\rangle=t$ and $\pi_t(g)-\lambda(g)$ has finite rank, and the unitary $W_t$ satisfies $W_t(\lambda(g)\otimes\lambda(g))W_t^\ast=\lambda(g)\otimes\pi_t(g)$ and $\Vert W_t-1\Vert\le4t$ | `lemma_2_1` | none |
| Lemma 2.2 | for $0<t\le1/2$ and $m>4/t^2$, the elements $y_i=\lambda(s_i)\otimes\pi_t(s_i)$ and $z_i=\rho(s_i)\otimes1$ satisfy $\Vert\sum_iy_iz_i\Vert\ge mt>2\sqrt m\ge\Vert\sum_iy_i\otimes z_i\Vert_{\min}$ | `lemma_2_2` | none |
| Lemma 3.1 | for a Hilbert space $K$ and the character $\chi$ of $\mathbb C1+\mathcal K(H_0)$ that vanishes on $\mathcal K(H_0)$, $\mathrm{id}\otimes\chi$ is a $\ast$-homomorphism of $B(K)\otimes(\mathbb C1+\mathcal K(H_0))$ onto $B(K)$ that maps $y\otimes1_{H_0}+c$ to $y$ for $c\in B(K)\otimes\mathcal K(H_0)$; in particular $\Vert y\Vert\le\Vert y\otimes1_{H_0}+c\Vert$ | `lemma_3_1` | none |
| Proposition 3.2 | for $0\le t\le1/2$, every element of $F_t$ is uniquely $c+y\otimes1_{H_0}$ with $c\in I$ and $y\in P_t$, the map $c+y\otimes1_{H_0}\mapsto y$ is a $\ast$-homomorphism onto $P_t$ with kernel $I$, so that $F_t/I\cong C^\ast_r(G)$ and $\Vert[y_{ij}]\Vert\le\Vert[c_{ij}+y_{ij}\otimes1_{H_0}]\Vert$ at every matrix level, the only ideals of $F_t$ are $0$, $I$ and $F_t$, and the center of $F_t$ is trivial | `proposition_3_2` | P |
| Proposition 3.3 | $F_t\not\cong F_0$ for $0<t\le1/2$ | `proposition_3_3` | P |
| Proposition 3.4 | for $0\le t\le1/2$, $T_t$ is a unital linear bijection with $\Vert T_t-\iota\Vert_{\mathrm{cb}}\le8t$ and $\Vert T_t^{-1}-\iota\Vert_{\mathrm{cb}}\le8t$ | `proposition_3_4` | none |
| Remark 3.5 | for $0\le t\le1/2$, $F_t$ is not nuclear and has the completely bounded approximation property with constant one; for $0<t\le1/2$, $F_t\not\cong F_0$, the distances $d_{\mathrm{KK}}(F_0,F_t)$ and $d_{\mathrm{KK}}^{\mathrm{cb}}(F_0,F_t)$ are at most $16t$, $\Vert T_t\Vert_{\mathrm{cb}}$ and $\Vert T_t^{-1}\Vert_{\mathrm{cb}}$ are at most $1+8t$, and the completely bounded Banach–Mazur distance between $F_0$ and $F_t$ is at most $(1+8t)^2$; for every $\varepsilon>0$ some such $F_t$ is at completely bounded Banach–Mazur distance less than $1+\varepsilon$ from $F_0$ | `remark_3_5` | P, L, CH, DS |
| Lemma 4.1 | for a nonzero unital C\*-algebra $C$, $p_C$ is a nonzero projection in the kernel of the canonical map onto the minimal tensor product, and $c\mapsto(c\otimes1\otimes1)p_C$ is an isomorphism of $C$ onto the corner of $p_C$ | `lemma_4_1` | T, BCH |
| Proposition 4.2 | for unital C\*-subalgebras $D$, $D_1$, $D_2$ of $E$, the algebra $S(D)$ is unital, separable, simple and exact, $D$ is isomorphic to the corner of a nonzero projection in $S(D)\otimes_{\max}C^\ast_r(\Gamma)^{\mathrm{op}}$, and if a linear bijection $D_1\to D_2$ and its inverse are within $\varepsilon>0$ of the inclusions into $E$ in completely bounded norm, then $d_{\mathrm{KK}}^{\mathrm{cb}}(S(D_1),S(D_2))\le2\varepsilon$, the distance being computed in $S(E)$ | `proposition_4_2` | T, BCH, GHW, CS, CN, CE, ET, EL, EE |
| Lemma 5.1 | for a separable unital C\*-algebra $A$, $\mathscr P(A)$ is countable, and $\mathscr P(B)=\mathscr P(A)$ whenever $B\cong A$ | `lemma_5_1` | none |
| Lemma 5.2 | $D_\alpha\cong D_\beta$ implies $\alpha=\beta$, and if $N\ge0$ is an integer and $\alpha_n=0$ for $n\le N$, there is a linear bijection $\Phi\colon D_{\mathbf 0}\to D_\alpha$ such that $\Phi$ and $\Phi^{-1}$ are within $2^{-N-1}$ of the inclusions into $E$ in completely bounded norm | `lemma_5_2` | P |
| Lemma 6.2 | if $A$ and $B$ act on the same Hilbert space and $d_{\mathrm{KK}}(A,B)<\varepsilon/4$, there is an $\varepsilon$-isomorphism $A\to B$ | `lemma_6_2` | none |
| Section 6 | with the $\varepsilon$-isomorphisms of Definition 6.1, Question 5.8 has a negative answer for the class of unital separable simple exact C\*-algebras | `negative_question_5_8` | all except L, CH, DS |

In Lean, a C\*-algebra is a norm-closed \*-subalgebra of the bounded operators on $\ell^2(\iota)$ for a type $\iota$, and unital algebras share the identity operator as unit. An algebra is exact if it has a faithful nuclear representation. The maximal tensor product acts on the direct sum over all commuting pairs of unital representations on an $\ell^2$ space large enough to contain every cyclic representation, and the opposite algebra $C^\ast_r(\Gamma)^{\mathrm{op}}$ is the algebra generated by the right regular representation. Some statements are proved in Lean for a wider range of parameters than in the paper.

## Definitions

The definitions used in the statements are in the following files.

| File | Definitions |
|---|---|
| `Basic/Algebras.lean` | concrete C\*-algebras, `Alg` (unital) and `NAlg`; simplicity, `IsSimple`; isomorphism, `IsIso`; the compact operators, `compactOps`; the spatial tensor product, `spatial` |
| `Distance/Matrix.lean` | the two Kadison–Kastler distances, `dKK` and `dKKcb`; completely bounded estimates, `CBBound` and `NearInclusion`; the completely bounded Banach–Mazur bound, `dcbLE`; nuclearity, `IsNuclear`; the approximation property, `HasCMAP`; exactness, `IsExact` |
| `MaxTensor/Universal.lean` | the maximal tensor product, `maxTensor`; the canonical map onto the spatial tensor product, `kappa` |
| `FreeGroup/Regular.lean` | the free group, `G`; $C^\ast_r(G)$, `A`; the group $\Gamma=\mathrm{SL}_3(\mathbb Z)$, `Γ`; $C^\ast_r(\Gamma)$, `Q`; its opposite algebra, `Qρ` |
| `Deformation/Representation.lean` | $\pi_t$, `piDef`; $W_t$, `W`; $P_t$, `P` |
| `Algebras/Split.lean` | $I$, `I0`; $F_t$, `F` |
| `Algebras/ScalarQuotient.lean` | $B(K)\otimes(\mathbb C1+\mathcal K(H_0))$, `scalarExtension` |
| `Algebras/Perturbation.lean` | the formula defining $T_t$, `ActsOnSplit` |
| `Kazhdan/Projection.lean` | $p_C$, `pD` |
| `Kazhdan/Invariant.lean` | membership in $\mathscr P(A)$, `PInvariant` |
| `Simple/Limit.lean` | the embedding $\psi$, `Embedding`; $S(D)$, `simpleLimit` |
| `Encoding/Stars.lean` | $D_\alpha$, `encoded`; the conclusion of Theorem 1.1, `ContinuumNeighbours` |
| `Corona/Quotient.lean` | multipliers, `Mult`; coronas, `Corona`; topologically and algebraically trivial isomorphisms, `IsTopologicallyTrivial` and `IsAlgebraicallyTrivial` |
| `Corona/Sums.lean` | $c_0$-direct sums, `c0Sum`; the conclusion of Corollary 1.2, `CoronaConclusion` |
| `Vignati/Distance.lean` | the $\varepsilon$-isomorphisms of Definition 6.1, `EpsilonIso` |

## Axioms

The second column gives the place in the paper where each theorem is used.

| Code | Paper | Lean | Source |
|---|---|---|---|
| P | Section 2 | `powers` | de la Harpe–Skandalis, Math. Ann. 273 (1986), Theorem I; Powers, Duke Math. J. 42 (1975) |
| L | Remark 3.5 | `nuclear_amenable` | Lance, J. Funct. Anal. 12 (1973); Brown–Ozawa, *C\*-Algebras and Finite-Dimensional Approximations* (2008), Theorem 2.6.8 |
| CH | Remark 3.5 | `deCanniereHaagerup` | de Cannière–Haagerup, Amer. J. Math. 107 (1985), Corollary 3.11 |
| DS | Remark 3.5 | `split_cmap` | Dykema–Smith, Houston J. Math. 31 (2005), Theorem 1 |
| T | Section 4 | `kazhdan_pair` | Bekka–de la Harpe–Valette, *Kazhdan's Property (T)* (2008), Theorem 4.2.5 |
| BCH | Lemma 4.1 | `gamma_trace` | Bekka–Cowling–de la Harpe, Publ. Math. IHÉS 80 (1994), Theorem 1 |
| GHW | Section 4 | `gamma_exact` | Guentner–Higson–Weinberger, Publ. Math. IHÉS 101 (2005), Theorem 6 |
| FE | Section 5 | `free_exact` | Brown–Ozawa, Proposition 5.1.8 |
| CS | Section 4 | `cuntz_simple` | Cuntz, Comm. Math. Phys. 57 (1977), Theorem 1.12 |
| CN | Section 4 | `cuntz_tensor` | Cuntz (1977), §2.3; Blackadar, *Operator Algebras* (2006), II.9.4.1 |
| CE | Section 4 | `cuntz_exact` | Cuntz (1977), §2.3; Brown–Ozawa, §2.3 |
| KP | Section 4 | `embed_cuntz` | Kirchberg–Phillips, J. Reine Angew. Math. 525 (2000), Theorem 2.8 |
| ET | Sections 4 and 5 | `exact_spatial` | Brown–Ozawa, Proposition 10.2.7 |
| EL | Proposition 4.2 | `exact_union` | Blackadar, IV.3.4.4 |
| EE | Sections 4 and 5 | `exact_split_compacts` | Blackadar, IV.3.4.20 |

## Build

Lean 4.35.0 and Mathlib v4.35.0, pinned by `lean-toolchain` and `lake-manifest.json`.

```bash
lake exe cache get
lake build
lake env lean Audit.lean
```

The last command prints the axioms of every statement in the Results table.

## Layout

| Directory | Contents |
|---|---|
| `CloseCStarAlgebras/Basic/` | Operators on $\ell^2$, concrete C\*-algebras and spatial tensor products |
| `CloseCStarAlgebras/Distance/` | Kadison–Kastler distances, matrix amplifications, nuclearity and exactness |
| `CloseCStarAlgebras/FreeGroup/` | The free group, its Cayley tree, regular representations and nonamenability |
| `CloseCStarAlgebras/Deformation/` | Lemmas 2.1 and 2.2 |
| `CloseCStarAlgebras/Algebras/` | Lemma 3.1, Propositions 3.2–3.4 and Remark 3.5 |
| `CloseCStarAlgebras/Quotient/` | Quotients by closed ideals |
| `CloseCStarAlgebras/MaxTensor/` | Maximal tensor products |
| `CloseCStarAlgebras/Kazhdan/` | Kazhdan projections and Lemmas 4.1 and 5.1 |
| `CloseCStarAlgebras/Simple/` | The Cuntz algebra and Proposition 4.2 |
| `CloseCStarAlgebras/Encoding/` | The algebras $D_\alpha$, Lemma 5.2 and Theorem 1.1 |
| `CloseCStarAlgebras/Corona/` | Coronas and Corollary 1.2 |
| `CloseCStarAlgebras/Vignati/` | Definition 6.1, Lemma 6.2 and Vignati's conjectures and questions |

## License

MIT; see `LICENSE`.

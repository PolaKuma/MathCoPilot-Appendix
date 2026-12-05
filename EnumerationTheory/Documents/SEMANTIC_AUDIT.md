# Source alignment review

The textbook source is *遍历理论及其应用* by 叶向东, 黄文 and 邵松, May 2023 edition. Page numbers below use the printed page. The three local PDFs are the source for this review. The textbook extraction supplied by the author provides 736 numbered entries. Its SHA-256 is `e3f83eda4ed171a628ec5a3be564dbcb3f7ca480f451a2eb555115b11c3b0137`.

The [source index](../../reports/source-coverage.tsv) maps all 736 entries to declarations by the number in the Lean docstring. `lean_declarations` gives `relative-file::declaration`, relative to the textbook `Lean/` tree. Some textbook entries map to several Lean declarations. This is an inventory of source references. The tables below record the items for which the Lean statements or proofs changed after comparison with the source. Unlisted entries and the internal support lemmas still need a declaration-level semantic review.

## Discontinuous Galerkin examples

| Source | Lean entry | Source alignment |
|---|---|---|
| Exp.1 §§1.1–1.2 | [`Exp1.theorem1AsStated` and `Exp1.sobolev_global_main_theorem_DGSpace`](../../DG/Exp1SobolevSpace.lean) | The source proposition places the mesh-independent constant before `∀ T`. The proved estimate places the fixed horizon before the constant. Both use the periodic problem, a fixed quasi-uniformity ratio, and Gauss–Radau initial data. |
| Exp.1 §§1.3, (4)–(7) | [`Exp1.IsLocalGaussRadauProjection`](../../DG/Exp1Core.lean), [`Exp1.gaussRadau_projection_error_bound`](../../DG/Exp1Projection.lean) | The moments and upwind right trace are represented on the reference coordinate. The complete inequality (6) is stated as [`Exp1.projectionEstimate6AsStated`](../../DG/Exp1SobolevSpace.lean). Its `L²` term and the `L²` estimate (7) are proved. |
| Exp.2 §2.1, (14)–(15) | [`Exp2.standardGaussRadau_moment_and_trace`](../../DG/Exp2SourceStatements.lean) | The moment holds for every polynomial in `Polynomial.degreeLT ℝ k`, including zero when `k = 0`, and the right trace is taken from the continuous representative of the Sobolev class. The degree bound, physical-cell moment and trace are proved after the affine change of variables. |
| Exp.2 Theorem 2 and physical scaling | [`Exp2.standard_main_theorem`](../../DG/Exp2StandardSobolev.lean) | The reference and physical statements use Mathlib `Lp` equivalence classes. One constant per degree controls the two estimates by the order-`k+1` seminorm, including the factor `h^(k+1)` in the physical estimate. |

Exp.1 states “for every `T > 0`” after introducing `C` on p. 1. The proof on pp. 3–4 gives a bound for each fixed time horizon. A single constant for all time fails even for degree zero on uniform meshes. For periodic sinusoidal initial data, the nonconstant semidiscrete upwind Fourier mode decays as time increases at every fixed mesh size. The exact advection solution retains its `L²` norm. Taking a sufficiently large time on each successively finer mesh rules out a uniform `C h` bound.

## Ergodic theory textbook

| Source | Corrections |
|---|---|
| Definition 0.1.1 and Example 0.1.5, pp. 1–2 | Require a nonempty carrier in the textbook-facing σ-algebra definition. The trivial σ-algebra supports a probability measure on every nonempty carrier. Counting measure gives extended cardinality, and the Dirac formula applies to all measurable sets without assuming measurable singletons. |
| Examples 1.2.10–11, pp. 43–44 | Require actual compact metrizable topological group structure, Haar probability, and a continuous surjective group endomorphism in the abstract endomorphism and affine predicates. The concrete examples already establish measure preservation with these hypotheses. |
| Remark 2.1.2, p. 53 | Use a measure-preserving map and exact invariant sets for the general-measure definition. Represent the positive return-time set as a separate object of the remark, so the definition applies to infinite measures. |
| Remark 3.1.9, p. 123 | Use Mathlib's Hausdorff dimension. The old proof used the real-valued diameter of an unbounded covering set, which evaluates to zero. The corrected Einsiedler–Katok–Lindenstrauss result is an open `Prop` declaration. |
| Remark 3.2.3 and (3.2.7)–(3.2.8), pp. 128–129 | Keep integer part zero when shifting the Gauss digit coding. Use the reciprocal fractional-part iterate for complete quotients, including nonzero integer part in the input. Both formulas are proved. |
| Definition 4.2.2 and Remark 4.2.3, pp. 150–151 | Semi-conjugacy uses a measure-algebra homomorphism that intertwines the dynamics. The pullback of a factor map now proves the intertwining identity modulo null sets. |
| Definition 4.5.1 and Theorems 4.5.5–6, pp. 165, 168–170 | Use a compact group of commuting measure-preserving automorphisms and its invariant factor. The Rohlin representation respects the specified factor map and has invertible fiber maps. The stronger group representation over Haar fibers is open. The proved general skew-product consequence still uses the existing Chapter 4 external input. |
| Definition 5.1.1 and Example 5.1.4, pp. 173–177 | Add the general compact Hausdorff monoid action, factor map and conjugacy. The two-sided finite-type shift uses equality of the image with the subshift. |
| Remark 5.2.4, Theorem 5.2.5 and Example 5.5.9, pp. 179–180, 200–201 | Use the subspace topology on the periodic points of the tent map. State each transitivity characterization as an equivalence. The disk example squares the canonical angular coordinate, with reduction modulo a full turn. |
| Theorems 6.1.7 and 6.4.2, Lemma 6.1.8 and Example 6.4.9, pp. 221–223, 233, 237 | Use bounded continuous tests for weak convergence on arbitrary metric spaces. State each Portmanteau and unique-ergodicity characterization as an equivalence. Restore continuity of the push-forward and the six strictly ergodic examples. |
| Examples 7.8.9–10, pp. 291–292 | The uniform Bernoulli and Parry measures exhaust all maximal-entropy measures in their respective shifts. |
| Theorems 7.9.1 and 7.9.6, pp. 293, 300 | Use a surjective group endomorphism for the affine Haar system. Model the torus by a product of circles and the linear part by an integer matrix. The entropy theorem identifies the Haar entropies of the affine and linear parts. |
| Topology after Definition 8.1.3, pp. 323–324 | State agreement between the rectangle-test joining topology and the induced weak topology when compatible compact metric models are given. |
| Theorem 9.3.1, p. 353 | Take the modulus of the complex correlation average before the upper limit. |
| Theorems 9.5.2, 9.5.5, 9.5.7 and Remark 9.5.6, pp. 359–364 | Require existence of a positive Cesàro limit. For the positive double average, use the forward iterates of `T` directly. Signed powers use an integer action. The Kronecker factor acts on a compact metrizable group and its σ-algebra is identified modulo null sets. |
| Definitions 9.8.3, 9.8.6 and Lemma 9.8.5, pp. 383–384 | Idempotent classes are closed under every countable joining of members. Use a discrete monoid action, express the maximal factor as a property of a specified factor, and state uniqueness up to isomorphism. |
| Definition 9.9.3 and Theorems 9.9.6 and 9.9.9, pp. 393–397 | Allow the trivial group in the order-zero nilsystem case. Express equivalence with each characterization of the measurable and topological systems of the given order. |

Theorem 0.1.4 on p. 2 omits mutual singularity in its uniqueness claim. The Lean Jordan decomposition already requires this condition. Adding the same nonzero finite measure to both parts preserves their difference, so uniqueness requires a restriction on the two parts.

Existing `sorry` proofs in Chapters 5–9 remain open. `MathCopilotPrior.bergelsonHostKra_multipleKhintchine` and `MathCopilotPrior.chapter04_results` remain the explicit literature inputs for Chapters 2 and 4. The three additional Lean files supplied during the review match their copies at the original repository snapshot. The Chapter 2 spectral support file contains checked theorems. The other two retain their respective axiom declarations. See the [verification manifest](../Lean/VERIFICATION.md) for the build and proof status.

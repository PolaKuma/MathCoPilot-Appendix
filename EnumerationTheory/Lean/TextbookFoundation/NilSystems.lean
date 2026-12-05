import TextbookFoundation.TopologicalSystem

/-! Shared nilpotent group, compact nilmanifold, and translation definitions. -/

noncomputable section

namespace Chapter09

universe u

/-- Nilpotency of class at most `d`. Class zero is the trivial group, which
appears in the order-zero case of the Host–Kra structure theorem. -/
def NilpotentGroupOfStep (G : Type u) [Group G] (d : ℕ) : Prop :=
  lowerCentralSeries G d = ⊥

/-- A concrete topological characterization of a finite-dimensional Lie
group: a second-countable Hausdorff topological group which is locally
Euclidean.  For topological groups this is equivalent to carrying a Lie-group
structure, and avoids hiding the geometric hypothesis behind a bare label. -/
def IsFiniteDimensionalLieGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  T2Space G ∧ SecondCountableTopology G ∧
  Continuous (fun p : G × G => p.1 * p.2) ∧
  Continuous (fun g : G => g⁻¹) ∧
  ∃ n : ℕ, ∀ g : G, ∃ U : Set G,
    ∃ V : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ IsOpen V ∧ g ∈ U ∧ Nonempty (U ≃ₜ V)

/-- A discrete cocompact subgroup represented together with its left-coset
space.  The fiber equation says exactly that `Q` is `G / lattice`. -/
def IsLatticeQuotient (G Q : Type u) [Group G]
    [TopologicalSpace G] [TopologicalSpace Q]
    (lattice : Set G) (quotientMap : G -> Q) : Prop :=
  (1 : G) ∈ lattice ∧
  (∀ a ∈ lattice, ∀ b ∈ lattice, a * b ∈ lattice) ∧
  (∀ a ∈ lattice, a⁻¹ ∈ lattice) ∧
  (∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ U ∩ lattice = {1}) ∧
  IsCompact (Set.univ : Set Q) ∧ Continuous quotientMap ∧
  Function.Surjective quotientMap ∧
  (∀ V : Set Q, IsOpen V ↔ IsOpen (quotientMap ⁻¹' V)) ∧
  ∀ g h, quotientMap g = quotientMap h ↔ ∃ γ ∈ lattice, h = g * γ

/-- A topological realization as a translation on a compact nilmanifold. -/
def IsNilTranslationSystem (S : Chapter05.System.{u}) (d : ℕ) : Prop :=
  ∃ G : Type u, ∃ _ : Group G, ∃ _ : TopologicalSpace G,
    IsFiniteDimensionalLieGroup G ∧ NilpotentGroupOfStep G d ∧
    ∃ lattice : Set G, ∃ Q : Type u, ∃ _ : TopologicalSpace Q,
    ∃ quotientMap : G -> Q, IsLatticeQuotient G Q lattice quotientMap ∧
    ∃ action : G -> Q -> Q, ∃ τ : G, ∃ e : S.X ≃ₜ Q,
      (∀ g h x, action (g * h) x = action g (action h x)) ∧
      (∀ x, action 1 x = x) ∧
      (∀ g h, action g (quotientMap h) = quotientMap (g * h)) ∧
      (∀ g, Continuous (action g)) ∧
      ∀ x, e (S.T x) = action τ (e x)

end Chapter09

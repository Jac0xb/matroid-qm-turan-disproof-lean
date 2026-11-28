module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# Core Definitions for `QmTuran`

Verbatim copy of the definitions in `Challenge.lean` (so `Solution.lean` has zero dependency
on `Challenge.lean`'s `sorry` theorems while matching every declaration definitionally).
-/

@[expose] public section

open scoped Polynomial BigOperators Classical

namespace QmTuran

/-- A finite matroid on a finite ground set `α`, specified by the three standard Whitney–Oxley
rank axioms. -/
structure FinMatroid (α : Type*) [Fintype α] [DecidableEq α] where
  /-- The rank function on subsets of the ground set. -/
  rk : Finset α → ℕ
  /-- Subcardinality: the rank of any subset is at most its cardinality. -/
  rk_le_card : ∀ A : Finset α, rk A ≤ A.card
  /-- Monotonicity: larger subsets have at least as large rank. -/
  rk_mono : ∀ ⦃A B : Finset α⦄, A ⊆ B → rk A ≤ rk B
  /-- Submodularity: `rk(A ∪ B) + rk(A ∩ B) ≤ rk(A) + rk(B)`. -/
  rk_submod : ∀ A B : Finset α, rk (A ∪ B) + rk (A ∩ B) ≤ rk A + rk B

namespace FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The rank of the matroid `M`. -/
def rank (M : FinMatroid α) : ℕ := M.rk Finset.univ

/-- A finite matroid is simple iff it has no loops and no parallel elements (equivalently,
every subset of cardinality at most 2 has rank equal to its cardinality). -/
def IsSimple (M : FinMatroid α) : Prop :=
  ∀ A : Finset α, A.card ≤ 2 → M.rk A = A.card

/-- Standard Tutte 3-connectivity: `M` has neither a 1-separation nor a 2-separation. -/
def IsThreeConnected (M : FinMatroid α) : Prop :=
  (∀ A : Finset α, 1 ≤ A.card → 1 ≤ Aᶜ.card → M.rank + 1 ≤ M.rk A + M.rk Aᶜ) ∧
  (∀ A : Finset α, 2 ≤ A.card → 2 ≤ Aᶜ.card → M.rank + 2 ≤ M.rk A + M.rk Aᶜ)

/-- A subset `F` is a flat (closed set) of `M` iff adding any element outside `F` strictly
increases its rank. -/
def IsFlat (M : FinMatroid α) (F : Finset α) : Prop :=
  ∀ x : α, x ∉ F → M.rk F < M.rk (insert x F)

/-- The finite set of all flats of `M`. -/
noncomputable def flats (M : FinMatroid α) : Finset (Finset α) := by
  classical
  exact Finset.univ.filter M.IsFlat

/-- The bottom flat of `M` (the set of loops; empty when `M` is simple). -/
noncomputable def botFlat (M : FinMatroid α) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => M.rk {x} = 0)

/-- The closed interval `[F, G]` in the lattice of flats of `M`. -/
noncomputable def interval (M : FinMatroid α) (F G : Finset α) : Finset (Finset α) :=
  M.flats.filter (fun H => F ⊆ H ∧ H ⊆ G)

/-- The Möbius function `μ(F, G)` on the lattice of flats of `M`, defined by the standard
poset recursion `∑_{F ≤ H ≤ G} μ(F, H) = δ_{F, G}`. -/
noncomputable def mu (M : FinMatroid α) (F G : Finset α) : ℤ :=
  if M.IsFlat F ∧ M.IsFlat G ∧ F ⊆ G then
    if F = G then 1
    else - ∑ H ∈ (M.interval F G).erase G,
      if M.rk H - M.rk F < M.rk G - M.rk F then mu M F H else 0
  else 0
termination_by M.rk G - M.rk F

/-- The characteristic polynomial `χ_{[F, G]}(t) = ∑_{H ∈ [F, G]} μ(F, H) t^{rk(G) - rk(H)}`
of the interval `[F, G]` in the lattice of flats of `M`. -/
noncomputable def charPoly (M : FinMatroid α) (F G : Finset α) : ℤ[X] :=
  ∑ H ∈ M.interval F G, Polynomial.C (M.mu F H) * Polynomial.X ^ (M.rk G - M.rk H)

/-- Truncate a polynomial to its terms of degree strictly less than `n`. -/
noncomputable def lowTrunc (n : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range n, Polynomial.C (p.coeff k) * Polynomial.X ^ k

/-- The Kazhdan–Lusztig polynomial `P_{[F, G]}(t)` (Elias–Proudfoot–Wakefield 2016). -/
noncomputable def klPoly (M : FinMatroid α) (F G : Finset α) : ℤ[X] :=
  if M.IsFlat F ∧ M.IsFlat G ∧ F ⊆ G then
    if F = G then 1
    else
      let rhs : ℤ[X] :=
        ∑ H ∈ (M.interval F G).erase F,
          if M.rk G - M.rk H < M.rk G - M.rk F then
            M.charPoly F H * klPoly M H G
          else 0;
      - lowTrunc ((M.rk G - M.rk F + 1) / 2) rhs
  else 0
termination_by M.rk G - M.rk F

/-- The inverse Kazhdan–Lusztig polynomial `Q_{[F, G]}(t)` (Gao–Xie 2021). -/
noncomputable def invKLPoly (M : FinMatroid α) (F G : Finset α) : ℤ[X] :=
  if M.IsFlat F ∧ M.IsFlat G ∧ F ⊆ G then
    if F = G then 1
    else
      Polynomial.C ((-1 : ℤ) ^ (M.rk G - M.rk F - 1)) *
        ∑ H ∈ (M.interval F G).erase G,
          if M.rk H - M.rk F < M.rk G - M.rk F then
            Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * invKLPoly M F H * M.klPoly H G
          else 0
  else 0
termination_by M.rk G - M.rk F

/-- The inverse Kazhdan–Lusztig polynomial `Q_M(t)` of the matroid `M`. -/
noncomputable def QPoly (M : FinMatroid α) : ℤ[X] :=
  M.invKLPoly M.botFlat Finset.univ

end FinMatroid

end QmTuran

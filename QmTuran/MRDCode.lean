module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Data.Finset.Card

/-!
# Linearized-Polynomial MRD Code in `End_F(K)` for `[K : F] = 4`

Given a finite field `F` of characteristic `p` and cardinality `q = Fintype.card F`, we set
`K := FiniteField.Extension F p 4` (`Module.finrank F K = 4`, `Fintype.card K = q^4`) and define
the linearized-polynomial bijection `(Fin 4 → K) ≃ (K →ₗ[F] K)` via
`c ↦ (x ↦ ∑ i : Fin 4, c i * x ^ (q ^ i))`.

We prove the elementary root-counting MRD kernel bound:
if `L₁ ≠ L₂ : K →ₗ[F] K` have the same top coefficient `cosetOf L₁ = cosetOf L₂`,
then `Module.finrank F (LinearMap.ker (L₁ - L₂)) ≤ 2`, and therefore their graphs in `K × K`
intersect in dimension at most `2` (and in dimension at most `3` whenever `L₁ ≠ L₂`).
-/

@[expose] public section

open scoped Polynomial BigOperators

namespace QmTuran.MRD

section FintypeInstances

variable {F : Type*} [Field F] [Fintype F]

lemma card_eq_pow_finrank {W : Type*} [AddCommGroup W] [Module F W] [Fintype W] :
    Fintype.card W = (Fintype.card F) ^ (Module.finrank F W) := by
  let b := Module.finBasis F W
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]

noncomputable instance instFintypeLinMap {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Finite V] [Finite W] :
    Fintype (V →ₗ[F] W) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun f : V →ₗ[F] W => (f : V → W)) DFunLike.coe_injective)

end FintypeInstances

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The degree-4 finite-field extension `K = 𝔽_{q^4}` of `F = 𝔽_q`. -/
abbrev Ext4 := FiniteField.Extension F p 4

noncomputable instance instFintypeExt4 : Fintype (Ext4 F p) :=
  Fintype.ofFinite (Ext4 F p)

noncomputable instance instDecidableEqExt4 : DecidableEq (Ext4 F p) :=
  Classical.decEq _

omit [DecidableEq F] in
lemma finrank_ext4 : Module.finrank F (Ext4 F p) = 4 :=
  FiniteField.finrank_extension F p 4

omit [DecidableEq F] in
lemma card_ext4 : Fintype.card (Ext4 F p) = (Fintype.card F) ^ 4 := by
  rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, ← Fintype.card_eq_nat_card]

/-- The `i`-th iterated `F`-Frobenius `x ↦ x ^ (q ^ i)` on `K = Ext4 F p`, as an `F`-linear map. -/
noncomputable def frobLin (i : ℕ) : Ext4 F p →ₗ[F] Ext4 F p :=
  ((FiniteField.Extension.frob F p 4) ^ i).toLinearMap

omit [DecidableEq F] in
lemma frobLin_apply (i : ℕ) (x : Ext4 F p) :
    frobLin F p i x = x ^ ((Fintype.card F) ^ i) := by
  change ((FiniteField.Extension.frob F p 4) ^ i) x = _
  rw [FiniteField.Extension.frob_iterate_apply, Nat.card_eq_fintype_card]

/-- The `F`-linear map `x ↦ ∑ i : Fin 4, c i * x ^ (q ^ i)` attached to `c : Fin 4 → K`. -/
noncomputable def linPolyMap (c : Fin 4 → Ext4 F p) : Ext4 F p →ₗ[F] Ext4 F p :=
  ∑ i : Fin 4, (LinearMap.mulLeft F (c i)).comp (frobLin F p i.val)

omit [DecidableEq F] in
lemma linPolyMap_apply (c : Fin 4 → Ext4 F p) (x : Ext4 F p) :
    linPolyMap F p c x = ∑ i : Fin 4, c i * x ^ ((Fintype.card F) ^ i.val) := by
  simp [linPolyMap, frobLin_apply]

omit [DecidableEq F] in
lemma linPolyMap_sub (c₁ c₂ : Fin 4 → Ext4 F p) :
    linPolyMap F p (c₁ - c₂) = linPolyMap F p c₁ - linPolyMap F p c₂ := by
  ext x
  simp only [linPolyMap_apply, LinearMap.sub_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => sub_mul _ _ _

/-- The corresponding polynomial `∑ i : Fin 4, C (c i) * X ^ (q ^ i) ∈ K[X]`. -/
noncomputable def linPoly (c : Fin 4 → Ext4 F p) : (Ext4 F p)[X] :=
  ∑ i : Fin 4, Polynomial.C (c i) * Polynomial.X ^ ((Fintype.card F) ^ i.val)

omit [DecidableEq F] in
lemma eval_linPoly (c : Fin 4 → Ext4 F p) (x : Ext4 F p) :
    (linPoly F p c).eval x = linPolyMap F p c x := by
  simp [linPoly, linPolyMap_apply, Polynomial.eval_finsetSum]

omit [DecidableEq F] in
lemma coeff_linPoly (c : Fin 4 → Ext4 F p) (j : Fin 4) :
    (linPoly F p c).coeff ((Fintype.card F) ^ j.val) = c j := by
  unfold linPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    have hne : (Fintype.card F) ^ j.val ≠ (Fintype.card F) ^ i.val := fun h =>
      hij (Fin.ext (Nat.pow_right_injective hq h).symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

omit [DecidableEq F] in
lemma linPoly_ne_zero_of_ne_zero {c : Fin 4 → Ext4 F p} (hc : c ≠ 0) :
    linPoly F p c ≠ 0 := by
  intro h0
  apply hc
  funext j
  have := congrArg (fun P : (Ext4 F p)[X] => P.coeff ((Fintype.card F) ^ j.val)) h0
  simpa [coeff_linPoly] using this

omit [DecidableEq F] in
lemma natDegree_linPoly_le (c : Fin 4 → Ext4 F p) :
    (linPoly F p c).natDegree ≤ (Fintype.card F) ^ 3 := by
  unfold linPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i _ => ?_⟩
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_X_pow]
  exact Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_lt_succ i.isLt)

omit [DecidableEq F] in
lemma natDegree_linPoly_le_sq {c : Fin 4 → Ext4 F p} (hc3 : c 3 = 0) :
    (linPoly F p c).natDegree ≤ (Fintype.card F) ^ 2 := by
  unfold linPoly
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i _ => ?_⟩
  by_cases hi : i = 3
  · subst hi; simp [hc3]
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    have hi2 : i.val ≤ 2 := by omega
    exact Nat.pow_le_pow_right Fintype.card_pos hi2

omit [DecidableEq F] in
lemma linPolyMap_injective : Function.Injective (linPolyMap F p) := by
  intro c₁ c₂ h
  set c : Fin 4 → Ext4 F p := c₁ - c₂
  have hzero : ∀ x : Ext4 F p, (linPoly F p c).eval x = 0 := fun x => by
    rw [eval_linPoly, linPolyMap_sub, LinearMap.sub_apply, h, sub_self]
  by_contra hne
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr hne
  have hP_ne : linPoly F p c ≠ 0 := linPoly_ne_zero_of_ne_zero F p hc_ne
  have hcard_roots : Fintype.card (Ext4 F p) ≤ (linPoly F p c).natDegree := by
    have hsub : (Finset.univ : Finset (Ext4 F p)) ⊆ (linPoly F p c).roots.toFinset := fun x _ => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      exact hzero x
    calc Fintype.card (Ext4 F p) = (Finset.univ : Finset (Ext4 F p)).card := rfl
      _ ≤ (linPoly F p c).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (linPoly F p c).roots.card := Multiset.toFinset_card_le _
      _ ≤ (linPoly F p c).natDegree := Polynomial.card_roots' _
  have hdeg := natDegree_linPoly_le F p c
  rw [card_ext4 F p] at hcard_roots
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hlt : (Fintype.card F) ^ 3 < (Fintype.card F) ^ 4 :=
    Nat.pow_lt_pow_right hq (by decide)
  omega

/-- Bijection between coefficient 4-tuples `Fin 4 → K` and `F`-linear endomorphisms `K →ₗ[F] K`. -/
noncomputable def linPolyEquiv : (Fin 4 → Ext4 F p) ≃ (Ext4 F p →ₗ[F] Ext4 F p) := by
  classical
  have hcard : Fintype.card (Fin 4 → Ext4 F p) = Fintype.card (Ext4 F p →ₗ[F] Ext4 F p) := by
    let b := Module.finBasisOfFinrankEq F (Ext4 F p) (finrank_ext4 F p)
    exact Fintype.card_congr (b.constr F).toEquiv
  exact Equiv.ofBijective (linPolyMap F p)
    ((Fintype.bijective_iff_injective_and_card (linPolyMap F p)).mpr
      ⟨linPolyMap_injective F p, hcard⟩)

omit [DecidableEq F] in
lemma linPolyEquiv_apply (c : Fin 4 → Ext4 F p) :
    linPolyEquiv F p c = linPolyMap F p c := rfl

omit [DecidableEq F] in
lemma card_end_ext4 : Fintype.card (Ext4 F p →ₗ[F] Ext4 F p) = (Fintype.card F) ^ 16 := by
  classical
  rw [← Fintype.card_congr (linPolyEquiv F p), Fintype.card_fun, Fintype.card_fin, card_ext4 F p]
  ring

/-- The Gabidulin MRD coset label of `L : K →ₗ[F] K`: its `x^{q^3}` linearized coefficient. -/
noncomputable def cosetOf (L : Ext4 F p →ₗ[F] Ext4 F p) : Ext4 F p :=
  (linPolyEquiv F p).symm L 3

omit [DecidableEq F] in
/-- Core MRD bound: two distinct endomorphisms in the same Gabidulin coset agree on a subspace
of dimension at most `2`. -/
theorem finrank_ker_sub_le_two {L₁ L₂ : Ext4 F p →ₗ[F] Ext4 F p}
    (hne : L₁ ≠ L₂) (hcos : cosetOf F p L₁ = cosetOf F p L₂) :
    Module.finrank F (LinearMap.ker (L₁ - L₂)) ≤ 2 := by
  classical
  set c₁ := (linPolyEquiv F p).symm L₁
  set c₂ := (linPolyEquiv F p).symm L₂
  set c : Fin 4 → Ext4 F p := c₁ - c₂
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hne
    have h12 : c₁ = c₂ := sub_eq_zero.mp h0
    have := congrArg (linPolyEquiv F p) h12
    simpa [c₁, c₂] using this
  have hc3 : c 3 = 0 := by
    change c₁ 3 - c₂ 3 = 0
    exact sub_eq_zero.mpr hcos
  have hmap : linPolyMap F p c = L₁ - L₂ := by
    rw [linPolyMap_sub]
    change linPolyEquiv F p c₁ - linPolyEquiv F p c₂ = L₁ - L₂
    simp [c₁, c₂]
  have hP_ne : linPoly F p c ≠ 0 := linPoly_ne_zero_of_ne_zero F p hc_ne
  have hcard_le : Fintype.card (LinearMap.ker (L₁ - L₂)) ≤ (linPoly F p c).natDegree := by
    let S : Finset (Ext4 F p) := Finset.univ.filter (fun x => x ∈ LinearMap.ker (L₁ - L₂))
    have hScard : Fintype.card (LinearMap.ker (L₁ - L₂)) = S.card := by
      simpa [S] using (Fintype.card_subtype (fun x => x ∈ LinearMap.ker (L₁ - L₂)))
    rw [hScard]
    have hsub : S ⊆ (linPoly F p c).roots.toFinset := fun x hx => by
      have hxker : x ∈ LinearMap.ker (L₁ - L₂) := (Finset.mem_filter.mp hx).2
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, eval_linPoly, hmap]
      exact LinearMap.mem_ker.mp hxker
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  have hdeg : (linPoly F p c).natDegree ≤ (Fintype.card F) ^ 2 :=
    natDegree_linPoly_le_sq F p hc3
  rw [card_eq_pow_finrank (F := F)] at hcard_le
  exact (Nat.pow_le_pow_iff_right (Fintype.one_lt_card (α := F))).mp (hcard_le.trans hdeg)

/-- The graph `{(x, L x) | x ∈ K}` of `L : K →ₗ[F] K` as a 4-dimensional submodule of `K × K`. -/
noncomputable def graphSub (L : Ext4 F p →ₗ[F] Ext4 F p) :
    Submodule F (Ext4 F p × Ext4 F p) :=
  LinearMap.range ((LinearMap.id : Ext4 F p →ₗ[F] Ext4 F p).prod L)

omit [DecidableEq F] in
lemma mem_graphSub (L : Ext4 F p →ₗ[F] Ext4 F p) (z : Ext4 F p × Ext4 F p) :
    z ∈ graphSub F p L ↔ z.2 = L z.1 := by
  constructor
  · rintro ⟨x, hx⟩
    have hx1 : x = z.1 := congrArg Prod.fst hx
    have hx2 : L x = z.2 := congrArg Prod.snd hx
    rw [← hx2, hx1]
  · intro hz
    refine ⟨z.1, ?_⟩
    exact Prod.ext rfl hz.symm

/-- Linear equivalence `K ≃ₗ[F] graphSub F p L` given by `x ↦ (x, L x)`. -/
noncomputable def graphEquiv (L : Ext4 F p →ₗ[F] Ext4 F p) :
    Ext4 F p ≃ₗ[F] graphSub F p L :=
  LinearEquiv.ofInjective ((LinearMap.id : Ext4 F p →ₗ[F] Ext4 F p).prod L) fun _x _y h =>
    congrArg Prod.fst h

omit [DecidableEq F] in
lemma finrank_graphSub (L : Ext4 F p →ₗ[F] Ext4 F p) :
    Module.finrank F (graphSub F p L) = 4 := by
  rw [← (graphEquiv F p L).finrank_eq, finrank_ext4]

omit [DecidableEq F] in
lemma graphSub_injective : Function.Injective (graphSub F p) := by
  intro L₁ L₂ h
  ext x
  have hx : (x, L₁ x) ∈ graphSub F p L₂ := by
    rw [← h, mem_graphSub]
  exact (mem_graphSub F p L₂ (x, L₁ x)).mp hx

/-- Linear equivalence between `ker (L₁ - L₂)` and `graphSub L₁ ⊓ graphSub L₂`. -/
noncomputable def kerEquivInfGraphSub (L₁ L₂ : Ext4 F p →ₗ[F] Ext4 F p) :
    LinearMap.ker (L₁ - L₂) ≃ₗ[F] (graphSub F p L₁ ⊓ graphSub F p L₂ : Submodule F (Ext4 F p × Ext4 F p)) where
  toFun x :=
    ⟨(x.1, L₁ x.1),
      ⟨(mem_graphSub F p L₁ _).mpr rfl,
       (mem_graphSub F p L₂ _).mpr (sub_eq_zero.mp (LinearMap.mem_ker.mp x.2))⟩⟩
  map_add' x y := by ext <;> simp
  map_smul' a x := by ext <;> simp
  invFun z :=
    ⟨z.1.1, by
      rw [LinearMap.mem_ker, LinearMap.sub_apply]
      have h1 : z.1.2 = L₁ z.1.1 := (mem_graphSub F p L₁ z.1).mp z.2.1
      have h2 : z.1.2 = L₂ z.1.1 := (mem_graphSub F p L₂ z.1).mp z.2.2
      exact sub_eq_zero.mpr (h1.symm.trans h2)⟩
  left_inv x := by ext; rfl
  right_inv z := by
    ext
    · rfl
    · exact ((mem_graphSub F p L₁ z.1).mp z.2.1).symm

omit [DecidableEq F] in
lemma finrank_inf_graphSub_eq (L₁ L₂ : Ext4 F p →ₗ[F] Ext4 F p) :
    Module.finrank F (graphSub F p L₁ ⊓ graphSub F p L₂ : Submodule F (Ext4 F p × Ext4 F p)) =
      Module.finrank F (LinearMap.ker (L₁ - L₂)) :=
  (kerEquivInfGraphSub F p L₁ L₂).symm.finrank_eq

omit [DecidableEq F] in
/-- Distinct endomorphisms have graph intersection of dimension at most `3`. -/
theorem finrank_inf_graphSub_le_three {L₁ L₂ : Ext4 F p →ₗ[F] Ext4 F p} (hne : L₁ ≠ L₂) :
    Module.finrank F (graphSub F p L₁ ⊓ graphSub F p L₂ : Submodule F (Ext4 F p × Ext4 F p)) ≤ 3 := by
  have hlt : (graphSub F p L₁ ⊓ graphSub F p L₂ : Submodule F (Ext4 F p × Ext4 F p)) < graphSub F p L₁ := by
    refine lt_of_le_of_ne inf_le_left fun heq => hne ?_
    have hle : graphSub F p L₁ ≤ graphSub F p L₂ := heq ▸ inf_le_right
    have heq4 : graphSub F p L₁ = graphSub F p L₂ :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_graphSub, finrank_graphSub])
    exact graphSub_injective F p heq4
  have hdim : Module.finrank F (graphSub F p L₁ ⊓ graphSub F p L₂ : Submodule F (Ext4 F p × Ext4 F p)) <
      Module.finrank F (graphSub F p L₁) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_graphSub] at hdim
  omega

omit [DecidableEq F] in
/-- Distinct endomorphisms in the same Gabidulin coset have graph intersection of dimension `≤ 2`. -/
theorem finrank_inf_graphSub_le_two {L₁ L₂ : Ext4 F p →ₗ[F] Ext4 F p}
    (hne : L₁ ≠ L₂) (hcos : cosetOf F p L₁ = cosetOf F p L₂) :
    Module.finrank F (graphSub F p L₁ ⊓ graphSub F p L₂ : Submodule F (Ext4 F p × Ext4 F p)) ≤ 2 := by
  rw [finrank_inf_graphSub_eq]
  exact finrank_ker_sub_le_two F p hne hcos

end QmTuran.MRD

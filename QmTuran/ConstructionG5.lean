module

public import QmTuran.Defs
public import QmTuran.UniversalRank5
public import QmTuran.MRDCode
public import QmTuran.GrassmannCount
public import QmTuran.ExactPolyBound
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# The Gabidulin MRD-Coalescence Matroid `G_{5, 8, q}`

Given a finite field `F` of characteristic `p` and cardinality `q = Fintype.card F ≥ 16`,
we set `Ambient F p := Ext4 F p × Ext4 F p` (`dim_F = 8`) and define the rank-5 matroid
`G5 F p : FinMatroid (Ground F p)` on the disjoint union of all `1`-dimensional subspaces
of `Ambient F p` and all elements of `Ext4 F p`.

Coalescing each Gabidulin MRD hyperplane `graphSub L` with its top linearized coefficient
`cosetOf L` yields `q^16` coalesced rank-4 flats while preserving simplicity, Tutte
3-connectivity, and exact flag `f`-vector counts matching `QmTuran.ExactPoly`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace QmTuran.G5

open QmTuran.MRD QmTuran.Grassmann QmTuran.ExactPoly

/-! ### 1. Binomial Helpers (`24 * C(m, k)`) -/

private lemma two_mul_choose_two (m : ℕ) : 2 * Nat.choose m 2 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases m with
    | zero => simp
    | succ m =>
      change 2 * (m + 1) + (m + 1) * m = (m + 1 + 1) * (m + 1)
      ring

private lemma six_mul_choose_three (m : ℕ) :
    6 * Nat.choose m 3 = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, mul_add,
      show 6 * Nat.choose m 2 = 3 * (2 * Nat.choose m 2) by ring, two_mul_choose_two, ih]
    rcases m with _ | _ | m
    · simp
    · simp
    · change 3 * ((m + 2) * (m + 1)) + (m + 2) * (m + 1) * m = (m + 2 + 1) * (m + 2) * (m + 1)
      ring

private lemma twentyfour_mul_choose_four (m : ℕ) :
    24 * Nat.choose m 4 = m * (m - 1) * (m - 2) * (m - 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, mul_add,
      show 24 * Nat.choose m 3 = 4 * (6 * Nat.choose m 3) by ring, six_mul_choose_three, ih]
    rcases m with _ | _ | _ | m
    · simp
    · simp
    · simp
    · change 4 * ((m + 3) * (m + 2) * (m + 1)) + (m + 3) * (m + 2) * (m + 1) * m =
        (m + 3 + 1) * (m + 3) * (m + 2) * (m + 1)
      ring

private lemma c2_int (m : ℕ) (hm : 1 ≤ m) :
    (24 : ℤ) * (Nat.choose m 2 : ℤ) = 12 * (m : ℤ) * ((m : ℤ) - 1) := by
  have h := congrArg (Nat.cast (R := ℤ)) (two_mul_choose_two m)
  push_cast at h
  rw [Nat.cast_sub hm, Nat.cast_one] at h
  linarith

private lemma c3_int (m : ℕ) (hm : 2 ≤ m) :
    (24 : ℤ) * (Nat.choose m 3 : ℤ) = 4 * (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
  have h := congrArg (Nat.cast (R := ℤ)) (six_mul_choose_three m)
  push_cast at h
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub hm, Nat.cast_one, Nat.cast_ofNat] at h
  linarith

private lemma c4_int (m : ℕ) (hm : 3 ≤ m) :
    (24 : ℤ) * (Nat.choose m 4 : ℤ) =
      (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) * ((m : ℤ) - 3) := by
  have h := congrArg (Nat.cast (R := ℤ)) (twentyfour_mul_choose_four m)
  push_cast at h
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m),
    Nat.cast_sub hm, Nat.cast_one, Nat.cast_ofNat] at h
  exact h

/-! ### 2. Ambient Space, Ground Set, and Projections -/

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- Ambient 8-dimensional `F`-vector space `K × K`. -/
abbrev Ambient := Ext4 F p × Ext4 F p

omit [DecidableEq F] in
lemma finrank_ambient : Module.finrank F (Ambient F p) = 8 := by
  rw [Module.finrank_prod, finrank_ext4]

/-- 1-dimensional subspaces of `Ambient F p`. -/
abbrev Line := {W : Submodule F (Ambient F p) // Module.finrank F W = 1}

/-- Ground set `PG(7, q) ⊔ K` of `G_{5, 8, q}`. -/
abbrev Ground := Sum (Line F p) (Ext4 F p)

noncomputable instance instFintypeLine : Fintype (Line F p) :=
  Subtype.fintype (fun W : Submodule F (Ambient F p) => Module.finrank F W = 1)

noncomputable instance instDecidableEqGround : DecidableEq (Ground F p) :=
  Classical.decEq _

noncomputable instance instFintypeGround : Fintype (Ground F p) :=
  instFintypeSum (Line F p) (Ext4 F p)

/-- Projective lines contained in a subset `A ⊆ Ground`. -/
noncomputable def projPts (A : Finset (Ground F p)) : Finset (Line F p) :=
  Finset.univ.filter (fun L => Sum.inl L ∈ A)

/-- Affine points in `K` contained in a subset `A ⊆ Ground`. -/
noncomputable def extPts (A : Finset (Ground F p)) : Finset (Ext4 F p) :=
  Finset.univ.filter (fun α => Sum.inr α ∈ A)

/-- Projective `F`-subspace spanned by `projPts A`. -/
noncomputable def projSpan (A : Finset (Ground F p)) : Submodule F (Ambient F p) :=
  ⨆ L ∈ projPts F p A, L.1

private lemma le_biSup_lines {S : Finset (Line F p)} {L : Line F p} (hL : L ∈ S) :
    L.1 ≤ (⨆ x ∈ S, x.1 : Submodule F (Ambient F p)) :=
  le_iSup_of_le L (le_iSup_of_le hL le_rfl)

@[simp] lemma mem_projPts {A : Finset (Ground F p)} {L : Line F p} :
    L ∈ projPts F p A ↔ Sum.inl L ∈ A := by
  simp [projPts]

private lemma le_projSpan_of_mem {A : Finset (Ground F p)} {L : Line F p} (hL : Sum.inl L ∈ A) :
    L.1 ≤ projSpan F p A :=
  le_biSup_lines F p ((mem_projPts F p).mpr hL)

@[simp] lemma mem_extPts {A : Finset (Ground F p)} {α : Ext4 F p} :
    α ∈ extPts F p A ↔ Sum.inr α ∈ A := by
  simp [extPts]

lemma projPts_empty : projPts F p ∅ = ∅ := by ext L; simp
lemma extPts_empty : extPts F p ∅ = ∅ := by ext α; simp

lemma projPts_univ : projPts F p Finset.univ = Finset.univ := by ext L; simp
lemma extPts_univ : extPts F p Finset.univ = Finset.univ := by ext α; simp

lemma projPts_mono {A B : Finset (Ground F p)} (h : A ⊆ B) :
    projPts F p A ⊆ projPts F p B := fun _L hL =>
  (mem_projPts F p).mpr (h ((mem_projPts F p).mp hL))

lemma extPts_mono {A B : Finset (Ground F p)} (h : A ⊆ B) :
    extPts F p A ⊆ extPts F p B := fun _α hα =>
  (mem_extPts F p).mpr (h ((mem_extPts F p).mp hα))

lemma projPts_union (A B : Finset (Ground F p)) :
    projPts F p (A ∪ B) = projPts F p A ∪ projPts F p B := by
  ext L; simp [Finset.mem_union]

lemma projPts_inter (A B : Finset (Ground F p)) :
    projPts F p (A ∩ B) = projPts F p A ∩ projPts F p B := by
  ext L; simp [Finset.mem_inter]

lemma extPts_union (A B : Finset (Ground F p)) :
    extPts F p (A ∪ B) = extPts F p A ∪ extPts F p B := by
  ext α; simp [Finset.mem_union]

lemma extPts_inter (A B : Finset (Ground F p)) :
    extPts F p (A ∩ B) = extPts F p A ∩ extPts F p B := by
  ext α; simp [Finset.mem_inter]

lemma card_ground_eq (A : Finset (Ground F p)) :
    A.card = (projPts F p A).card + (extPts F p A).card := by
  have hsplit : A = (projPts F p A).image Sum.inl ∪ (extPts F p A).image Sum.inr := by
    ext x
    cases x <;> simp [Finset.mem_union, Finset.mem_image]
  have hdisj : Disjoint ((projPts F p A).image Sum.inl) ((extPts F p A).image Sum.inr) := by
    rw [Finset.disjoint_left]
    simp
  calc A.card = ((projPts F p A).image Sum.inl ∪ (extPts F p A).image Sum.inr).card :=
        congrArg Finset.card hsplit
    _ = (projPts F p A).card + (extPts F p A).card := by
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]

lemma projSpan_empty : projSpan F p ∅ = ⊥ := by
  unfold projSpan
  rw [projPts_empty]
  simp

lemma projSpan_mono {A B : Finset (Ground F p)} (h : A ⊆ B) :
    projSpan F p A ≤ projSpan F p B :=
  iSup₂_le fun L hL => le_projSpan_of_mem F p (h ((mem_projPts F p).mp hL))

lemma projSpan_union (A B : Finset (Ground F p)) :
    projSpan F p (A ∪ B) = projSpan F p A ⊔ projSpan F p B := by
  apply le_antisymm
  · refine iSup₂_le fun L hL => ?_
    rw [mem_projPts, Finset.mem_union] at hL
    rcases hL with hA | hB
    · exact le_sup_of_le_left (le_projSpan_of_mem F p hA)
    · exact le_sup_of_le_right (le_projSpan_of_mem F p hB)
  · exact sup_le (projSpan_mono F p Finset.subset_union_left)
      (projSpan_mono F p Finset.subset_union_right)

lemma projSpan_inter_le (A B : Finset (Ground F p)) :
    projSpan F p (A ∩ B) ≤ projSpan F p A ⊓ projSpan F p B :=
  le_inf (projSpan_mono F p Finset.inter_subset_left)
    (projSpan_mono F p Finset.inter_subset_right)

private lemma finrank_iSup_lines_le (S : Finset (Line F p)) :
    Module.finrank F (⨆ L ∈ S, L.1 : Submodule F (Ambient F p)) ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert L S hLS ih =>
    have heq : (⨆ x ∈ insert L S, x.1 : Submodule F (Ambient F p)) =
        L.1 ⊔ (⨆ x ∈ S, x.1 : Submodule F (Ambient F p)) := by
      apply le_antisymm
      · refine iSup₂_le fun x hx => ?_
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hxS
        · exact le_sup_left
        · exact le_sup_of_le_right (le_biSup_lines F p hxS)
      · refine sup_le (le_biSup_lines F p (Finset.mem_insert_self L S))
          (iSup₂_le fun x hx => le_biSup_lines F p (Finset.mem_insert_of_mem hx))
    rw [heq, Finset.card_insert_of_notMem hLS]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq L.1 (⨆ x ∈ S, x.1 : Submodule F (Ambient F p))
    have hL1 : Module.finrank F L.1 = 1 := L.2
    omega

lemma finrank_projSpan_le_card (A : Finset (Ground F p)) :
    Module.finrank F (projSpan F p A) ≤ (projPts F p A).card :=
  finrank_iSup_lines_le F p (projPts F p A)

lemma iSup_lines_le_eq (W : Submodule F (Ambient F p)) :
    (⨆ L ∈ Finset.univ.filter (fun L : Line F p => L.1 ≤ W), L.1) = W := by
  apply le_antisymm
  · refine iSup₂_le fun L hL => ?_
    exact (Finset.mem_filter.mp hL).2
  · intro w hw
    by_cases hw0 : w = 0
    · subst hw0; exact Submodule.zero_mem _
    · let L : Line F p := ⟨F ∙ w, finrank_span_singleton hw0⟩
      have hLW : L ∈ Finset.univ.filter (fun L : Line F p => L.1 ≤ W) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)⟩
      exact (le_biSup_lines F p hLW) (Submodule.subset_span (Set.mem_singleton w))

/-! ### 3. Ambient Truncated Rank `rk0`, Coalescence, and `G5 : FinMatroid (Ground F p)` -/

/-- Unbounded rank sum `dim_F(projSpan A) + |extPts A|`. -/
noncomputable def uRank (A : Finset (Ground F p)) : ℕ :=
  Module.finrank F (projSpan F p A) + (extPts F p A).card

lemma uRank_le_card (A : Finset (Ground F p)) : uRank F p A ≤ A.card := by
  rw [uRank, card_ground_eq F p A]
  exact Nat.add_le_add_right (finrank_projSpan_le_card F p A) _

lemma uRank_mono {A B : Finset (Ground F p)} (h : A ⊆ B) : uRank F p A ≤ uRank F p B :=
  Nat.add_le_add
    (Submodule.finrank_mono (projSpan_mono F p h))
    (Finset.card_le_card (extPts_mono F p h))

lemma uRank_submod (A B : Finset (Ground F p)) :
    uRank F p (A ∪ B) + uRank F p (A ∩ B) ≤ uRank F p A + uRank F p B := by
  unfold uRank
  have h1 : Module.finrank F (projSpan F p (A ∪ B)) + Module.finrank F (projSpan F p (A ∩ B)) ≤
      Module.finrank F (projSpan F p A) + Module.finrank F (projSpan F p B) := by
    rw [projSpan_union, ← Submodule.finrank_sup_add_finrank_inf_eq (projSpan F p A) (projSpan F p B)]
    exact Nat.add_le_add_left (Submodule.finrank_mono (projSpan_inter_le F p A B)) _
  have h2 : (extPts F p (A ∪ B)).card + (extPts F p (A ∩ B)).card =
      (extPts F p A).card + (extPts F p B).card := by
    rw [extPts_union, extPts_inter, Finset.card_union_add_card_inter]
  omega

/-- Truncated ambient matroid rank `min 5 (uRank A)`. -/
noncomputable def rk0 (A : Finset (Ground F p)) : ℕ :=
  min 5 (uRank F p A)

lemma rk0_le_five (A : Finset (Ground F p)) : rk0 F p A ≤ 5 := min_le_left _ _

lemma rk0_le_card (A : Finset (Ground F p)) : rk0 F p A ≤ A.card :=
  (min_le_right _ _).trans (uRank_le_card F p A)

lemma rk0_mono {A B : Finset (Ground F p)} (h : A ⊆ B) : rk0 F p A ≤ rk0 F p B :=
  min_le_min_left 5 (uRank_mono F p h)

lemma rk0_submod (A B : Finset (Ground F p)) :
    rk0 F p (A ∪ B) + rk0 F p (A ∩ B) ≤ rk0 F p A + rk0 F p B := by
  have hm := uRank_submod F p A B
  have ha := uRank_mono F p (Finset.inter_subset_left : A ∩ B ⊆ A)
  have hb := uRank_mono F p (Finset.inter_subset_right : A ∩ B ⊆ B)
  unfold rk0
  omega

/-- Subset `A` is supported on the coalesced hyperplane `(graphSub L, cosetOf L)`. -/
def IsSpanningGraph (L : Ext4 F p →ₗ[F] Ext4 F p) (A : Finset (Ground F p)) : Prop :=
  projSpan F p A ≤ graphSub F p L ∧ extPts F p A ⊆ {cosetOf F p L}

lemma isSpanningGraph_mono {L : Ext4 F p →ₗ[F] Ext4 F p} {A B : Finset (Ground F p)}
    (hAB : A ⊆ B) (hB : IsSpanningGraph F p L B) : IsSpanningGraph F p L A :=
  ⟨(projSpan_mono F p hAB).trans hB.1, (extPts_mono F p hAB).trans hB.2⟩

lemma isSpanningGraph_union {L : Ext4 F p →ₗ[F] Ext4 F p} {A B : Finset (Ground F p)}
    (hA : IsSpanningGraph F p L A) (hB : IsSpanningGraph F p L B) :
    IsSpanningGraph F p L (A ∪ B) := by
  refine ⟨?_, ?_⟩
  · rw [projSpan_union]
    exact sup_le hA.1 hB.1
  · rw [extPts_union]
    exact Finset.union_subset hA.2 hB.2

/-- A subset is coalesced iff `rk0 A = 5` and it is contained in `H_L` for some `L`. -/
def IsCoalesced (A : Finset (Ground F p)) : Prop :=
  rk0 F p A = 5 ∧ ∃ L : Ext4 F p →ₗ[F] Ext4 F p, IsSpanningGraph F p L A

/-- Exact rank function of `G_{5, 8, q}`. -/
noncomputable def rkG5 (A : Finset (Ground F p)) : ℕ :=
  if IsCoalesced F p A then 4 else rk0 F p A

lemma rkG5_le_rk0 (A : Finset (Ground F p)) : rkG5 F p A ≤ rk0 F p A := by
  unfold rkG5
  split_ifs with hc
  · rw [hc.1]; decide
  · exact le_rfl

lemma rkG5_le_five (A : Finset (Ground F p)) : rkG5 F p A ≤ 5 :=
  (rkG5_le_rk0 F p A).trans (rk0_le_five F p A)

lemma rkG5_le_card (A : Finset (Ground F p)) : rkG5 F p A ≤ A.card :=
  (rkG5_le_rk0 F p A).trans (rk0_le_card F p A)

lemma rkG5_mono {A B : Finset (Ground F p)} (h : A ⊆ B) : rkG5 F p A ≤ rkG5 F p B := by
  have hr0 := rk0_mono F p h
  unfold rkG5
  split_ifs with hA hB hB
  · exact le_rfl
  · rw [hA.1] at hr0
    have hB5 := rk0_le_five F p B
    omega
  · rcases hB with ⟨hr0B, L, hLB⟩
    have hLA := isSpanningGraph_mono F p h hLB
    have hne : rk0 F p A ≠ 5 := fun h5 => hA ⟨h5, L, hLA⟩
    omega
  · exact hr0

private lemma rk0_inter_le_three_of_ne {A B : Finset (Ground F p)}
    {L₁ L₂ : Ext4 F p →ₗ[F] Ext4 F p} (hne : L₁ ≠ L₂)
    (h1 : IsSpanningGraph F p L₁ A) (h2 : IsSpanningGraph F p L₂ B) :
    rk0 F p (A ∩ B) ≤ 3 := by
  have hproj : projSpan F p (A ∩ B) ≤ graphSub F p L₁ ⊓ graphSub F p L₂ :=
    (projSpan_inter_le F p A B).trans (inf_le_inf h1.1 h2.1)
  have hdim_le : Module.finrank F (projSpan F p (A ∩ B)) ≤
      Module.finrank F (graphSub F p L₁ ⊓ graphSub F p L₂ : Submodule F (Ext4 F p × Ext4 F p)) :=
    Submodule.finrank_mono hproj
  have hext : extPts F p (A ∩ B) ⊆ {cosetOf F p L₁} ∩ {cosetOf F p L₂} := by
    rw [extPts_inter]
    exact Finset.inter_subset_inter h1.2 h2.2
  refine (min_le_right 5 _).trans ?_
  by_cases hcos : cosetOf F p L₁ = cosetOf F p L₂
  · have h2d := finrank_inf_graphSub_le_two F p hne hcos
    have he1 : (extPts F p (A ∩ B)).card ≤ 1 := by
      have : extPts F p (A ∩ B) ⊆ {cosetOf F p L₁} :=
        hext.trans Finset.inter_subset_left
      exact (Finset.card_le_card this).trans (by simp)
    unfold uRank
    omega
  · have h3d := finrank_inf_graphSub_le_three F p hne
    have he0 : (extPts F p (A ∩ B)).card = 0 := by
      have hdisj : ({cosetOf F p L₁} : Finset (Ext4 F p)) ∩ {cosetOf F p L₂} = ∅ := by
        ext α
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hα⟩
        exact hcos hα
      rw [hdisj, Finset.subset_empty] at hext
      simp [hext]
    unfold uRank
    omega

private lemma rkG5_submod_coalesced_left {A B : Finset (Ground F p)}
    (hA : IsCoalesced F p A) (hB : ¬ IsCoalesced F p B) :
    rkG5 F p (A ∪ B) + rkG5 F p (A ∩ B) ≤ rkG5 F p A + rkG5 F p B := by
  have hAeq : rkG5 F p A = 4 := by simp [rkG5, hA]
  have hBeq : rkG5 F p B = rk0 F p B := by simp [rkG5, hB]
  rw [hAeq, hBeq]
  by_cases hU : IsCoalesced F p (A ∪ B)
  · have hUeq : rkG5 F p (A ∪ B) = 4 := by simp [rkG5, hU]
    have hI : rkG5 F p (A ∩ B) ≤ rk0 F p B :=
      (rkG5_le_rk0 F p (A ∩ B)).trans (rk0_mono F p Finset.inter_subset_right)
    omega
  · have hU5 : rkG5 F p (A ∪ B) = 5 := by
      have hr0U : rk0 F p (A ∪ B) = 5 := by
        have h1 := rk0_mono F p (Finset.subset_union_left : A ⊆ A ∪ B)
        have h2 := rk0_le_five F p (A ∪ B)
        rw [hA.1] at h1
        omega
      simp [rkG5, hU, hr0U]
    rw [hU5]
    by_cases huB : 5 ≤ uRank F p B
    · have hrB : rk0 F p B = 5 := by unfold rk0; omega
      have hI : rkG5 F p (A ∩ B) ≤ 4 := by
        have := rkG5_mono F p (Finset.inter_subset_left : A ∩ B ⊆ A)
        omega
      omega
    · have hrB : rk0 F p B = uRank F p B := by unfold rk0; omega
      rcases hA with ⟨hA1, L, hLA⟩
      have hnLB : ¬ IsSpanningGraph F p L B := fun hLB => by
        apply hU
        have hr0U : rk0 F p (A ∪ B) = 5 := by
          have h1 := rk0_mono F p (Finset.subset_union_left : A ⊆ A ∪ B)
          have h2 := rk0_le_five F p (A ∪ B)
          rw [hA1] at h1
          omega
        exact ⟨hr0U, L, isSpanningGraph_union F p hLA hLB⟩
      have hI_lt : uRank F p (A ∩ B) < uRank F p B := by
        have hIA : IsSpanningGraph F p L (A ∩ B) :=
          isSpanningGraph_mono F p Finset.inter_subset_left hLA
        rw [IsSpanningGraph, not_and] at hnLB
        by_cases hprojB : projSpan F p B ≤ graphSub F p L
        · have hextB := hnLB hprojB
          have hsub : extPts F p (A ∩ B) ⊂ extPts F p B := by
            rw [Finset.ssubset_iff_of_subset (extPts_mono F p Finset.inter_subset_right)]
            rw [Finset.not_subset] at hextB
            rcases hextB with ⟨β, hβB, hβL⟩
            exact ⟨β, hβB, fun hβI => hβL (hIA.2 hβI)⟩
          have hdim : Module.finrank F (projSpan F p (A ∩ B)) ≤ Module.finrank F (projSpan F p B) :=
            Submodule.finrank_mono (projSpan_mono F p Finset.inter_subset_right)
          have hcard := Finset.card_lt_card hsub
          unfold uRank
          omega
        · have hsub : projSpan F p (A ∩ B) < projSpan F p B := by
            refine lt_of_le_of_ne (projSpan_mono F p Finset.inter_subset_right) fun heq => hprojB ?_
            rw [← heq]
            exact hIA.1
          have hdim := Submodule.finrank_lt_finrank_of_lt hsub
          have hcard : (extPts F p (A ∩ B)).card ≤ (extPts F p B).card :=
            Finset.card_le_card (extPts_mono F p Finset.inter_subset_right)
          unfold uRank
          omega
      have hI : rkG5 F p (A ∩ B) ≤ uRank F p (A ∩ B) :=
        (rkG5_le_rk0 F p (A ∩ B)).trans (min_le_right _ _)
      omega

lemma rkG5_submod (A B : Finset (Ground F p)) :
    rkG5 F p (A ∪ B) + rkG5 F p (A ∩ B) ≤ rkG5 F p A + rkG5 F p B := by
  by_cases hA : IsCoalesced F p A <;> by_cases hB : IsCoalesced F p B
  · have hAeq : rkG5 F p A = 4 := by simp [rkG5, hA]
    have hBeq : rkG5 F p B = 4 := by simp [rkG5, hB]
    rw [hAeq, hBeq]
    rcases hA with ⟨hr0A, L₁, hL₁⟩
    rcases hB with ⟨hr0B, L₂, hL₂⟩
    by_cases hL : L₁ = L₂
    · subst hL
      have hU : IsCoalesced F p (A ∪ B) := by
        have hr0U : rk0 F p (A ∪ B) = 5 := by
          have h1 := rk0_mono F p (Finset.subset_union_left : A ⊆ A ∪ B)
          have h2 := rk0_le_five F p (A ∪ B)
          omega
        exact ⟨hr0U, L₁, isSpanningGraph_union F p hL₁ hL₂⟩
      have hUeq : rkG5 F p (A ∪ B) = 4 := by simp [rkG5, hU]
      have hI : rkG5 F p (A ∩ B) ≤ 4 := by
        have := rkG5_mono F p (Finset.inter_subset_left : A ∩ B ⊆ A)
        omega
      omega
    · have hU := rkG5_le_five F p (A ∪ B)
      have hI : rkG5 F p (A ∩ B) ≤ 3 :=
        (rkG5_le_rk0 F p (A ∩ B)).trans (rk0_inter_le_three_of_ne F p hL hL₁ hL₂)
      omega
  · exact rkG5_submod_coalesced_left F p hA hB
  · rw [Finset.union_comm A B, Finset.inter_comm A B, add_comm (rkG5 F p A)]
    exact rkG5_submod_coalesced_left F p hB hA
  · have hAeq : rkG5 F p A = rk0 F p A := by simp [rkG5, hA]
    have hBeq : rkG5 F p B = rk0 F p B := by simp [rkG5, hB]
    rw [hAeq, hBeq]
    exact ((Nat.add_le_add (rkG5_le_rk0 F p (A ∪ B)) (rkG5_le_rk0 F p (A ∩ B)))).trans
      (rk0_submod F p A B)

/-- The Gabidulin MRD-coalescence matroid `G_{5, 8, q}`. -/
noncomputable def G5 : FinMatroid (Ground F p) where
  rk := rkG5 F p
  rk_le_card := rkG5_le_card F p
  rk_mono := fun _A _B h => rkG5_mono F p h
  rk_submod := rkG5_submod F p

/-! ### 4. Simplicity, Rank 5, and Tutte 3-Connectivity -/

private lemma finrank_iSup_lines_eq_of_card_le_two {S : Finset (Line F p)} (hS : S.card ≤ 2) :
    Module.finrank F (⨆ L ∈ S, L.1 : Submodule F (Ambient F p)) = S.card := by
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0]
    simp
  · obtain ⟨L, rfl⟩ := Finset.card_eq_one.mp h1
    have heq1 : (⨆ x ∈ ({L} : Finset (Line F p)), x.1 : Submodule F (Ambient F p)) = L.1 := by
      apply le_antisymm
      · refine iSup₂_le fun x hx => ?_
        rw [Finset.mem_singleton] at hx
        subst hx
        exact le_rfl
      · exact le_biSup_lines F p (Finset.mem_singleton_self L)
    rw [heq1, L.2, Finset.card_singleton]
  · obtain ⟨L₁, L₂, hne, rfl⟩ := Finset.card_eq_two.mp h2
    have heq : (⨆ x ∈ ({L₁, L₂} : Finset (Line F p)), x.1 : Submodule F (Ambient F p)) = L₁.1 ⊔ L₂.1 := by
      apply le_antisymm
      · refine iSup₂_le fun x hx => ?_
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact le_sup_left
        · exact le_sup_right
      · exact sup_le (le_biSup_lines F p (Finset.mem_insert_self L₁ _))
          (le_biSup_lines F p (Finset.mem_insert_of_mem (Finset.mem_singleton_self L₂)))
    have hinf : (L₁.1 ⊓ L₂.1 : Submodule F (Ambient F p)) = ⊥ := by
      by_contra hbot
      have hex : ∃ w ∈ (L₁.1 ⊓ L₂.1 : Submodule F (Ambient F p)), w ≠ 0 := by
        by_contra h
        apply hbot
        exact eq_bot_iff.mpr fun x hx => by simp; by_contra hx0; exact h ⟨x, hx, hx0⟩
      obtain ⟨w, hw, hw0⟩ := hex
      have hpos : 1 ≤ Module.finrank F (L₁.1 ⊓ L₂.1 : Submodule F (Ambient F p)) :=
        (finrank_span_singleton (K := F) hw0).symm.le.trans
          (Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)))
      have hle1 : Module.finrank F (L₁.1 ⊓ L₂.1 : Submodule F (Ambient F p)) ≤ 1 := by
        simpa [L₁.2] using Submodule.finrank_mono (inf_le_left (a := L₁.1) (b := L₂.1))
      have heq1 : L₁.1 ⊓ L₂.1 = L₁.1 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [L₁.2]; omega)
      have heq2 : L₁.1 ⊓ L₂.1 = L₂.1 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [L₂.2]; omega)
      exact hne (Subtype.ext (heq1.symm.trans heq2))
    rw [heq, Finset.card_pair hne]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq L₁.1 L₂.1
    rw [hinf, finrank_bot, add_zero, L₁.2, L₂.2] at hadd
    exact hadd

lemma G5_isSimple : (G5 F p).IsSimple := by
  intro A hA
  change rkG5 F p A = A.card
  have hp2 : (projPts F p A).card ≤ 2 := by
    rw [card_ground_eq F p A] at hA
    omega
  have hu : uRank F p A = A.card := by
    rw [uRank, projSpan, finrank_iSup_lines_eq_of_card_le_two F p hp2, ← card_ground_eq F p A]
  have hr0 : rk0 F p A = A.card := by
    rw [rk0, hu]
    exact min_eq_right (by omega)
  have hnc : ¬ IsCoalesced F p A := fun hc => by
    rw [hc.1] at hr0
    omega
  simp [rkG5, hnc, hr0]

lemma card_extPts_univ :
    (extPts F p Finset.univ).card = (Fintype.card F) ^ 4 := by
  rw [extPts_univ, Finset.card_univ, card_ext4 F p]

lemma G5_rank_eq_five (hq : 16 ≤ Fintype.card F) : (G5 F p).rank = 5 := by
  change rkG5 F p Finset.univ = 5
  have hcard : 16 ≤ (extPts F p Finset.univ).card := by
    rw [card_extPts_univ F p]
    have h1 : 16 ^ 4 ≤ (Fintype.card F) ^ 4 := Nat.pow_le_pow_left hq 4
    omega
  have hr0 : rk0 F p Finset.univ = 5 := by
    unfold rk0 uRank
    omega
  have hnc : ¬ IsCoalesced F p Finset.univ := fun ⟨_, L, hL⟩ => by
    have h1 := (Finset.card_le_card hL.2).trans (by simp : ({cosetOf F p L} : Finset _).card ≤ 1)
    omega
  simp [rkG5, hnc, hr0]

lemma G5_isThreeConnected (hq : 16 ≤ Fintype.card F) : (G5 F p).IsThreeConnected := by
  have hrank : (G5 F p).rank = 5 := G5_rank_eq_five F p hq
  have htot : 16 ≤ (extPts F p Finset.univ).card := by
    rw [card_extPts_univ F p]
    exact le_trans (by decide : 16 ≤ 16 ^ 4) (Nat.pow_le_pow_left hq 4)
  have hcov : ∀ A : Finset (Ground F p),
      16 ≤ (extPts F p A).card + (extPts F p Aᶜ).card := fun A => by
    have hu : extPts F p Finset.univ = extPts F p A ∪ extPts F p Aᶜ := by
      rw [← extPts_union, Finset.union_compl]
    have hle := Finset.card_union_le (extPts F p A) (extPts F p Aᶜ)
    rw [← hu] at hle
    omega
  have hge_one : ∀ X : Finset (Ground F p), 1 ≤ X.card → 1 ≤ rkG5 F p X := fun X hX => by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    have hs : rkG5 F p {x} = 1 := (G5_isSimple F p) {x} (by simp)
    exact hs ▸ rkG5_mono F p (Finset.singleton_subset_iff.mpr hx)
  have hge_two : ∀ X : Finset (Ground F p), 2 ≤ X.card → 2 ≤ rkG5 F p X := fun X hX => by
    obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
    have hs : (G5 F p).rk {x, y} = 2 := by
      simpa [Finset.card_pair hne] using (G5_isSimple F p) {x, y} (by simp [Finset.card_pair hne])
    change rkG5 F p {x, y} = 2 at hs
    exact hs ▸ rkG5_mono F p (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption)
  have hno_coal_gt1 : ∀ X : Finset (Ground F p), 2 ≤ (extPts F p X).card → rkG5 F p X = rk0 F p X :=
    fun X hX => by
      have hnc : ¬ IsCoalesced F p X := fun ⟨_, L, hL⟩ => by
        have := (Finset.card_le_card hL.2).trans (by simp : ({cosetOf F p L} : Finset _).card ≤ 1)
        omega
      simp [rkG5, hnc]
  have hsum_rk : ∀ A : Finset (Ground F p),
      rkG5 F p A ≤ 3 → rkG5 F p Aᶜ = 5 := fun A hA => by
    have hr0A : rk0 F p A ≤ 3 := by
      by_cases hca : IsCoalesced F p A
      · simp [rkG5, hca] at hA
      · simpa [rkG5, hca] using hA
    have huA : uRank F p A ≤ 3 := by unfold rk0 at hr0A; omega
    have heA : (extPts F p A).card ≤ 3 := by unfold uRank at huA; omega
    have heAc : 13 ≤ (extPts F p Aᶜ).card := by have := hcov A; omega
    rw [hno_coal_gt1 Aᶜ (by omega)]
    unfold rk0 uRank
    omega
  unfold FinMatroid.IsThreeConnected
  rw [hrank]
  constructor
  · intro A hA hAc
    change 5 + 1 ≤ rkG5 F p A + rkG5 F p Aᶜ
    have h1 := hge_one A hA
    have h2 := hge_one Aᶜ hAc
    by_cases hA3 : rkG5 F p A ≤ 3
    · rw [hsum_rk A hA3]; omega
    · by_cases hAc3 : rkG5 F p Aᶜ ≤ 3
      · have hAc_eq : rkG5 F p (Aᶜ)ᶜ = 5 := hsum_rk Aᶜ hAc3
        rw [compl_compl] at hAc_eq
        omega
      · omega
  · intro A hA hAc
    change 5 + 2 ≤ rkG5 F p A + rkG5 F p Aᶜ
    have h1 := hge_two A hA
    have h2 := hge_two Aᶜ hAc
    by_cases hA3 : rkG5 F p A ≤ 3
    · rw [hsum_rk A hA3]; omega
    · by_cases hAc3 : rkG5 F p Aᶜ ≤ 3
      · have hAc_eq : rkG5 F p (Aᶜ)ᶜ = 5 := hsum_rk Aᶜ hAc3
        rw [compl_compl] at hAc_eq
        omega
      · omega

/-! ### 5. Exact Lattice-of-Flats Characterization (`flatBox` and `coalescedFlat`) -/

/-- Canonical flat box `flatBox W B := {inl L | L ≤ W} ∪ {inr α | α ∈ B}`. -/
noncomputable def flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext4 F p)) :
    Finset (Ground F p) :=
  Finset.univ.filter (Sum.elim (fun L : Line F p => L.1 ≤ W) (fun α : Ext4 F p => α ∈ B))

@[simp] lemma mem_flatBox_inl {W : Submodule F (Ambient F p)} {B : Finset (Ext4 F p)}
    {L : Line F p} :
    Sum.inl L ∈ flatBox F p W B ↔ L.1 ≤ W := by
  simp [flatBox]

@[simp] lemma mem_flatBox_inr {W : Submodule F (Ambient F p)} {B : Finset (Ext4 F p)}
    {α : Ext4 F p} :
    Sum.inr α ∈ flatBox F p W B ↔ α ∈ B := by
  simp [flatBox]

lemma projPts_flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext4 F p)) :
    projPts F p (flatBox F p W B) = Finset.univ.filter (fun L : Line F p => L.1 ≤ W) := by
  ext L; simp

lemma extPts_flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext4 F p)) :
    extPts F p (flatBox F p W B) = B := by
  ext α; simp

lemma projSpan_flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext4 F p)) :
    projSpan F p (flatBox F p W B) = W := by
  unfold projSpan
  rw [projPts_flatBox, iSup_lines_le_eq]

lemma uRank_flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext4 F p)) :
    uRank F p (flatBox F p W B) = Module.finrank F W + B.card := by
  rw [uRank, projSpan_flatBox, extPts_flatBox]

lemma flatBox_inj {W₁ W₂ : Submodule F (Ambient F p)} {B₁ B₂ : Finset (Ext4 F p)} :
    flatBox F p W₁ B₁ = flatBox F p W₂ B₂ ↔ W₁ = W₂ ∧ B₁ = B₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg (projSpan F p) h
      simpa [projSpan_flatBox] using this
    · have := congrArg (extPts F p) h
      simpa [extPts_flatBox] using this
  · rintro ⟨rfl, rfl⟩; rfl

lemma flatBox_subset_iff {W₁ W₂ : Submodule F (Ambient F p)} {B₁ B₂ : Finset (Ext4 F p)} :
    flatBox F p W₁ B₁ ⊆ flatBox F p W₂ B₂ ↔ W₁ ≤ W₂ ∧ B₁ ⊆ B₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := projSpan_mono F p h
      simpa [projSpan_flatBox] using this
    · have := extPts_mono F p h
      simpa [extPts_flatBox] using this
  · rintro ⟨hW, hB⟩ x hx
    cases x with
    | inl L =>
      rw [mem_flatBox_inl] at hx ⊢
      exact hx.trans hW
    | inr α =>
      rw [mem_flatBox_inr] at hx ⊢
      exact hB hx

lemma subset_flatBox_self (A : Finset (Ground F p)) :
    A ⊆ flatBox F p (projSpan F p A) (extPts F p A) := by
  intro x hx
  cases x with
  | inl L =>
    rw [mem_flatBox_inl]
    exact le_projSpan_of_mem F p hx
  | inr α =>
    rw [mem_flatBox_inr]
    exact (mem_extPts F p).mpr hx

lemma flatBox_bot_empty : flatBox F p ⊥ ∅ = ∅ := by
  ext x
  cases x with
  | inl L =>
    have hL : ¬ L.1 ≤ ⊥ := fun h => by
      have := Submodule.finrank_mono h
      rw [finrank_bot, L.2] at this
      omega
    simp [hL]
  | inr α => simp

lemma rkG5_flatBox_of_le_four {W : Submodule F (Ambient F p)} {B : Finset (Ext4 F p)}
    (h : Module.finrank F W + B.card ≤ 4) :
    rkG5 F p (flatBox F p W B) = Module.finrank F W + B.card := by
  have hu : uRank F p (flatBox F p W B) = Module.finrank F W + B.card := uRank_flatBox F p W B
  have hr0 : rk0 F p (flatBox F p W B) = Module.finrank F W + B.card := by
    rw [rk0, hu]
    exact min_eq_right (by omega)
  have hnc : ¬ IsCoalesced F p (flatBox F p W B) := fun hc => by
    rw [hc.1] at hr0
    omega
  simp [rkG5, hnc, hr0]

private lemma insert_uRank_gt_of_notMem {W : Submodule F (Ambient F p)} {B : Finset (Ext4 F p)}
    {x : Ground F p} (hx : x ∉ flatBox F p W B) :
    uRank F p (insert x (flatBox F p W B)) = Module.finrank F W + B.card + 1 := by
  cases x with
  | inl L =>
    have hnot : ¬ L.1 ≤ W := by simpa using hx
    have hext : extPts F p (insert (Sum.inl L) (flatBox F p W B)) = B := by
      ext α; simp
    have hproj : projSpan F p (insert (Sum.inl L) (flatBox F p W B)) = L.1 ⊔ W := by
      have hsplit : insert (Sum.inl L) (flatBox F p W B) = {Sum.inl L} ∪ flatBox F p W B := rfl
      rw [hsplit, projSpan_union, projSpan_flatBox]
      congr 1
      have hsing : projPts F p ({Sum.inl L} : Finset (Ground F p)) = {L} := by
        ext M; simp
      unfold projSpan
      rw [hsing]
      apply le_antisymm
      · refine iSup₂_le fun M hM => ?_
        rw [Finset.mem_singleton] at hM
        subst hM
        exact le_rfl
      · exact le_biSup_lines F p (Finset.mem_singleton_self L)
    have hinf : (L.1 ⊓ W : Submodule F (Ambient F p)) = ⊥ := by
      by_contra hbot
      have hex : ∃ w ∈ (L.1 ⊓ W : Submodule F (Ambient F p)), w ≠ 0 := by
        by_contra h
        apply hbot
        exact eq_bot_iff.mpr fun x hx => by simp; by_contra hx0; exact h ⟨x, hx, hx0⟩
      obtain ⟨w, hw, hw0⟩ := hex
      have hpos : 1 ≤ Module.finrank F (L.1 ⊓ W : Submodule F (Ambient F p)) :=
        (finrank_span_singleton (K := F) hw0).symm.le.trans
          (Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw)))
      have hle1 : Module.finrank F (L.1 ⊓ W : Submodule F (Ambient F p)) ≤ 1 := by
        simpa [L.2] using Submodule.finrank_mono (inf_le_left (a := L.1) (b := W))
      have heq1 : L.1 ⊓ W = L.1 :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [L.2]; omega)
      exact hnot (heq1 ▸ inf_le_right)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq L.1 W
    rw [hinf, finrank_bot, add_zero, L.2] at hadd
    rw [uRank, hproj, hext, hadd]
    omega
  | inr α =>
    have hnot : α ∉ B := by simpa using hx
    have hproj : projSpan F p (insert (Sum.inr α) (flatBox F p W B)) = W := by
      have hsplit : insert (Sum.inr α) (flatBox F p W B) = {Sum.inr α} ∪ flatBox F p W B := rfl
      rw [hsplit, projSpan_union, projSpan_flatBox]
      have hbot : projSpan F p ({Sum.inr α} : Finset (Ground F p)) = ⊥ := by
        unfold projSpan
        have he : projPts F p ({Sum.inr α} : Finset (Ground F p)) = ∅ := by ext M; simp
        rw [he]; simp
      rw [hbot, bot_sup_eq]
    have hext : extPts F p (insert (Sum.inr α) (flatBox F p W B)) = insert α B := by
      ext β; simp
    rw [uRank, hproj, hext, Finset.card_insert_of_notMem hnot]
    omega

lemma isFlat_flatBox_of_le_three {W : Submodule F (Ambient F p)} {B : Finset (Ext4 F p)}
    (h : Module.finrank F W + B.card ≤ 3) :
    (G5 F p).IsFlat (flatBox F p W B) := by
  intro x hx
  change rkG5 F p (flatBox F p W B) < rkG5 F p (insert x (flatBox F p W B))
  rw [rkG5_flatBox_of_le_four F p (by omega)]
  have hu := insert_uRank_gt_of_notMem F p hx
  have hr0 : rk0 F p (insert x (flatBox F p W B)) = Module.finrank F W + B.card + 1 := by
    rw [rk0, hu]
    exact min_eq_right (by omega)
  have hnc : ¬ IsCoalesced F p (insert x (flatBox F p W B)) := fun hc => by
    rw [hc.1] at hr0
    omega
  simp [rkG5, hnc, hr0]

lemma eq_flatBox_of_isFlat_rk_le_three {H : Finset (Ground F p)}
    (hflat : (G5 F p).IsFlat H) (hrk : (G5 F p).rk H ≤ 3) :
    ∃ W : Submodule F (Ambient F p), ∃ B : Finset (Ext4 F p),
      Module.finrank F W + B.card = (G5 F p).rk H ∧ H = flatBox F p W B := by
  change rkG5 F p H ≤ 3 at hrk
  have hr0 : rk0 F p H ≤ 3 := by
    by_cases hc : IsCoalesced F p H
    · simp [rkG5, hc] at hrk
    · simpa [rkG5, hc] using hrk
  have hu : uRank F p H = rkG5 F p H := by
    have hu_le : uRank F p H ≤ 3 := by unfold rk0 at hr0; omega
    have hr0_eq : rk0 F p H = uRank F p H := by unfold rk0; omega
    have hnc : ¬ IsCoalesced F p H := fun hc => by rw [hc.1] at hr0_eq; omega
    simp [rkG5, hnc, hr0_eq]
  refine ⟨projSpan F p H, extPts F p H, hu, ?_⟩
  refine (G5 F p).eq_of_subset_of_rk_eq hflat (subset_flatBox_self F p H) ?_
  change rkG5 F p H = rkG5 F p (flatBox F p (projSpan F p H) (extPts F p H))
  rw [rkG5_flatBox_of_le_four F p (by change uRank F p H ≤ 4; omega)]
  exact hu.symm

lemma slice_flatBox_of_le_three (W : Submodule F (Ambient F p)) (B : Finset (Ext4 F p))
    {k : ℕ} (hk : k ≤ 3) :
    ∀ H' : Finset (Ground F p),
      H' ∈ (G5 F p).slice ∅ (flatBox F p W B) k ↔
        ∃ W' : Submodule F (Ambient F p), ∃ B' : Finset (Ext4 F p),
          W' ≤ W ∧ B' ⊆ B ∧ Module.finrank F W' + B'.card = k ∧ H' = flatBox F p W' B' := by
  intro H'
  rw [FinMatroid.mem_slice_iff, (G5 F p).rk_empty, zero_add]
  constructor
  · rintro ⟨hflat, _, hsub, hrk⟩
    obtain ⟨W', B', hdim, rfl⟩ := eq_flatBox_of_isFlat_rk_le_three F p hflat (by omega)
    rw [flatBox_subset_iff] at hsub
    exact ⟨W', B', hsub.1, hsub.2, hdim.trans hrk, rfl⟩
  · rintro ⟨W', B', hW', hB', hdim, rfl⟩
    refine ⟨isFlat_flatBox_of_le_three F p (by omega), Finset.empty_subset _,
      (flatBox_subset_iff F p).mpr ⟨hW', hB'⟩, ?_⟩
    change rkG5 F p (flatBox F p W' B') = k
    rw [rkG5_flatBox_of_le_four F p (by omega), hdim]

/-! ### 6. Rank-4 Flat Classification (`coalescedFlat` vs Non-Coalesced `flatBox`) -/

/-- The `q^16` coalesced hyperplanes `H_L = flatBox (graphSub L) {cosetOf L}`. -/
noncomputable def coalescedFlat (L : Ext4 F p →ₗ[F] Ext4 F p) : Finset (Ground F p) :=
  flatBox F p (graphSub F p L) {cosetOf F p L}

lemma rk0_coalescedFlat (L : Ext4 F p →ₗ[F] Ext4 F p) :
    rk0 F p (coalescedFlat F p L) = 5 := by
  unfold rk0 coalescedFlat
  rw [uRank_flatBox, finrank_graphSub, Finset.card_singleton]
  decide

lemma isCoalesced_coalescedFlat (L : Ext4 F p →ₗ[F] Ext4 F p) :
    IsCoalesced F p (coalescedFlat F p L) :=
  ⟨rk0_coalescedFlat F p L, L, by
    rw [IsSpanningGraph, coalescedFlat, projSpan_flatBox, extPts_flatBox]
    exact ⟨le_rfl, Finset.Subset.rfl⟩⟩

lemma rkG5_coalescedFlat (L : Ext4 F p →ₗ[F] Ext4 F p) :
    (G5 F p).rk (coalescedFlat F p L) = 4 := by
  change rkG5 F p (coalescedFlat F p L) = 4
  simp [rkG5, isCoalesced_coalescedFlat]

lemma isFlat_coalescedFlat (L : Ext4 F p →ₗ[F] Ext4 F p) :
    (G5 F p).IsFlat (coalescedFlat F p L) := by
  intro x hx
  change rkG5 F p (coalescedFlat F p L) < rkG5 F p (insert x (coalescedFlat F p L))
  rw [show rkG5 F p (coalescedFlat F p L) = 4 from rkG5_coalescedFlat F p L]
  have hr0 : rk0 F p (insert x (coalescedFlat F p L)) = 5 := by
    have h1 := rk0_mono F p (Finset.subset_insert x (coalescedFlat F p L))
    have h2 := rk0_le_five F p (insert x (coalescedFlat F p L))
    rw [rk0_coalescedFlat] at h1
    omega
  have hnc : ¬ IsCoalesced F p (insert x (coalescedFlat F p L)) := fun ⟨_, L', hL'⟩ => by
    have hsub := isSpanningGraph_mono F p (Finset.subset_insert x (coalescedFlat F p L)) hL'
    by_cases heq : L' = L
    · subst heq
      apply hx
      cases x with
      | inl M =>
        have hM : M.1 ≤ projSpan F p (insert (Sum.inl M) (coalescedFlat F p L')) :=
          le_projSpan_of_mem F p (Finset.mem_insert_self _ _)
        rw [coalescedFlat, mem_flatBox_inl]
        exact hM.trans hL'.1
      | inr α =>
        have hα : α ∈ extPts F p (insert (Sum.inr α) (coalescedFlat F p L')) :=
          (mem_extPts F p).mpr (Finset.mem_insert_self _ _)
        rw [coalescedFlat, mem_flatBox_inr]
        exact hL'.2 hα
    · have h4 : graphSub F p L ≤ graphSub F p L' := by
        simpa [coalescedFlat, projSpan_flatBox] using hsub.1
      have hdim : 4 ≤ Module.finrank F (graphSub F p L ⊓ graphSub F p L' : Submodule F (Ext4 F p × Ext4 F p)) :=
        (finrank_graphSub F p L).symm.le.trans (Submodule.finrank_mono (le_inf le_rfl h4))
      have h3 := finrank_inf_graphSub_le_three F p (Ne.symm heq)
      omega
  simp [rkG5, hnc, hr0]

lemma coalescedFlat_injective : Function.Injective (coalescedFlat F p) := by
  intro L₁ L₂ h
  have hg := (flatBox_inj F p).mp h
  exact graphSub_injective F p hg.1

lemma isFlat_flatBox_rk4_iff {W : Submodule F (Ambient F p)} {B : Finset (Ext4 F p)}
    (hdim : Module.finrank F W + B.card = 4) :
    (G5 F p).IsFlat (flatBox F p W B) ↔
      ¬ ∃ L : Ext4 F p →ₗ[F] Ext4 F p, W ≤ graphSub F p L ∧ B ⊆ {cosetOf F p L} := by
  constructor
  · intro hflat ⟨L, hWL, hBL⟩
    have hsub : flatBox F p W B ⊆ coalescedFlat F p L :=
      (flatBox_subset_iff F p).mpr ⟨hWL, hBL⟩
    have hne : flatBox F p W B ≠ coalescedFlat F p L := fun heq => by
      have hu := congrArg (uRank F p) heq
      rw [uRank_flatBox, coalescedFlat, uRank_flatBox, finrank_graphSub, Finset.card_singleton] at hu
      omega
    have hss : flatBox F p W B ⊂ coalescedFlat F p L :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hlt := (G5 F p).rk_lt_of_ssubset hflat hss
    have hr1 : (G5 F p).rk (flatBox F p W B) = 4 := by
      change rkG5 F p (flatBox F p W B) = 4
      rw [rkG5_flatBox_of_le_four F p (by omega), hdim]
    rw [hr1, rkG5_coalescedFlat] at hlt
    omega
  · intro hno x hx
    change rkG5 F p (flatBox F p W B) < rkG5 F p (insert x (flatBox F p W B))
    rw [rkG5_flatBox_of_le_four F p (by omega), hdim]
    have hu := insert_uRank_gt_of_notMem F p hx
    have hr0 : rk0 F p (insert x (flatBox F p W B)) = 5 := by
      rw [rk0, hu, hdim]
      decide
    have hnc : ¬ IsCoalesced F p (insert x (flatBox F p W B)) := fun ⟨_, L, hL⟩ => by
      have hsub := isSpanningGraph_mono F p (Finset.subset_insert x (flatBox F p W B)) hL
      rw [IsSpanningGraph, projSpan_flatBox, extPts_flatBox] at hsub
      exact hno ⟨L, hsub⟩
    simp [rkG5, hnc, hr0]

lemma slice4_mem_iff {H : Finset (Ground F p)} :
    H ∈ (G5 F p).slice ∅ Finset.univ 4 ↔
      (∃ L : Ext4 F p →ₗ[F] Ext4 F p, H = coalescedFlat F p L) ∨
      (∃ W : Submodule F (Ambient F p), ∃ B : Finset (Ext4 F p),
        Module.finrank F W + B.card = 4 ∧
        (¬ ∃ L : Ext4 F p →ₗ[F] Ext4 F p, W ≤ graphSub F p L ∧ B ⊆ {cosetOf F p L}) ∧
        H = flatBox F p W B) := by
  rw [FinMatroid.mem_slice_iff, (G5 F p).rk_empty, zero_add]
  constructor
  · rintro ⟨hflat, _, _, hrk⟩
    change rkG5 F p H = 4 at hrk
    by_cases hcoal : IsCoalesced F p H
    · left
      rcases hcoal with ⟨_, L, hL⟩
      refine ⟨L, (G5 F p).eq_of_subset_of_rk_eq hflat ?_ ?_⟩
      · exact (subset_flatBox_self F p H).trans ((flatBox_subset_iff F p).mpr hL)
      · rw [rkG5_coalescedFlat]; exact hrk
    · right
      have hr0 : rk0 F p H = 4 := by simpa [rkG5, hcoal] using hrk
      have hu : uRank F p H = 4 := by unfold rk0 at hr0; omega
      have hH_eq : H = flatBox F p (projSpan F p H) (extPts F p H) := by
        refine (G5 F p).eq_of_subset_of_rk_eq hflat (subset_flatBox_self F p H) ?_
        change rkG5 F p H = rkG5 F p (flatBox F p (projSpan F p H) (extPts F p H))
        rw [hrk, rkG5_flatBox_of_le_four F p (by change uRank F p H ≤ 4; omega)]
        exact hu.symm
      have hno : ¬ ∃ L, projSpan F p H ≤ graphSub F p L ∧ extPts F p H ⊆ {cosetOf F p L} := by
        rw [← isFlat_flatBox_rk4_iff F p hu, ← hH_eq]
        exact hflat
      exact ⟨projSpan F p H, extPts F p H, hu, hno, hH_eq⟩
  · rintro (⟨L, rfl⟩ | ⟨W, B, hdim, hno, rfl⟩)
    · exact ⟨isFlat_coalescedFlat F p L, Finset.empty_subset _, Finset.subset_univ _,
        rkG5_coalescedFlat F p L⟩
    · refine ⟨(isFlat_flatBox_rk4_iff F p hdim).mpr hno, Finset.empty_subset _, Finset.subset_univ _, ?_⟩
      change rkG5 F p (flatBox F p W B) = 4
      rw [rkG5_flatBox_of_le_four F p (by omega), hdim]

/-! ### 7. Exact Cardinality Formulas for All Sub-Slices & All 16 Flag `f`-Vector Entries -/

/-- Helper to decompose `((G5 F p).slice ∅ (flatBox W B) k).card` cleanly. -/
private lemma card_subspace_lt_zero {W : Submodule F (Ambient F p)} {k : ℕ}
    (hlt : Module.finrank F W < k) :
    Fintype.card {W' : Submodule F W // Module.finrank F W' = k} = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨W', hW'⟩ => ?_⟩
  have hle : Module.finrank F W' ≤ Module.finrank F W := by
    rw [← Submodule.finrank_map_subtype_eq W W']
    exact Submodule.finrank_mono (Submodule.map_subtype_le W W')
  omega

private lemma card_subspace_dim_zero (W : Submodule F (Ambient F p)) :
    Fintype.card {W' : Submodule F W // Module.finrank F W' = 0} = 1 := by
  rw [Fintype.card_eq_one_iff_nonempty_unique]
  exact ⟨{
    default := ⟨⊥, finrank_bot F W⟩
    uniq := fun ⟨W', hW'⟩ => Subtype.ext (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot, hW'])).symm
  }⟩

private lemma card_subspace_dim_self {W : Submodule F (Ambient F p)} {d : ℕ}
    (hd : Module.finrank F W = d) :
    Fintype.card {W' : Submodule F W // Module.finrank F W' = d} = 1 := by
  rw [Fintype.card_eq_one_iff_nonempty_unique]
  exact ⟨{
    default := ⟨⊤, by simpa using hd⟩
    uniq := fun ⟨W', hW'⟩ => Subtype.ext (Submodule.eq_of_le_of_finrank_eq le_top (by simpa [hd] using hW'))
  }⟩

/-- Generic `slice` cardinality for `k = 1` inside `flatBox W B`. -/
private lemma slice1_card_flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext4 F p)) :
    ((G5 F p).slice ∅ (flatBox F p W B) 1).card =
      Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} + B.card := by
  have heq : (G5 F p).slice ∅ (flatBox F p W B) 1 =
      (Finset.univ.image (fun W' : {W' : Submodule F W // Module.finrank F W' = 1} =>
        flatBox F p (W'.1.map W.subtype) ∅)) ∪
      ((B.powersetCard 1).image (fun B' => flatBox F p ⊥ B')) := by
    ext H'
    rw [slice_flatBox_of_le_three F p W B (by omega), Finset.mem_union,
      Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨W', B', hW', hB', hdim, rfl⟩
      have h01 : B'.card = 0 ∨ B'.card = 1 := by omega
      rcases h01 with hB0 | hB1
      · left
        rw [Finset.card_eq_zero.mp hB0]
        refine ⟨⟨W'.comap W.subtype, ?_⟩, ?_, ?_⟩
        · have hmap : (W'.comap W.subtype).map W.subtype = W' :=
            Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW')
          rw [← Submodule.finrank_map_subtype_eq W (W'.comap W.subtype), hmap]; omega
        · simp
        · exact (flatBox_inj F p).mpr ⟨Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW'), rfl⟩
      · right
        have hW0 : W' = ⊥ :=
          (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot]; omega)).symm
        subst hW0
        exact ⟨B', Finset.mem_powersetCard.mpr ⟨hB', hB1⟩, rfl⟩
    · rintro (⟨⟨W', hW'⟩, _, rfl⟩ | ⟨B', hB', rfl⟩)
      · exact ⟨W'.map W.subtype, ∅, Submodule.map_subtype_le W W', Finset.empty_subset B,
          by rw [Submodule.finrank_map_subtype_eq, hW', Finset.card_empty], rfl⟩
      · obtain ⟨hsub, hc1⟩ := Finset.mem_powersetCard.mp hB'
        exact ⟨⊥, B', bot_le, hsub, by rw [finrank_bot, hc1, zero_add], rfl⟩
  have hdisj : Disjoint
      (Finset.univ.image (fun W' : {W' : Submodule F W // Module.finrank F W' = 1} =>
        flatBox F p (W'.1.map W.subtype) ∅))
      ((B.powersetCard 1).image (fun B' => flatBox F p ⊥ B')) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      not_exists, not_and]
    rintro _ ⟨⟨W', hW'⟩, rfl⟩ B' ⟨hB', hB1⟩ heq'
    have hh := ((flatBox_inj F p).mp heq').2
    rw [hh] at hB1
    simp at hB1
  have hinj1 : Function.Injective (fun W' : {W' : Submodule F W // Module.finrank F W' = 1} =>
      flatBox F p (W'.1.map W.subtype) ∅) := fun ⟨W₁, _⟩ ⟨W₂, _⟩ h => by
    have hm := ((flatBox_inj F p).mp h).1
    exact Subtype.ext (Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective hm)
  have hinj2 : Function.Injective (fun B' : Finset (Ext4 F p) => flatBox F p ⊥ B') :=
    fun _ _ h => ((flatBox_inj F p).mp h).2
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_univ, Finset.card_powersetCard, Nat.choose_one_right]

/-- Generic `slice` cardinality for `k = 2` inside `flatBox W B`. -/
private lemma slice2_card_flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext4 F p)) :
    ((G5 F p).slice ∅ (flatBox F p W B) 2).card =
      Fintype.card {W' : Submodule F W // Module.finrank F W' = 2} +
      Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} * B.card +
      Nat.choose B.card 2 := by
  let S20 := Finset.univ.image (fun W' : {W' : Submodule F W // Module.finrank F W' = 2} =>
    flatBox F p (W'.1.map W.subtype) ∅)
  let S11 := (Finset.univ ×ˢ B.powersetCard 1).image
    (fun pair : {W' : Submodule F W // Module.finrank F W' = 1} × Finset (Ext4 F p) =>
      flatBox F p (pair.1.1.map W.subtype) pair.2)
  let S02 := (B.powersetCard 2).image (fun B' => flatBox F p ⊥ B')
  have heq : (G5 F p).slice ∅ (flatBox F p W B) 2 = S20 ∪ S11 ∪ S02 := by
    ext H'
    rw [slice_flatBox_of_le_three F p W B (by omega)]
    simp only [Finset.mem_union, S20, S11, S02, Finset.mem_image, Finset.mem_univ,
      Finset.mem_product, Finset.mem_powersetCard, true_and]
    constructor
    · rintro ⟨W', B', hW', hB', hdim, rfl⟩
      have h012 : B'.card = 0 ∨ B'.card = 1 ∨ B'.card = 2 := by omega
      rcases h012 with hB0 | hB1 | hB2
      · left; left
        rw [Finset.card_eq_zero.mp hB0]
        have hmap : (W'.comap W.subtype).map W.subtype = W' :=
          Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW')
        refine ⟨⟨W'.comap W.subtype, ?_⟩, ?_⟩
        · rw [← Submodule.finrank_map_subtype_eq W, hmap]; omega
        · exact (flatBox_inj F p).mpr ⟨hmap, rfl⟩
      · left; right
        have hmap : (W'.comap W.subtype).map W.subtype = W' :=
          Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW')
        refine ⟨⟨⟨W'.comap W.subtype, ?_⟩, B'⟩, ⟨hB', hB1⟩, ?_⟩
        · rw [← Submodule.finrank_map_subtype_eq W, hmap]; omega
        · exact (flatBox_inj F p).mpr ⟨hmap, rfl⟩
      · right
        have hW0 : W' = ⊥ :=
          (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot]; omega)).symm
        subst hW0
        exact ⟨B', ⟨hB', hB2⟩, rfl⟩
    · rintro ((⟨⟨W', hW'⟩, rfl⟩ | ⟨⟨⟨W', hW'⟩, B'⟩, ⟨hB', hB1⟩, rfl⟩) | ⟨B', ⟨hB', hB2⟩, rfl⟩)
      · exact ⟨W'.map W.subtype, ∅, Submodule.map_subtype_le W W', Finset.empty_subset B,
          by rw [Submodule.finrank_map_subtype_eq, hW', Finset.card_empty], rfl⟩
      · exact ⟨W'.map W.subtype, B', Submodule.map_subtype_le W W', hB',
          by rw [Submodule.finrank_map_subtype_eq, hW', hB1], rfl⟩
      · exact ⟨⊥, B', bot_le, hB', by rw [finrank_bot, hB2, zero_add], rfl⟩
  have hd20_11 : Disjoint S20 S11 := by
    rw [Finset.disjoint_left]
    simp only [S20, S11, Finset.mem_image, Finset.mem_univ, Finset.mem_product,
      Finset.mem_powersetCard, true_and, not_exists, not_and]
    rintro _ ⟨_, rfl⟩ ⟨_, B'⟩ ⟨_, hB1⟩ heq'
    have hh := ((flatBox_inj F p).mp heq').2
    rw [hh] at hB1; simp at hB1
  have hd_02 : Disjoint (S20 ∪ S11) S02 := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_union, S20, S11, S02, Finset.mem_image, Finset.mem_univ,
      Finset.mem_product, Finset.mem_powersetCard, true_and, not_exists, not_and]
    rintro _ (⟨⟨W', hW'⟩, rfl⟩ | ⟨⟨⟨W', hW'⟩, B'⟩, ⟨_, hB1⟩, rfl⟩) B'' ⟨_, hB2⟩ heq'
    · have hh := ((flatBox_inj F p).mp heq').1
      have := congrArg (fun M : Submodule F (Ambient F p) => Module.finrank F M) hh
      rw [Submodule.finrank_map_subtype_eq, hW', finrank_bot] at this
      omega
    · have hh := ((flatBox_inj F p).mp heq').2
      rw [← hh] at hB1; omega
  have hinj20 : Function.Injective (fun W' : {W' : Submodule F W // Module.finrank F W' = 2} =>
      flatBox F p (W'.1.map W.subtype) ∅) := fun ⟨W₁, _⟩ ⟨W₂, _⟩ h => by
    exact Subtype.ext (Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective
      ((flatBox_inj F p).mp h).1)
  have hinj11 : Function.Injective (fun pair : {W' : Submodule F W // Module.finrank F W' = 1} × Finset (Ext4 F p) =>
      flatBox F p (pair.1.1.map W.subtype) pair.2) := fun ⟨⟨W₁, _⟩, B₁⟩ ⟨⟨W₂, _⟩, B₂⟩ h => by
    have hh := (flatBox_inj F p).mp h
    exact Prod.ext
      (Subtype.ext (Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective hh.1))
      hh.2
  have hinj02 : Function.Injective (fun B' : Finset (Ext4 F p) => flatBox F p ⊥ B') :=
    fun _ _ h => ((flatBox_inj F p).mp h).2
  rw [heq, Finset.card_union_of_disjoint hd_02, Finset.card_union_of_disjoint hd20_11,
    Finset.card_image_of_injective _ hinj20, Finset.card_image_of_injective _ hinj11,
    Finset.card_image_of_injective _ hinj02, Finset.card_univ, Finset.card_product,
    Finset.card_univ, Finset.card_powersetCard, Finset.card_powersetCard, Nat.choose_one_right]

/-- Generic `slice` cardinality for `k = 3` inside `flatBox W B`. -/
private lemma slice3_card_flatBox (W : Submodule F (Ambient F p)) (B : Finset (Ext4 F p)) :
    ((G5 F p).slice ∅ (flatBox F p W B) 3).card =
      Fintype.card {W' : Submodule F W // Module.finrank F W' = 3} +
      Fintype.card {W' : Submodule F W // Module.finrank F W' = 2} * B.card +
      Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} * Nat.choose B.card 2 +
      Nat.choose B.card 3 := by
  let S30 := Finset.univ.image (fun W' : {W' : Submodule F W // Module.finrank F W' = 3} =>
    flatBox F p (W'.1.map W.subtype) ∅)
  let S21 := (Finset.univ ×ˢ B.powersetCard 1).image
    (fun pair : {W' : Submodule F W // Module.finrank F W' = 2} × Finset (Ext4 F p) =>
      flatBox F p (pair.1.1.map W.subtype) pair.2)
  let S12 := (Finset.univ ×ˢ B.powersetCard 2).image
    (fun pair : {W' : Submodule F W // Module.finrank F W' = 1} × Finset (Ext4 F p) =>
      flatBox F p (pair.1.1.map W.subtype) pair.2)
  let S03 := (B.powersetCard 3).image (fun B' => flatBox F p ⊥ B')
  have heq : (G5 F p).slice ∅ (flatBox F p W B) 3 = S30 ∪ S21 ∪ S12 ∪ S03 := by
    ext H'
    rw [slice_flatBox_of_le_three F p W B (by omega)]
    simp only [Finset.mem_union, S30, S21, S12, S03, Finset.mem_image, Finset.mem_univ,
      Finset.mem_product, Finset.mem_powersetCard, true_and]
    constructor
    · rintro ⟨W', B', hW', hB', hdim, rfl⟩
      have h0123 : B'.card = 0 ∨ B'.card = 1 ∨ B'.card = 2 ∨ B'.card = 3 := by omega
      rcases h0123 with h0 | h1 | h2 | h3
      · left; left; left
        rw [Finset.card_eq_zero.mp h0]
        have hmap : (W'.comap W.subtype).map W.subtype = W' :=
          Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW')
        refine ⟨⟨W'.comap W.subtype, ?_⟩, ?_⟩
        · rw [← Submodule.finrank_map_subtype_eq W, hmap]; omega
        · exact (flatBox_inj F p).mpr ⟨hmap, rfl⟩
      · left; left; right
        have hmap : (W'.comap W.subtype).map W.subtype = W' :=
          Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW')
        refine ⟨⟨⟨W'.comap W.subtype, ?_⟩, B'⟩, ⟨hB', h1⟩, ?_⟩
        · rw [← Submodule.finrank_map_subtype_eq W, hmap]; omega
        · exact (flatBox_inj F p).mpr ⟨hmap, rfl⟩
      · left; right
        have hmap : (W'.comap W.subtype).map W.subtype = W' :=
          Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW')
        refine ⟨⟨⟨W'.comap W.subtype, ?_⟩, B'⟩, ⟨hB', h2⟩, ?_⟩
        · rw [← Submodule.finrank_map_subtype_eq W, hmap]; omega
        · exact (flatBox_inj F p).mpr ⟨hmap, rfl⟩
      · right
        have hW0 : W' = ⊥ :=
          (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot]; omega)).symm
        subst hW0
        exact ⟨B', ⟨hB', h3⟩, rfl⟩
    · rintro (((⟨⟨W', hW'⟩, rfl⟩ | ⟨⟨⟨W', hW'⟩, B'⟩, ⟨hB', h1⟩, rfl⟩) |
          ⟨⟨⟨W', hW'⟩, B'⟩, ⟨hB', h2⟩, rfl⟩) | ⟨B', ⟨hB', h3⟩, rfl⟩)
      · exact ⟨W'.map W.subtype, ∅, Submodule.map_subtype_le W W', Finset.empty_subset B,
          by rw [Submodule.finrank_map_subtype_eq, hW', Finset.card_empty], rfl⟩
      · exact ⟨W'.map W.subtype, B', Submodule.map_subtype_le W W', hB',
          by rw [Submodule.finrank_map_subtype_eq, hW', h1], rfl⟩
      · exact ⟨W'.map W.subtype, B', Submodule.map_subtype_le W W', hB',
          by rw [Submodule.finrank_map_subtype_eq, hW', h2], rfl⟩
      · exact ⟨⊥, B', bot_le, hB', by rw [finrank_bot, h3, zero_add], rfl⟩
  have hd30_21 : Disjoint S30 S21 := by
    rw [Finset.disjoint_left]
    simp only [S30, S21, Finset.mem_image, Finset.mem_univ, Finset.mem_product,
      Finset.mem_powersetCard, true_and, not_exists, not_and]
    rintro _ ⟨_, rfl⟩ ⟨_, B'⟩ ⟨_, hB1⟩ heq'
    have hh := ((flatBox_inj F p).mp heq').2; rw [hh] at hB1; simp at hB1
  have hd_12 : Disjoint (S30 ∪ S21) S12 := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_union, S30, S21, S12, Finset.mem_image, Finset.mem_univ,
      Finset.mem_product, Finset.mem_powersetCard, true_and, not_exists, not_and]
    rintro _ (⟨_, rfl⟩ | ⟨⟨_, B'⟩, ⟨_, hB1⟩, rfl⟩) ⟨_, B''⟩ ⟨_, hB2⟩ heq'
    · have hh := ((flatBox_inj F p).mp heq').2; rw [hh] at hB2; simp at hB2
    · have hh := ((flatBox_inj F p).mp heq').2; rw [← hh] at hB1; omega
  have hd_03 : Disjoint (S30 ∪ S21 ∪ S12) S03 := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_union, S30, S21, S12, S03, Finset.mem_image, Finset.mem_univ,
      Finset.mem_product, Finset.mem_powersetCard, true_and, not_exists, not_and]
    rintro _ ((⟨_, rfl⟩ | ⟨⟨_, B'⟩, ⟨_, hB1⟩, rfl⟩) | ⟨⟨_, B'⟩, ⟨_, hB2⟩, rfl⟩) B'' ⟨_, hB3⟩ heq'
    · have hh := ((flatBox_inj F p).mp heq').2; rw [hh] at hB3; simp at hB3
    · have hh := ((flatBox_inj F p).mp heq').2; rw [← hh] at hB1; omega
    · have hh := ((flatBox_inj F p).mp heq').2; rw [← hh] at hB2; omega
  have hinj30 : Function.Injective (fun W' : {W' : Submodule F W // Module.finrank F W' = 3} =>
      flatBox F p (W'.1.map W.subtype) ∅) := fun ⟨W₁, _⟩ ⟨W₂, _⟩ h =>
    Subtype.ext (Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective
      ((flatBox_inj F p).mp h).1)
  have hinj21 : Function.Injective (fun pair : {W' : Submodule F W // Module.finrank F W' = 2} × Finset (Ext4 F p) =>
      flatBox F p (pair.1.1.map W.subtype) pair.2) := fun ⟨⟨W₁, _⟩, B₁⟩ ⟨⟨W₂, _⟩, B₂⟩ h => by
    have hh := (flatBox_inj F p).mp h
    exact Prod.ext
      (Subtype.ext (Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective hh.1))
      hh.2
  have hinj12 : Function.Injective (fun pair : {W' : Submodule F W // Module.finrank F W' = 1} × Finset (Ext4 F p) =>
      flatBox F p (pair.1.1.map W.subtype) pair.2) := fun ⟨⟨W₁, _⟩, B₁⟩ ⟨⟨W₂, _⟩, B₂⟩ h => by
    have hh := (flatBox_inj F p).mp h
    exact Prod.ext
      (Subtype.ext (Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective hh.1))
      hh.2
  have hinj03 : Function.Injective (fun B' : Finset (Ext4 F p) => flatBox F p ⊥ B') :=
    fun _ _ h => ((flatBox_inj F p).mp h).2
  rw [heq, Finset.card_union_of_disjoint hd_03, Finset.card_union_of_disjoint hd_12,
    Finset.card_union_of_disjoint hd30_21,
    Finset.card_image_of_injective _ hinj30, Finset.card_image_of_injective _ hinj21,
    Finset.card_image_of_injective _ hinj12, Finset.card_image_of_injective _ hinj03,
    Finset.card_univ, Finset.card_product, Finset.card_univ, Finset.card_product, Finset.card_univ,
    Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard, Nat.choose_one_right]

/-! #### 7a. Explicit Local Flag Values on `flatBox W B` for all `(dim W, B.card)` Types -/

private lemma local_c1_flatBox {W : Submodule F (Ambient F p)} {B : Finset (Ext4 F p)} :
    (G5 F p).c1 ∅ (flatBox F p W B) =
      ((Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} : ℕ) : ℤ) + B.card := by
  rw [FinMatroid.c1, slice1_card_flatBox F p W B]
  push_cast; rfl

private lemma local_rk1_c1 {W : Submodule F (Ambient F p)} {B : Finset (Ext4 F p)}
    (h1 : Module.finrank F W + B.card = 1) :
    (G5 F p).c1 ∅ (flatBox F p W B) = 1 := by
  rw [local_c1_flatBox F p]
  have h01 : Module.finrank F W = 0 ∨ Module.finrank F W = 1 := by omega
  rcases h01 with h0 | h1W
  · have hB1 : B.card = 1 := by omega
    rw [card_subspace_lt_zero F p (by omega : Module.finrank F W < 1), hB1]; simp
  · have hB0 : B.card = 0 := by omega
    rw [card_subspace_dim_self F p h1W, hB0]; simp

private lemma local_rk2_flags {W : Submodule F (Ambient F p)} {B : Finset (Ext4 F p)}
    (h2 : Module.finrank F W + B.card = 2) :
    (Module.finrank F W = 2 → (G5 F p).c1 ∅ (flatBox F p W B) = t1 (Fintype.card F)) ∧
    (Module.finrank F W ≤ 1 → (G5 F p).c1 ∅ (flatBox F p W B) = 2) := by
  constructor
  · intro hW2
    rw [local_c1_flatBox F p, card_gr_2_1 F hW2]
    have hB0 : B.card = 0 := by omega
    rw [hB0]; simp
  · intro hW1
    rw [local_c1_flatBox F p]
    have h01 : Module.finrank F W = 0 ∨ Module.finrank F W = 1 := by omega
    rcases h01 with h0 | h1
    · rw [card_subspace_lt_zero F p (by omega : Module.finrank F W < 1)]
      have hB2 : B.card = 2 := by omega
      rw [hB2]; simp
    · rw [card_subspace_dim_self F p h1]
      have hB1 : B.card = 1 := by omega
      rw [hB1]; simp

private lemma local_rk3_flags {W : Submodule F (Ambient F p)} {B : Finset (Ext4 F p)}
    (h3 : Module.finrank F W + B.card = 3) :
    (Module.finrank F W = 3 →
      (G5 F p).c1 ∅ (flatBox F p W B) = t2 (Fintype.card F) ∧
      (G5 F p).c2 ∅ (flatBox F p W B) = t2 (Fintype.card F) ∧
      (G5 F p).c12 ∅ (flatBox F p W B) = t2 (Fintype.card F) * t1 (Fintype.card F)) ∧
    (Module.finrank F W = 2 →
      (G5 F p).c1 ∅ (flatBox F p W B) = (Fintype.card F : ℤ) + 2 ∧
      (G5 F p).c2 ∅ (flatBox F p W B) = (Fintype.card F : ℤ) + 2 ∧
      (G5 F p).c12 ∅ (flatBox F p W B) = 3 * t1 (Fintype.card F)) ∧
    (Module.finrank F W ≤ 1 →
      (G5 F p).c1 ∅ (flatBox F p W B) = 3 ∧
      (G5 F p).c2 ∅ (flatBox F p W B) = 3 ∧
      (G5 F p).c12 ∅ (flatBox F p W B) = 6) := by
  have hc2 : (G5 F p).c2 ∅ (flatBox F p W B) =
      ((Fintype.card {W' : Submodule F W // Module.finrank F W' = 2} : ℕ) : ℤ) +
      ((Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} : ℕ) : ℤ) * B.card +
      (Nat.choose B.card 2 : ℤ) := by
    rw [FinMatroid.c2, slice2_card_flatBox F p W B]
    push_cast; ring
  have hc12 : (G5 F p).c12 ∅ (flatBox F p W B) =
      ((Fintype.card {W' : Submodule F W // Module.finrank F W' = 2} : ℕ) : ℤ) * t1 (Fintype.card F) +
      2 * (((Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} : ℕ) : ℤ) * B.card +
        (Nat.choose B.card 2 : ℤ)) := by
    rw [FinMatroid.c12]
    have hpart := slice2_card_flatBox F p W B
    let A20 := (G5 F p).slice ∅ (flatBox F p W B) 2 |>.filter (fun H₂ => (extPts F p H₂).card = 0)
    let A12 := (G5 F p).slice ∅ (flatBox F p W B) 2 |>.filter (fun H₂ => (extPts F p H₂).card ≠ 0)
    have hdisj : Disjoint A20 A12 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [A20, A12, Finset.mem_filter] at hx1 hx2
      exact hx2.2 hx1.2
    have hunion : (G5 F p).slice ∅ (flatBox F p W B) 2 = A20 ∪ A12 := by
      ext x; simp only [A20, A12, Finset.mem_union, Finset.mem_filter]
      by_cases h : (extPts F p x).card = 0 <;> simp [h]
    have hA20_card : A20.card = Fintype.card {W' : Submodule F W // Module.finrank F W' = 2} := by
      have hbi : A20 = Finset.univ.image (fun W' : {W' : Submodule F W // Module.finrank F W' = 2} =>
          flatBox F p (W'.1.map W.subtype) ∅) := by
        ext H'
        simp only [A20, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          slice_flatBox_of_le_three F p W B (k := 2) (by decide)]
        constructor
        · rintro ⟨⟨W', B', hW', hB', hdim2, rfl⟩, hB0⟩
          rw [extPts_flatBox, Finset.card_eq_zero] at hB0
          subst hB0
          have hmap : (W'.comap W.subtype).map W.subtype = W' :=
            Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW')
          exact ⟨⟨W'.comap W.subtype, by
            rw [← Submodule.finrank_map_subtype_eq W, hmap]
            simpa using hdim2⟩,
            (flatBox_inj F p).mpr ⟨hmap, rfl⟩⟩
        · rintro ⟨⟨W', hW'⟩, rfl⟩
          refine ⟨⟨W'.map W.subtype, ∅, Submodule.map_subtype_le W W', Finset.empty_subset B,
            by rw [Submodule.finrank_map_subtype_eq, hW', Finset.card_empty], rfl⟩, ?_⟩
          simp [extPts_flatBox]
      rw [hbi, Finset.card_image_of_injective _ (fun ⟨W₁, _⟩ ⟨W₂, _⟩ h =>
        Subtype.ext (Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective
          ((flatBox_inj F p).mp h).1)), Finset.card_univ]
    have hA12_card : A12.card =
        Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} * B.card + Nat.choose B.card 2 := by
      have hcard_u := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, hpart, hA20_card] at hcard_u
      omega
    have hsum20 : ∑ H₂ ∈ A20, (G5 F p).c1 ∅ H₂ = (A20.card : ℤ) * t1 (Fintype.card F) := by
      calc ∑ H₂ ∈ A20, (G5 F p).c1 ∅ H₂ = ∑ _H₂ ∈ A20, t1 (Fintype.card F) := by {
            refine Finset.sum_congr rfl fun H₂ hH₂ => ?_
            simp only [A20, Finset.mem_filter, slice_flatBox_of_le_three F p W B (k := 2) (by decide)] at hH₂
            rcases hH₂ with ⟨⟨W₂, B₂, _, _, hdim2, rfl⟩, hB0⟩
            rw [extPts_flatBox] at hB0
            exact (local_rk2_flags F p hdim2).1 (by omega) }
        _ = (A20.card : ℤ) * t1 (Fintype.card F) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsum12 : ∑ H₂ ∈ A12, (G5 F p).c1 ∅ H₂ = (A12.card : ℤ) * 2 := by
      calc ∑ H₂ ∈ A12, (G5 F p).c1 ∅ H₂ = ∑ _H₂ ∈ A12, (2 : ℤ) := by {
            refine Finset.sum_congr rfl fun H₂ hH₂ => ?_
            simp only [A12, Finset.mem_filter, slice_flatBox_of_le_three F p W B (k := 2) (by decide)] at hH₂
            rcases hH₂ with ⟨⟨W₂, B₂, _, _, hdim2, rfl⟩, hBne⟩
            rw [extPts_flatBox] at hBne
            exact (local_rk2_flags F p hdim2).2 (by omega) }
        _ = (A12.card : ℤ) * 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hunion, Finset.sum_union hdisj, hsum20, hsum12, hA20_card, hA12_card]
    push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hW3
    have hB0 : B.card = 0 := by omega
    rw [local_c1_flatBox F p, card_gr_3_1 F hW3, hc2, card_gr_3_2 F hW3, hc12, card_gr_3_2 F hW3, hB0]
    refine ⟨?_, ?_, ?_⟩ <;> (simp [t2, t1]; try ring)
  · intro hW2
    have hB1 : B.card = 1 := by omega
    rw [local_c1_flatBox F p, card_gr_2_1 F hW2, hc2, card_subspace_dim_self F p hW2,
      card_gr_2_1 F hW2, hc12, card_subspace_dim_self F p hW2, card_gr_2_1 F hW2, hB1]
    refine ⟨?_, ?_, ?_⟩ <;> (simp [t1, show Nat.choose 1 2 = 0 by decide]; try ring)
  · intro hW1
    have h01 : Module.finrank F W = 0 ∨ Module.finrank F W = 1 := by omega
    rcases h01 with hW0 | hW1'
    · have hB3 : B.card = 3 := by omega
      rw [local_c1_flatBox F p, card_subspace_lt_zero F p (by omega : Module.finrank F W < 1),
        hc2, card_subspace_lt_zero F p (by omega : Module.finrank F W < 2),
        card_subspace_lt_zero F p (by omega : Module.finrank F W < 1),
        hc12, card_subspace_lt_zero F p (by omega : Module.finrank F W < 2),
        card_subspace_lt_zero F p (by omega : Module.finrank F W < 1), hB3]
      refine ⟨?_, ?_, ?_⟩ <;> (simp [show Nat.choose 3 2 = 3 by decide]; try ring)
    · have hB2 : B.card = 2 := by omega
      rw [local_c1_flatBox F p, card_subspace_dim_self F p hW1',
        hc2, card_subspace_lt_zero F p (by omega : Module.finrank F W < 2),
        card_subspace_dim_self F p hW1',
        hc12, card_subspace_lt_zero F p (by omega : Module.finrank F W < 2),
        card_subspace_dim_self F p hW1', hB2]
      refine ⟨?_, ?_, ?_⟩ <;> (simp [show Nat.choose 2 2 = 1 by decide]; try ring)

/-- Generic formula for all 7 lower-interval flag counts of ANY `flatBox W B` (works for BOTH
coalesced `(4, 1)` AND all uncoalesced `(4, 0), (3, 1), (2, 2), (1, 3), (0, 4)`!). -/
private lemma local_rk4_or_5_flags {W : Submodule F (Ambient F p)} {B : Finset (Ext4 F p)} :
    let d1 : ℤ := (Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} : ℕ)
    let d2 : ℤ := (Fintype.card {W' : Submodule F W // Module.finrank F W' = 2} : ℕ)
    let d3 : ℤ := (Fintype.card {W' : Submodule F W // Module.finrank F W' = 3} : ℕ)
    let b : ℕ := B.card
    let q : ℤ := Fintype.card F
    let A30 : ℤ := d3
    let A21 : ℤ := d2 * b
    let A12 : ℤ := d1 * (Nat.choose b 2 : ℤ) + (Nat.choose b 3 : ℤ)
    (G5 F p).c1 ∅ (flatBox F p W B) = d1 + b ∧
    (G5 F p).c2 ∅ (flatBox F p W B) = d2 + d1 * b + (Nat.choose b 2 : ℤ) ∧
    (G5 F p).c12 ∅ (flatBox F p W B) = d2 * t1 q + 2 * (d1 * b + (Nat.choose b 2 : ℤ)) ∧
    (G5 F p).c3 ∅ (flatBox F p W B) = A30 + A21 + A12 ∧
    (G5 F p).c13 ∅ (flatBox F p W B) = A30 * t2 q + A21 * (q + 2) + A12 * 3 ∧
    (G5 F p).c23 ∅ (flatBox F p W B) = A30 * t2 q + A21 * (q + 2) + A12 * 3 ∧
    (G5 F p).c123 ∅ (flatBox F p W B) = A30 * (t2 q * t1 q) + A21 * (3 * t1 q) + A12 * 6 := by
  intro d1 d2 d3 b q A30 A21 A12
  have hc1 : (G5 F p).c1 ∅ (flatBox F p W B) = d1 + b := local_c1_flatBox F p
  have hc2 : (G5 F p).c2 ∅ (flatBox F p W B) = d2 + d1 * b + (Nat.choose b 2 : ℤ) := by
    rw [FinMatroid.c2, slice2_card_flatBox F p W B]
    push_cast; rfl
  have hc3 : (G5 F p).c3 ∅ (flatBox F p W B) = A30 + A21 + A12 := by
    rw [FinMatroid.c3, slice3_card_flatBox F p W B]
    push_cast; dsimp [A30, A21, A12]; ring
  -- `c12`: split `slice 2` into `extPts = ∅` vs `extPts ≠ ∅` identically to `local_rk3_flags`
  have hc12 : (G5 F p).c12 ∅ (flatBox F p W B) = d2 * t1 q + 2 * (d1 * b + (Nat.choose b 2 : ℤ)) := by
    rw [FinMatroid.c12]
    let S20 := (G5 F p).slice ∅ (flatBox F p W B) 2 |>.filter (fun H₂ => (extPts F p H₂).card = 0)
    let S12 := (G5 F p).slice ∅ (flatBox F p W B) 2 |>.filter (fun H₂ => (extPts F p H₂).card ≠ 0)
    have hdisj : Disjoint S20 S12 := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [S20, S12, Finset.mem_filter] at hx1 hx2; exact hx2.2 hx1.2
    have hunion : (G5 F p).slice ∅ (flatBox F p W B) 2 = S20 ∪ S12 := by
      ext x; simp only [S20, S12, Finset.mem_union, Finset.mem_filter]
      by_cases h : (extPts F p x).card = 0 <;> simp [h]
    have h20_card : S20.card = Fintype.card {W' : Submodule F W // Module.finrank F W' = 2} := by
      have hbi : S20 = Finset.univ.image (fun W' : {W' : Submodule F W // Module.finrank F W' = 2} =>
          flatBox F p (W'.1.map W.subtype) ∅) := by
        ext H'
        simp only [S20, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          slice_flatBox_of_le_three F p W B (k := 2) (by decide)]
        constructor
        · rintro ⟨⟨W', B', hW', _, hdim2, rfl⟩, hB0⟩
          rw [extPts_flatBox, Finset.card_eq_zero] at hB0; subst hB0
          have hmap : (W'.comap W.subtype).map W.subtype = W' :=
            Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW')
          exact ⟨⟨W'.comap W.subtype, by
            rw [← Submodule.finrank_map_subtype_eq W, hmap]
            simpa using hdim2⟩,
            (flatBox_inj F p).mpr ⟨hmap, rfl⟩⟩
        · rintro ⟨⟨W', hW'⟩, rfl⟩
          exact ⟨⟨W'.map W.subtype, ∅, Submodule.map_subtype_le W W', Finset.empty_subset B,
            by rw [Submodule.finrank_map_subtype_eq, hW', Finset.card_empty], rfl⟩,
            by simp [extPts_flatBox]⟩
      rw [hbi, Finset.card_image_of_injective _ (fun ⟨W₁, _⟩ ⟨W₂, _⟩ h =>
        Subtype.ext (Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective
          ((flatBox_inj F p).mp h).1)), Finset.card_univ]
    have h12_card : S12.card =
        Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} * B.card + Nat.choose B.card 2 := by
      have hcu := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, slice2_card_flatBox F p W B, h20_card] at hcu
      omega
    have hsum20 : ∑ H₂ ∈ S20, (G5 F p).c1 ∅ H₂ = (S20.card : ℤ) * t1 q := by
      calc ∑ H₂ ∈ S20, (G5 F p).c1 ∅ H₂ = ∑ _H₂ ∈ S20, t1 q := by {
            refine Finset.sum_congr rfl fun H₂ hH₂ => ?_
            simp only [S20, Finset.mem_filter, slice_flatBox_of_le_three F p W B (k := 2) (by decide)] at hH₂
            rcases hH₂ with ⟨⟨W₂, B₂, _, _, hdim2, rfl⟩, hB0⟩
            rw [extPts_flatBox] at hB0
            exact (local_rk2_flags F p hdim2).1 (by omega) }
        _ = (S20.card : ℤ) * t1 q := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsum12 : ∑ H₂ ∈ S12, (G5 F p).c1 ∅ H₂ = (S12.card : ℤ) * 2 := by
      calc ∑ H₂ ∈ S12, (G5 F p).c1 ∅ H₂ = ∑ _H₂ ∈ S12, (2 : ℤ) := by {
            refine Finset.sum_congr rfl fun H₂ hH₂ => ?_
            simp only [S12, Finset.mem_filter, slice_flatBox_of_le_three F p W B (k := 2) (by decide)] at hH₂
            rcases hH₂ with ⟨⟨W₂, B₂, _, _, hdim2, rfl⟩, hBne⟩
            rw [extPts_flatBox] at hBne
            exact (local_rk2_flags F p hdim2).2 (by omega) }
        _ = (S12.card : ℤ) * 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hunion, Finset.sum_union hdisj, hsum20, hsum12, h20_card, h12_card]
    push_cast; dsimp [d1, d2, b]; ring
  -- `c13`, `c23`, `c123`: partition `slice 3` into `P30` (`|extPts|=0`), `P21` (`|extPts|=1`), `P12` (`2 ≤ |extPts|`)!
  let P30 := (G5 F p).slice ∅ (flatBox F p W B) 3 |>.filter (fun H₃ => (extPts F p H₃).card = 0)
  let P21 := (G5 F p).slice ∅ (flatBox F p W B) 3 |>.filter (fun H₃ => (extPts F p H₃).card = 1)
  let P12 := (G5 F p).slice ∅ (flatBox F p W B) 3 |>.filter (fun H₃ => 2 ≤ (extPts F p H₃).card)
  have hd_30_21 : Disjoint P30 P21 := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [P30, P21, Finset.mem_filter] at h1 h2; omega
  have hd_12 : Disjoint (P30 ∪ P21) P12 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_union, P30, P21, P12, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h0⟩ | ⟨_, h1'⟩ <;> omega
  have hunion3 : (G5 F p).slice ∅ (flatBox F p W B) 3 = P30 ∪ P21 ∪ P12 := by
    ext x
    simp only [Finset.mem_union, P30, P21, P12, Finset.mem_filter]
    constructor
    · intro hx
      have hcases : (extPts F p x).card = 0 ∨ (extPts F p x).card = 1 ∨ 2 ≤ (extPts F p x).card := by omega
      rcases hcases with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hP30_card : P30.card = Fintype.card {W' : Submodule F W // Module.finrank F W' = 3} := by
    have hbi : P30 = Finset.univ.image (fun W' : {W' : Submodule F W // Module.finrank F W' = 3} =>
        flatBox F p (W'.1.map W.subtype) ∅) := by
      ext H'
      simp only [P30, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        slice_flatBox_of_le_three F p W B (k := 3) (by decide)]
      constructor
      · rintro ⟨⟨W', B', hW', _, hdim3, rfl⟩, hB0⟩
        rw [extPts_flatBox, Finset.card_eq_zero] at hB0; subst hB0
        have hmap : (W'.comap W.subtype).map W.subtype = W' :=
          Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW')
        exact ⟨⟨W'.comap W.subtype, by
          rw [← Submodule.finrank_map_subtype_eq W, hmap]
          simpa using hdim3⟩,
          (flatBox_inj F p).mpr ⟨hmap, rfl⟩⟩
      · rintro ⟨⟨W', hW'⟩, rfl⟩
        exact ⟨⟨W'.map W.subtype, ∅, Submodule.map_subtype_le W W', Finset.empty_subset B,
          by rw [Submodule.finrank_map_subtype_eq, hW', Finset.card_empty], rfl⟩,
          by simp [extPts_flatBox]⟩
    rw [hbi, Finset.card_image_of_injective _ (fun ⟨W₁, _⟩ ⟨W₂, _⟩ h =>
      Subtype.ext (Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective
        ((flatBox_inj F p).mp h).1)), Finset.card_univ]
  have hP21_card : P21.card = Fintype.card {W' : Submodule F W // Module.finrank F W' = 2} * B.card := by
    have hbi : P21 = (Finset.univ ×ˢ B.powersetCard 1).image
        (fun pair : {W' : Submodule F W // Module.finrank F W' = 2} × Finset (Ext4 F p) =>
          flatBox F p (pair.1.1.map W.subtype) pair.2) := by
      ext H'
      simp only [P21, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        Finset.mem_powersetCard, true_and, slice_flatBox_of_le_three F p W B (k := 3) (by decide)]
      constructor
      · rintro ⟨⟨W', B', hW', hB', hdim3, rfl⟩, hB1⟩
        rw [extPts_flatBox] at hB1
        have hmap : (W'.comap W.subtype).map W.subtype = W' :=
          Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hW')
        exact ⟨⟨⟨W'.comap W.subtype, by rw [← Submodule.finrank_map_subtype_eq W, hmap]; omega⟩, B'⟩,
          ⟨hB', hB1⟩, (flatBox_inj F p).mpr ⟨hmap, rfl⟩⟩
      · rintro ⟨⟨⟨W', hW'⟩, B'⟩, ⟨hB', hB1⟩, rfl⟩
        exact ⟨⟨W'.map W.subtype, B', Submodule.map_subtype_le W W', hB',
          by rw [Submodule.finrank_map_subtype_eq, hW', hB1], rfl⟩,
          by rw [extPts_flatBox, hB1]⟩
    rw [hbi, Finset.card_image_of_injective _ (fun ⟨⟨W₁, _⟩, B₁⟩ ⟨⟨W₂, _⟩, B₂⟩ h => by
      have hh := (flatBox_inj F p).mp h
      exact Prod.ext
        (Subtype.ext (Submodule.map_injective_of_injective (f := W.subtype) Subtype.val_injective hh.1))
        hh.2), Finset.card_product, Finset.card_univ, Finset.card_powersetCard, Nat.choose_one_right]
  have hP12_card : P12.card =
      Fintype.card {W' : Submodule F W // Module.finrank F W' = 1} * Nat.choose B.card 2 +
      Nat.choose B.card 3 := by
    have hcu := congrArg Finset.card hunion3
    rw [Finset.card_union_of_disjoint hd_12, Finset.card_union_of_disjoint hd_30_21,
      slice3_card_flatBox F p W B, hP30_card, hP21_card] at hcu
    omega
  have hfold : ∀ (g : Finset (Ground F p) → ℤ) (v30 v21 v12 : ℤ),
      (∀ H₃ ∈ P30, g H₃ = v30) → (∀ H₃ ∈ P21, g H₃ = v21) → (∀ H₃ ∈ P12, g H₃ = v12) →
      ∑ H₃ ∈ (G5 F p).slice ∅ (flatBox F p W B) 3, g H₃ = A30 * v30 + A21 * v21 + A12 * v12 := by
    intro g v30 v21 v12 h30 h21 h12
    rw [hunion3, Finset.sum_union hd_12, Finset.sum_union hd_30_21]
    have s30 : ∑ H₃ ∈ P30, g H₃ = (P30.card : ℤ) * v30 := by
      rw [Finset.sum_congr rfl h30]; simp [Finset.sum_const, nsmul_eq_mul]
    have s21 : ∑ H₃ ∈ P21, g H₃ = (P21.card : ℤ) * v21 := by
      rw [Finset.sum_congr rfl h21]; simp [Finset.sum_const, nsmul_eq_mul]
    have s12 : ∑ H₃ ∈ P12, g H₃ = (P12.card : ℤ) * v12 := by
      rw [Finset.sum_congr rfl h12]; simp [Finset.sum_const, nsmul_eq_mul]
    rw [s30, s21, s12, hP30_card, hP21_card, hP12_card]
    push_cast; rfl
  refine ⟨hc1, hc2, hc12, hc3, ?_, ?_, ?_⟩
  · rw [FinMatroid.c13]
    refine hfold _ (t2 q) (q + 2) 3 ?_ ?_ ?_
    · intro H₃ hH₃
      simp only [P30, Finset.mem_filter, slice_flatBox_of_le_three F p W B (k := 3) (by decide)] at hH₃
      rcases hH₃ with ⟨⟨W₃, B₃, _, _, hdim3, rfl⟩, hB0⟩
      rw [extPts_flatBox] at hB0
      exact ((local_rk3_flags F p hdim3).1 (by omega)).1
    · intro H₃ hH₃
      simp only [P21, Finset.mem_filter, slice_flatBox_of_le_three F p W B (k := 3) (by decide)] at hH₃
      rcases hH₃ with ⟨⟨W₃, B₃, _, _, hdim3, rfl⟩, hB1⟩
      rw [extPts_flatBox] at hB1
      exact ((local_rk3_flags F p hdim3).2.1 (by omega)).1
    · intro H₃ hH₃
      simp only [P12, Finset.mem_filter, slice_flatBox_of_le_three F p W B (k := 3) (by decide)] at hH₃
      rcases hH₃ with ⟨⟨W₃, B₃, _, _, hdim3, rfl⟩, hB2⟩
      rw [extPts_flatBox] at hB2
      exact ((local_rk3_flags F p hdim3).2.2 (by omega)).1
  · rw [FinMatroid.c23]
    refine hfold _ (t2 q) (q + 2) 3 ?_ ?_ ?_
    · intro H₃ hH₃
      simp only [P30, Finset.mem_filter, slice_flatBox_of_le_three F p W B (k := 3) (by decide)] at hH₃
      rcases hH₃ with ⟨⟨W₃, B₃, _, _, hdim3, rfl⟩, hB0⟩
      rw [extPts_flatBox] at hB0
      exact ((local_rk3_flags F p hdim3).1 (by omega)).2.1
    · intro H₃ hH₃
      simp only [P21, Finset.mem_filter, slice_flatBox_of_le_three F p W B (k := 3) (by decide)] at hH₃
      rcases hH₃ with ⟨⟨W₃, B₃, _, _, hdim3, rfl⟩, hB1⟩
      rw [extPts_flatBox] at hB1
      exact ((local_rk3_flags F p hdim3).2.1 (by omega)).2.1
    · intro H₃ hH₃
      simp only [P12, Finset.mem_filter, slice_flatBox_of_le_three F p W B (k := 3) (by decide)] at hH₃
      rcases hH₃ with ⟨⟨W₃, B₃, _, _, hdim3, rfl⟩, hB2⟩
      rw [extPts_flatBox] at hB2
      exact ((local_rk3_flags F p hdim3).2.2 (by omega)).2.1
  · rw [FinMatroid.c123]
    refine hfold _ (t2 q * t1 q) (3 * t1 q) 6 ?_ ?_ ?_
    · intro H₃ hH₃
      simp only [P30, Finset.mem_filter, slice_flatBox_of_le_three F p W B (k := 3) (by decide)] at hH₃
      rcases hH₃ with ⟨⟨W₃, B₃, _, _, hdim3, rfl⟩, hB0⟩
      rw [extPts_flatBox] at hB0
      exact ((local_rk3_flags F p hdim3).1 (by omega)).2.2
    · intro H₃ hH₃
      simp only [P21, Finset.mem_filter, slice_flatBox_of_le_three F p W B (k := 3) (by decide)] at hH₃
      rcases hH₃ with ⟨⟨W₃, B₃, _, _, hdim3, rfl⟩, hB1⟩
      rw [extPts_flatBox] at hB1
      exact ((local_rk3_flags F p hdim3).2.1 (by omega)).2.2
    · intro H₃ hH₃
      simp only [P12, Finset.mem_filter, slice_flatBox_of_le_three F p W B (k := 3) (by decide)] at hH₃
      rcases hH₃ with ⟨⟨W₃, B₃, _, _, hdim3, rfl⟩, hB2⟩
      rw [extPts_flatBox] at hB2
      exact ((local_rk3_flags F p hdim3).2.2 (by omega)).2.2

/-! #### 7b. Ambient `G5` Low Flag Counts (`rk ≤ 3`) -/

/-- Exact `24`-scaled low flag `f`-vector entries (`rk ≤ 3`) of `G5 F p`. -/
theorem G5_low_flags (hq : 16 ≤ Fintype.card F) :
    24 * (G5 F p).c1 ∅ Finset.univ = f1_24 (Fintype.card F) ∧
    24 * (G5 F p).c2 ∅ Finset.univ = f2_24 (Fintype.card F) ∧
    24 * (G5 F p).c12 ∅ Finset.univ = f12_24 (Fintype.card F) ∧
    24 * (G5 F p).c3 ∅ Finset.univ = f3_24 (Fintype.card F) ∧
    24 * (G5 F p).c13 ∅ Finset.univ = f13_24 (Fintype.card F) ∧
    24 * (G5 F p).c23 ∅ Finset.univ = f23_24 (Fintype.card F) ∧
    24 * (G5 F p).c123 ∅ Finset.univ = f123_24 (Fintype.card F) := by
  have huniv : (Finset.univ : Finset (Ground F p)) =
      flatBox F p (⊤ : Submodule F (Ambient F p)) (Finset.univ : Finset (Ext4 F p)) := by
    ext x; cases x <;> simp
  have card_sub_top : ∀ r : ℕ,
      Fintype.card {W' : Submodule F (⊤ : Submodule F (Ambient F p)) // Module.finrank F W' = r} =
      Fintype.card {W' : Submodule F (Ambient F p) // Module.finrank F W' = r} := fun r => by
    rw [← card_submodule_le_eq F (⊤ : Submodule F (Ambient F p)) r]
    exact Fintype.card_congr
      { toFun := fun ⟨W', _, hW'⟩ => ⟨W', hW'⟩
        invFun := fun ⟨W', hW'⟩ => ⟨W', le_top, hW'⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hflags := local_rk4_or_5_flags F p (W := ⊤) (B := Finset.univ)
  dsimp only at hflags
  rw [← huniv] at hflags
  rw [card_sub_top 1, card_sub_top 2, card_sub_top 3,
    Finset.card_univ, card_ext4 F p] at hflags
  have h81 := card_gr_8_1 F (finrank_ambient F p)
  have h82 := card_gr_8_2 F (finrank_ambient F p)
  have h83 := card_gr_8_3 F (finrank_ambient F p)
  have hm : (Fintype.card F) ^ 4 ≥ 16 := by
    have : 16 ^ 4 ≤ (Fintype.card F) ^ 4 := Nat.pow_le_pow_left hq 4
    omega
  have hc2m := c2_int ((Fintype.card F) ^ 4) (by omega)
  have hc3m := c3_int ((Fintype.card F) ^ 4) (by omega)
  rcases hflags with ⟨hc1, hc2, hc12, hc3, hc13, hc23, hc123⟩
  rw [h81] at hc1 hc2 hc12 hc3 hc13 hc23 hc123
  rw [h82] at hc2 hc12 hc3 hc13 hc23 hc123
  rw [h83] at hc3 hc13 hc23 hc123
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc1]; unfold f1_24 m0; push_cast; ring
  · have hmul := congrArg (fun z : ℤ => 24 * z) hc2
    push_cast at hmul
    rw [hmul]; unfold f2_24 c2_24 m0
    calc 24 * (N2 (Fintype.card F) + N1 (Fintype.card F) * (Fintype.card F : ℤ) ^ 4 +
          ↑(Nat.choose (Fintype.card F ^ 4) 2))
        = 24 * (N2 (Fintype.card F) + (Fintype.card F : ℤ) ^ 4 * N1 (Fintype.card F)) +
          24 * ↑(Nat.choose (Fintype.card F ^ 4) 2) := by ring
      _ = _ := by rw [hc2m]; push_cast; ring
  · have hmul := congrArg (fun z : ℤ => 24 * z) hc12
    push_cast at hmul
    rw [hmul]; unfold f12_24 c2_24 m0
    calc 24 * (N2 (Fintype.card F) * t1 (Fintype.card F) +
          2 * (N1 (Fintype.card F) * (Fintype.card F : ℤ) ^ 4 + ↑(Nat.choose (Fintype.card F ^ 4) 2)))
        = 24 * (N2 (Fintype.card F) * t1 (Fintype.card F) +
          2 * N1 (Fintype.card F) * (Fintype.card F : ℤ) ^ 4) +
          2 * (24 * ↑(Nat.choose (Fintype.card F ^ 4) 2)) := by ring
      _ = _ := by rw [hc2m]; push_cast; ring
  · have hmul := congrArg (fun z : ℤ => 24 * z) hc3
    push_cast at hmul
    rw [hmul]; unfold f3_24 r3_b3_24 c2_24 c3_24 m0
    calc 24 * (N3 (Fintype.card F) + N2 (Fintype.card F) * (Fintype.card F : ℤ) ^ 4 +
          (N1 (Fintype.card F) * ↑(Nat.choose (Fintype.card F ^ 4) 2) + ↑(Nat.choose (Fintype.card F ^ 4) 3)))
        = 24 * (N3 (Fintype.card F) + (Fintype.card F : ℤ) ^ 4 * N2 (Fintype.card F)) +
          N1 (Fintype.card F) * (24 * ↑(Nat.choose (Fintype.card F ^ 4) 2)) +
          24 * ↑(Nat.choose (Fintype.card F ^ 4) 3) := by ring
      _ = _ := by rw [hc2m, hc3m]; push_cast; ring
  · have hmul := congrArg (fun z : ℤ => 24 * z) hc13
    push_cast at hmul
    rw [hmul]; unfold f13_24 r3_b3_24 c2_24 c3_24 m0
    calc 24 * (N3 (Fintype.card F) * t2 (Fintype.card F) +
          N2 (Fintype.card F) * (Fintype.card F : ℤ) ^ 4 * ((Fintype.card F : ℤ) + 2) +
          (N1 (Fintype.card F) * ↑(Nat.choose (Fintype.card F ^ 4) 2) +
            ↑(Nat.choose (Fintype.card F ^ 4) 3)) * 3)
        = 24 * (N3 (Fintype.card F) * t2 (Fintype.card F) +
            (Fintype.card F : ℤ) ^ 4 * N2 (Fintype.card F) * ((Fintype.card F : ℤ) + 2)) +
          3 * (N1 (Fintype.card F) * (24 * ↑(Nat.choose (Fintype.card F ^ 4) 2)) +
            24 * ↑(Nat.choose (Fintype.card F ^ 4) 3)) := by ring
      _ = _ := by rw [hc2m, hc3m]; push_cast; ring
  · have hmul := congrArg (fun z : ℤ => 24 * z) hc23
    push_cast at hmul
    rw [hmul]; unfold f23_24 r3_b3_24 c2_24 c3_24 m0
    calc 24 * (N3 (Fintype.card F) * t2 (Fintype.card F) +
          N2 (Fintype.card F) * (Fintype.card F : ℤ) ^ 4 * ((Fintype.card F : ℤ) + 2) +
          (N1 (Fintype.card F) * ↑(Nat.choose (Fintype.card F ^ 4) 2) +
            ↑(Nat.choose (Fintype.card F ^ 4) 3)) * 3)
        = 24 * (N3 (Fintype.card F) * t2 (Fintype.card F) +
            (Fintype.card F : ℤ) ^ 4 * N2 (Fintype.card F) * ((Fintype.card F : ℤ) + 2)) +
          3 * (N1 (Fintype.card F) * (24 * ↑(Nat.choose (Fintype.card F ^ 4) 2)) +
            24 * ↑(Nat.choose (Fintype.card F ^ 4) 3)) := by ring
      _ = _ := by rw [hc2m, hc3m]; push_cast; ring
  · have hmul := congrArg (fun z : ℤ => 24 * z) hc123
    push_cast at hmul
    rw [hmul]; unfold f123_24 r3_b3_24 c2_24 c3_24 m0
    calc 24 * (N3 (Fintype.card F) * (t2 (Fintype.card F) * t1 (Fintype.card F)) +
          N2 (Fintype.card F) * (Fintype.card F : ℤ) ^ 4 * (3 * t1 (Fintype.card F)) +
          (N1 (Fintype.card F) * ↑(Nat.choose (Fintype.card F ^ 4) 2) +
            ↑(Nat.choose (Fintype.card F ^ 4) 3)) * 6)
        = 24 * (N3 (Fintype.card F) * t2 (Fintype.card F) * t1 (Fintype.card F) +
            (Fintype.card F : ℤ) ^ 4 * N2 (Fintype.card F) * 3 * t1 (Fintype.card F)) +
          6 * (N1 (Fintype.card F) * (24 * ↑(Nat.choose (Fintype.card F ^ 4) 2)) +
            24 * ↑(Nat.choose (Fintype.card F ^ 4) 3)) := by ring
      _ = _ := by rw [hc2m, hc3m]; push_cast; ring

/-! #### 7c. Rank-4 Hyperplane Partition (`flatsB, N, P2e, L2e, B4`), `G5_high_flags`, and `G5_Q_coeffs` -/

private noncomputable def flatsB : Finset (Finset (Ground F p)) :=
  ((G5 F p).slice ∅ Finset.univ 4).filter (fun H => IsCoalesced F p H)

private noncomputable def flatsN : Finset (Finset (Ground F p)) :=
  ((G5 F p).slice ∅ Finset.univ 4).filter (fun H => ¬ IsCoalesced F p H ∧ (extPts F p H).card = 0)

private noncomputable def flatsP2e : Finset (Finset (Ground F p)) :=
  ((G5 F p).slice ∅ Finset.univ 4).filter (fun H => ¬ IsCoalesced F p H ∧ (extPts F p H).card = 1)

private noncomputable def flatsL2e : Finset (Finset (Ground F p)) :=
  ((G5 F p).slice ∅ Finset.univ 4).filter (fun H => ¬ IsCoalesced F p H ∧ (extPts F p H).card = 2)

private noncomputable def flatsB4 : Finset (Finset (Ground F p)) :=
  ((G5 F p).slice ∅ Finset.univ 4).filter (fun H => ¬ IsCoalesced F p H ∧ 3 ≤ (extPts F p H).card)

private lemma slice4_eq_union :
    (G5 F p).slice ∅ Finset.univ 4 =
      flatsB F p ∪ flatsN F p ∪ flatsP2e F p ∪ flatsL2e F p ∪ flatsB4 F p := by
  ext H
  simp only [Finset.mem_union, flatsB, flatsN, flatsP2e, flatsL2e, flatsB4, Finset.mem_filter]
  constructor
  · intro hH
    by_cases hc : IsCoalesced F p H
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hH, hc⟩)))
    · have hcases : (extPts F p H).card = 0 ∨ (extPts F p H).card = 1 ∨
          (extPts F p H).card = 2 ∨ 3 ≤ (extPts F p H).card := by omega
      rcases hcases with h0 | h1 | h2 | h3
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hH, hc, h0⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨hH, hc, h1⟩))
      · exact Or.inl (Or.inr ⟨hH, hc, h2⟩)
      · exact Or.inr ⟨hH, hc, h3⟩
  · rintro ((((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h

private lemma disj_flatsB_N : Disjoint (flatsB F p) (flatsN F p) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  simp only [flatsB, flatsN, Finset.mem_filter] at hx1 hx2
  exact hx2.2.1 hx1.2

private lemma disj_flatsBN_P2e : Disjoint (flatsB F p ∪ flatsN F p) (flatsP2e F p) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  simp only [Finset.mem_union, flatsB, flatsN, flatsP2e, Finset.mem_filter] at hx1 hx2
  rcases hx1 with ⟨_, hc⟩ | ⟨_, _, h0⟩
  · exact hx2.2.1 hc
  · omega

private lemma disj_flatsBNP_L2e :
    Disjoint (flatsB F p ∪ flatsN F p ∪ flatsP2e F p) (flatsL2e F p) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  simp only [Finset.mem_union, flatsB, flatsN, flatsP2e, flatsL2e, Finset.mem_filter] at hx1 hx2
  rcases hx1 with (⟨_, hc⟩ | ⟨_, _, h0⟩) | ⟨_, _, h1⟩
  · exact hx2.2.1 hc
  · omega
  · omega

private lemma disj_flatsBNPL_B4 :
    Disjoint (flatsB F p ∪ flatsN F p ∪ flatsP2e F p ∪ flatsL2e F p) (flatsB4 F p) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  simp only [Finset.mem_union, flatsB, flatsN, flatsP2e, flatsL2e, flatsB4, Finset.mem_filter] at hx1 hx2
  rcases hx1 with ((⟨_, hc⟩ | ⟨_, _, h0⟩) | ⟨_, _, h1⟩) | ⟨_, _, h2⟩
  · exact hx2.2.1 hc
  · omega
  · omega
  · omega

private lemma mem_flatsB_iff {H : Finset (Ground F p)} :
    H ∈ flatsB F p ↔ ∃ L : Ext4 F p →ₗ[F] Ext4 F p, H = coalescedFlat F p L := by
  simp only [flatsB, Finset.mem_filter, slice4_mem_iff F p]
  constructor
  · rintro ⟨(⟨L, rfl⟩ | ⟨W, B, hdim, _, rfl⟩), hc⟩
    · exact ⟨L, rfl⟩
    · have h5 := hc.1
      rw [rk0, uRank_flatBox, hdim] at h5
      omega
  · rintro ⟨L, rfl⟩
    exact ⟨Or.inl ⟨L, rfl⟩, isCoalesced_coalescedFlat F p L⟩

private lemma card_flatsB_24 :
    (24 : ℤ) * ((flatsB F p).card : ℤ) = cB_24 (Fintype.card F) := by
  have heq : flatsB F p = Finset.univ.image (coalescedFlat F p) := by
    ext H
    rw [mem_flatsB_iff, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    exact ⟨fun ⟨L, h⟩ => ⟨L, h.symm⟩, fun ⟨L, h⟩ => ⟨L, h.symm⟩⟩
  rw [heq, Finset.card_image_of_injective _ (coalescedFlat_injective F p),
    Finset.card_univ, card_end_ext4 F p]
  unfold cB_24
  push_cast
  ring

private lemma local_flags_B {H : Finset (Ground F p)} (hH : H ∈ flatsB F p) :
    (G5 F p).c1 ∅ H = t3 (Fintype.card F) + 1 ∧
    (G5 F p).c2 ∅ H = l3 (Fintype.card F) + t3 (Fintype.card F) ∧
    (G5 F p).c12 ∅ H = l3 (Fintype.card F) * t1 (Fintype.card F) + 2 * t3 (Fintype.card F) ∧
    (G5 F p).c3 ∅ H = t3 (Fintype.card F) + l3 (Fintype.card F) ∧
    (G5 F p).c13 ∅ H = t3 (Fintype.card F) * t2 (Fintype.card F) +
      l3 (Fintype.card F) * ((Fintype.card F : ℤ) + 2) ∧
    (G5 F p).c23 ∅ H = t3 (Fintype.card F) * t2 (Fintype.card F) +
      l3 (Fintype.card F) * ((Fintype.card F : ℤ) + 2) ∧
    (G5 F p).c123 ∅ H = t3 (Fintype.card F) * t2 (Fintype.card F) * t1 (Fintype.card F) +
      l3 (Fintype.card F) * 3 * t1 (Fintype.card F) := by
  obtain ⟨L, rfl⟩ := (mem_flatsB_iff F p).mp hH
  have hf := local_rk4_or_5_flags F p (W := graphSub F p L) (B := {cosetOf F p L})
  dsimp only at hf
  rw [card_gr_4_1 F (finrank_graphSub F p L), card_gr_4_2 F (finrank_graphSub F p L),
    card_gr_4_3 F (finrank_graphSub F p L), Finset.card_singleton] at hf
  rcases hf with ⟨h1, h2, h12, h3, h13, h23, h123⟩
  simp only [Nat.cast_one, show Nat.choose 1 2 = 0 by decide, show Nat.choose 1 3 = 0 by decide,
    Nat.cast_zero, mul_zero, add_zero] at h1 h2 h12 h3 h13 h23 h123
  unfold coalescedFlat
  refine ⟨by rw [h1]; try ring, by rw [h2]; try ring, by rw [h12]; try ring, by rw [h3]; try ring,
    by rw [h13]; try ring, by rw [h23]; try ring, by rw [h123]; try ring⟩

private lemma mem_flatsN_iff {H : Finset (Ground F p)} :
    H ∈ flatsN F p ↔
      ∃ W : Submodule F (Ambient F p), Module.finrank F W = 4 ∧
        (¬ ∃ L : Ext4 F p →ₗ[F] Ext4 F p, W = graphSub F p L) ∧ H = flatBox F p W ∅ := by
  simp only [flatsN, Finset.mem_filter, slice4_mem_iff F p]
  constructor
  · rintro ⟨(⟨L, rfl⟩ | ⟨W, B, hdim, hno, rfl⟩), hnc, hcard⟩
    · exact False.elim (hnc (isCoalesced_coalescedFlat F p L))
    · rw [extPts_flatBox, Finset.card_eq_zero] at hcard
      subst hcard
      refine ⟨W, by simpa using hdim, ?_, rfl⟩
      rintro ⟨L, rfl⟩
      exact hno ⟨L, le_rfl, Finset.empty_subset _⟩
  · rintro ⟨W, hW4, hnoG, rfl⟩
    have hno : ¬ ∃ L, W ≤ graphSub F p L ∧ (∅ : Finset (Ext4 F p)) ⊆ {cosetOf F p L} := by
      rintro ⟨L, hWL, _⟩
      exact hnoG ⟨L, Submodule.eq_of_le_of_finrank_eq hWL (by rw [hW4, finrank_graphSub])⟩
    have hnc : ¬ IsCoalesced F p (flatBox F p W ∅) := fun hc => by
      have h5 := hc.1
      rw [rk0, uRank_flatBox, hW4, Finset.card_empty] at h5
      omega
    exact ⟨Or.inr ⟨W, ∅, by simp [hW4], hno, rfl⟩, hnc, by simp [extPts_flatBox]⟩

private lemma card_flatsN_24 :
    (24 : ℤ) * ((flatsN F p).card : ℤ) = cN_24 (Fintype.card F) := by
  let S40_all := Finset.univ.image
    (fun W : {W : Submodule F (Ambient F p) // Module.finrank F W = 4} => flatBox F p W.1 ∅)
  let S40_bad := Finset.univ.image
    (fun L : Ext4 F p →ₗ[F] Ext4 F p => flatBox F p (graphSub F p L) ∅)
  have hunion : S40_all = flatsN F p ∪ S40_bad := by
    ext H
    simp only [S40_all, S40_bad, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      mem_flatsN_iff F p]
    constructor
    · rintro ⟨⟨W, hW4⟩, rfl⟩
      by_cases hG : ∃ L, W = graphSub F p L
      · obtain ⟨L, rfl⟩ := hG
        exact Or.inr ⟨L, rfl⟩
      · exact Or.inl ⟨W, hW4, hG, rfl⟩
    · rintro (⟨W, hW4, _, rfl⟩ | ⟨L, rfl⟩)
      · exact ⟨⟨W, hW4⟩, rfl⟩
      · exact ⟨⟨graphSub F p L, finrank_graphSub F p L⟩, rfl⟩
  have hdisj : Disjoint (flatsN F p) S40_bad := by
    rw [Finset.disjoint_left]
    intro H h1 h2
    obtain ⟨W, _, hnoG, rfl⟩ := (mem_flatsN_iff F p).mp h1
    simp only [S40_bad, Finset.mem_image, Finset.mem_univ, true_and] at h2
    obtain ⟨L, hL⟩ := h2
    exact hnoG ⟨L, ((flatBox_inj F p).mp hL).1.symm⟩
  have hinj_all : Function.Injective
      (fun W : {W : Submodule F (Ambient F p) // Module.finrank F W = 4} => flatBox F p W.1 ∅) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h => Subtype.ext ((flatBox_inj F p).mp h).1
  have hinj_bad : Function.Injective
      (fun L : Ext4 F p →ₗ[F] Ext4 F p => flatBox F p (graphSub F p L) ∅) :=
    fun _ _ h => graphSub_injective F p ((flatBox_inj F p).mp h).1
  have hcard_all : (S40_all.card : ℤ) = N4 (Fintype.card F) := by
    rw [Finset.card_image_of_injective _ hinj_all, Finset.card_univ,
      card_gr_8_4 F (finrank_ambient F p)]
  have hcard_bad : (S40_bad.card : ℤ) = (Fintype.card F : ℤ) ^ 16 := by
    rw [Finset.card_image_of_injective _ hinj_bad, Finset.card_univ, card_end_ext4 F p]
    push_cast; rfl
  have hcu := congrArg (fun s : Finset (Finset (Ground F p)) => (s.card : ℤ)) hunion
  rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, hcard_all, hcard_bad] at hcu
  unfold cN_24
  linarith

private lemma local_flags_N {H : Finset (Ground F p)} (hH : H ∈ flatsN F p) :
    (G5 F p).c1 ∅ H = t3 (Fintype.card F) ∧
    (G5 F p).c2 ∅ H = l3 (Fintype.card F) ∧
    (G5 F p).c12 ∅ H = l3 (Fintype.card F) * t1 (Fintype.card F) ∧
    (G5 F p).c3 ∅ H = t3 (Fintype.card F) ∧
    (G5 F p).c13 ∅ H = t3 (Fintype.card F) * t2 (Fintype.card F) ∧
    (G5 F p).c23 ∅ H = t3 (Fintype.card F) * t2 (Fintype.card F) ∧
    (G5 F p).c123 ∅ H = t3 (Fintype.card F) * t2 (Fintype.card F) * t1 (Fintype.card F) := by
  obtain ⟨W, hW4, _, rfl⟩ := (mem_flatsN_iff F p).mp hH
  have hf := local_rk4_or_5_flags F p (W := W) (B := ∅)
  dsimp only at hf
  rw [card_gr_4_1 F hW4, card_gr_4_2 F hW4, card_gr_4_3 F hW4, Finset.card_empty] at hf
  rcases hf with ⟨h1, h2, h12, h3, h13, h23, h123⟩
  simp only [Nat.cast_zero, show Nat.choose 0 2 = 0 by decide,
    show Nat.choose 0 3 = 0 by decide] at h1 h2 h12 h3 h13 h23 h123
  refine ⟨by rw [h1]; try ring, by rw [h2]; try ring, by rw [h12]; try ring, by rw [h3]; try ring,
    by rw [h13]; try ring, by rw [h23]; try ring, by rw [h123]; try ring⟩

private lemma mem_flatsP2e_iff {H : Finset (Ground F p)} :
    H ∈ flatsP2e F p ↔
      ∃ W : Submodule F (Ambient F p), ∃ α : Ext4 F p,
        Module.finrank F W = 3 ∧
        (¬ ∃ L : Ext4 F p →ₗ[F] Ext4 F p, W ≤ graphSub F p L ∧ α = cosetOf F p L) ∧
        H = flatBox F p W {α} := by
  simp only [flatsP2e, Finset.mem_filter, slice4_mem_iff F p]
  constructor
  · rintro ⟨(⟨L, rfl⟩ | ⟨W, B, hdim, hno, rfl⟩), hnc, hcard⟩
    · exact False.elim (hnc (isCoalesced_coalescedFlat F p L))
    · rw [extPts_flatBox, Finset.card_eq_one] at hcard
      obtain ⟨α, rfl⟩ := hcard
      rw [Finset.card_singleton] at hdim
      refine ⟨W, α, by omega, ?_, rfl⟩
      rintro ⟨L, hWL, rfl⟩
      exact hno ⟨L, hWL, Finset.Subset.rfl⟩
  · rintro ⟨W, α, hW3, hnoA, rfl⟩
    have hno : ¬ ∃ L, W ≤ graphSub F p L ∧ ({α} : Finset (Ext4 F p)) ⊆ {cosetOf F p L} := by
      rintro ⟨L, hWL, hsub⟩
      exact hnoA ⟨L, hWL, Finset.mem_singleton.mp (hsub (Finset.mem_singleton_self α))⟩
    have hnc : ¬ IsCoalesced F p (flatBox F p W {α}) := fun hc => by
      have h5 := hc.1
      rw [rk0, uRank_flatBox, hW3, Finset.card_singleton] at h5
      omega
    exact ⟨Or.inr ⟨W, {α}, by simp [hW3], hno, rfl⟩, hnc, by simp [extPts_flatBox]⟩

private lemma card_flatsP2e_24 :
    (24 : ℤ) * ((flatsP2e F p).card : ℤ) = cP2e_24 (Fintype.card F) := by
  let S31_all := Finset.univ.image
    (fun q : {W : Submodule F (Ambient F p) // Module.finrank F W = 3} × Ext4 F p =>
      flatBox F p q.1.1 {q.2})
  let bad3 : (Ext4 F p →ₗ[F] Ext4 F p) → Finset (Finset (Ground F p)) := fun L =>
    Finset.univ.image (fun W : {W' : Submodule F (graphSub F p L) // Module.finrank F W' = 3} =>
      flatBox F p (W.1.map (graphSub F p L).subtype) {cosetOf F p L})
  let S31_bad := Finset.univ.biUnion bad3
  have hunion : S31_all = flatsP2e F p ∪ S31_bad := by
    ext H
    simp only [S31_all, S31_bad, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
      Finset.mem_univ, true_and, mem_flatsP2e_iff F p]
    constructor
    · rintro ⟨⟨⟨W, hW3⟩, α⟩, rfl⟩
      by_cases hG : ∃ L : Ext4 F p →ₗ[F] Ext4 F p, W ≤ graphSub F p L ∧ α = cosetOf F p L
      · obtain ⟨L, hWL, rfl⟩ := hG
        right
        refine ⟨L, ?_⟩
        simp only [bad3, Finset.mem_image, Finset.mem_univ, true_and]
        have hmap : (W.comap (graphSub F p L).subtype).map (graphSub F p L).subtype = W :=
          Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hWL)
        refine ⟨⟨W.comap (graphSub F p L).subtype, ?_⟩, ?_⟩
        · rw [← Submodule.finrank_map_subtype_eq (graphSub F p L), hmap]; exact hW3
        · exact (flatBox_inj F p).mpr ⟨hmap, rfl⟩
      · exact Or.inl ⟨W, α, hW3, hG, rfl⟩
    · rintro (⟨W, α, hW3, _, rfl⟩ | ⟨L, hL⟩)
      · exact ⟨⟨⟨W, hW3⟩, α⟩, rfl⟩
      · simp only [bad3, Finset.mem_image, Finset.mem_univ, true_and] at hL
        obtain ⟨⟨W', hW'⟩, rfl⟩ := hL
        exact ⟨⟨⟨W'.map (graphSub F p L).subtype,
          by rw [Submodule.finrank_map_subtype_eq, hW']⟩, cosetOf F p L⟩, rfl⟩
  have hdisj : Disjoint (flatsP2e F p) S31_bad := by
    rw [Finset.disjoint_left]
    intro H h1 h2
    obtain ⟨W, α, _, hnoA, rfl⟩ := (mem_flatsP2e_iff F p).mp h1
    simp only [S31_bad, bad3, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at h2
    obtain ⟨L, ⟨W', _⟩, hW'⟩ := h2
    have hfb := (flatBox_inj F p).mp hW'
    have hWL : W ≤ graphSub F p L := by
      rw [← hfb.1]
      exact Submodule.map_subtype_le _ _
    have hcos : α = cosetOf F p L := Finset.singleton_injective hfb.2.symm
    exact hnoA ⟨L, hWL, hcos⟩
  have hinj_all : Function.Injective
      (fun q : {W : Submodule F (Ambient F p) // Module.finrank F W = 3} × Ext4 F p =>
        flatBox F p q.1.1 {q.2}) := fun ⟨⟨W₁, _⟩, α₁⟩ ⟨⟨W₂, _⟩, α₂⟩ h => by
    have hfb := (flatBox_inj F p).mp h
    exact Prod.ext (Subtype.ext hfb.1) (Finset.singleton_injective hfb.2)
  have hcard_all : (S31_all.card : ℤ) = (Fintype.card F : ℤ) ^ 4 * N3 (Fintype.card F) := by
    rw [Finset.card_image_of_injective _ hinj_all, Finset.card_univ, Fintype.card_prod]
    push_cast
    rw [card_gr_8_3 F (finrank_ambient F p), card_ext4 F p]
    push_cast
    ring
  have hdisj_bad : ∀ L₁ ∈ (Finset.univ : Finset (Ext4 F p →ₗ[F] Ext4 F p)),
      ∀ L₂ ∈ (Finset.univ : Finset (Ext4 F p →ₗ[F] Ext4 F p)),
      L₁ ≠ L₂ → Disjoint (bad3 L₁) (bad3 L₂) := fun L₁ _ L₂ _ hne => by
    rw [Finset.disjoint_left]
    intro H h1 h2
    simp only [bad3, Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨⟨W₁, hW₁⟩, rfl⟩ := h1
    obtain ⟨⟨W₂, _⟩, hW₂⟩ := h2
    have hfb := (flatBox_inj F p).mp hW₂
    have hcos : cosetOf F p L₁ = cosetOf F p L₂ := Finset.singleton_injective hfb.2.symm
    have hsub1 : W₁.map (graphSub F p L₁).subtype ≤ graphSub F p L₁ :=
      Submodule.map_subtype_le _ _
    have hsub2 : W₁.map (graphSub F p L₁).subtype ≤ graphSub F p L₂ := by
      rw [← hfb.1]
      exact Submodule.map_subtype_le _ _
    have h3 : 3 ≤ Module.finrank F (graphSub F p L₁ ⊓ graphSub F p L₂ : Submodule F (Ext4 F p × Ext4 F p)) := by
      have hdim3 : Module.finrank F (W₁.map (graphSub F p L₁).subtype) = 3 := by
        rw [Submodule.finrank_map_subtype_eq, hW₁]
      exact hdim3.symm.le.trans (Submodule.finrank_mono (le_inf hsub1 hsub2))
    have h2' := finrank_inf_graphSub_le_two F p hne hcos
    omega
  have hbad_each : ∀ L : Ext4 F p →ₗ[F] Ext4 F p, ((bad3 L).card : ℤ) = t3 (Fintype.card F) := fun L => by
    have hinjL : Function.Injective
        (fun W : {W' : Submodule F (graphSub F p L) // Module.finrank F W' = 3} =>
          flatBox F p (W.1.map (graphSub F p L).subtype) {cosetOf F p L}) :=
      fun ⟨_, _⟩ ⟨_, _⟩ h =>
        Subtype.ext (Submodule.map_injective_of_injective (f := (graphSub F p L).subtype)
          Subtype.val_injective ((flatBox_inj F p).mp h).1)
    rw [Finset.card_image_of_injective _ hinjL, Finset.card_univ]
    exact card_gr_4_3 F (finrank_graphSub F p L)
  have hcard_bad : (S31_bad.card : ℤ) = (Fintype.card F : ℤ) ^ 16 * t3 (Fintype.card F) := by
    rw [show S31_bad = Finset.univ.biUnion bad3 from rfl, Finset.card_biUnion hdisj_bad]
    push_cast
    simp_rw [hbad_each]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_end_ext4 F p]
    push_cast; rfl
  have hcu := congrArg (fun s : Finset (Finset (Ground F p)) => (s.card : ℤ)) hunion
  rw [Finset.card_union_of_disjoint hdisj, Nat.cast_add, hcard_all, hcard_bad] at hcu
  unfold cP2e_24 m0
  linarith

private lemma local_flags_P2e {H : Finset (Ground F p)} (hH : H ∈ flatsP2e F p) :
    (G5 F p).c1 ∅ H = t2 (Fintype.card F) + 1 ∧
    (G5 F p).c2 ∅ H = 2 * t2 (Fintype.card F) ∧
    (G5 F p).c12 ∅ H = t2 (Fintype.card F) * t1 (Fintype.card F) + 2 * t2 (Fintype.card F) ∧
    (G5 F p).c3 ∅ H = 1 + t2 (Fintype.card F) ∧
    (G5 F p).c13 ∅ H = t2 (Fintype.card F) + t2 (Fintype.card F) * ((Fintype.card F : ℤ) + 2) ∧
    (G5 F p).c23 ∅ H = t2 (Fintype.card F) + t2 (Fintype.card F) * ((Fintype.card F : ℤ) + 2) ∧
    (G5 F p).c123 ∅ H = t2 (Fintype.card F) * t1 (Fintype.card F) +
      t2 (Fintype.card F) * 3 * t1 (Fintype.card F) := by
  obtain ⟨W, α, hW3, _, rfl⟩ := (mem_flatsP2e_iff F p).mp hH
  have hf := local_rk4_or_5_flags F p (W := W) (B := {α})
  dsimp only at hf
  rw [card_gr_3_1 F hW3, card_gr_3_2 F hW3, card_subspace_dim_self F p hW3,
    Finset.card_singleton] at hf
  rcases hf with ⟨h1, h2, h12, h3, h13, h23, h123⟩
  simp only [Nat.cast_one, show Nat.choose 1 2 = 0 by decide,
    show Nat.choose 1 3 = 0 by decide, Nat.cast_zero] at h1 h2 h12 h3 h13 h23 h123
  refine ⟨by rw [h1]; try ring, by rw [h2]; try ring, by rw [h12]; try ring, by rw [h3]; try ring,
    by rw [h13]; try ring, by rw [h23]; try ring, by rw [h123]; try ring⟩

private lemma mem_flatsL2e_iff {H : Finset (Ground F p)} :
    H ∈ flatsL2e F p ↔
      ∃ W : Submodule F (Ambient F p), ∃ B : Finset (Ext4 F p),
        Module.finrank F W = 2 ∧ B.card = 2 ∧ H = flatBox F p W B := by
  simp only [flatsL2e, Finset.mem_filter, slice4_mem_iff F p]
  constructor
  · rintro ⟨(⟨L, rfl⟩ | ⟨W, B, hdim, _, rfl⟩), hnc, hcard⟩
    · exact False.elim (hnc (isCoalesced_coalescedFlat F p L))
    · rw [extPts_flatBox] at hcard
      exact ⟨W, B, by omega, hcard, rfl⟩
  · rintro ⟨W, B, hW2, hB2, rfl⟩
    have hno : ¬ ∃ L, W ≤ graphSub F p L ∧ B ⊆ {cosetOf F p L} := by
      rintro ⟨L, _, hsub⟩
      have h1 := (Finset.card_le_card hsub).trans (by simp : ({cosetOf F p L} : Finset _).card ≤ 1)
      omega
    have hnc : ¬ IsCoalesced F p (flatBox F p W B) := fun hc => by
      have h5 := hc.1
      rw [rk0, uRank_flatBox, hW2, hB2] at h5
      omega
    exact ⟨Or.inr ⟨W, B, by omega, hno, rfl⟩, hnc, by rw [extPts_flatBox, hB2]⟩

private lemma card_flatsL2e_24 (hq : 16 ≤ Fintype.card F) :
    (24 : ℤ) * ((flatsL2e F p).card : ℤ) = cL2e_24 (Fintype.card F) := by
  have heq : flatsL2e F p = (Finset.univ ×ˢ (Finset.univ : Finset (Ext4 F p)).powersetCard 2).image
      (fun q : {W : Submodule F (Ambient F p) // Module.finrank F W = 2} × Finset (Ext4 F p) =>
        flatBox F p q.1.1 q.2) := by
    ext H
    rw [mem_flatsL2e_iff F p, Finset.mem_image]
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    constructor
    · rintro ⟨W, B, hW2, hB2, rfl⟩
      exact ⟨⟨⟨W, hW2⟩, B⟩, hB2, rfl⟩
    · rintro ⟨⟨⟨W, hW2⟩, B⟩, hB2, rfl⟩
      exact ⟨W, B, hW2, hB2, rfl⟩
  have hinj : Function.Injective
      (fun q : {W : Submodule F (Ambient F p) // Module.finrank F W = 2} × Finset (Ext4 F p) =>
        flatBox F p q.1.1 q.2) := fun ⟨⟨W₁, _⟩, B₁⟩ ⟨⟨W₂, _⟩, B₂⟩ h => by
    have hfb := (flatBox_inj F p).mp h
    exact Prod.ext (Subtype.ext hfb.1) hfb.2
  have hcard : (flatsL2e F p).card =
      Fintype.card {W : Submodule F (Ambient F p) // Module.finrank F W = 2} *
        Nat.choose ((Fintype.card F) ^ 4) 2 := by
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_univ,
      Finset.card_powersetCard, Finset.card_univ, card_ext4 F p]
  have hm : (Fintype.card F) ^ 4 ≥ 1 := by
    have : 16 ^ 4 ≤ (Fintype.card F) ^ 4 := Nat.pow_le_pow_left hq 4
    omega
  have hc2m := c2_int ((Fintype.card F) ^ 4) hm
  have hmul := congrArg (fun n : ℕ => (24 : ℤ) * (n : ℤ)) hcard
  push_cast at hmul
  rw [mul_left_comm, hc2m, card_gr_8_2 F (finrank_ambient F p)] at hmul
  rw [hmul]
  unfold cL2e_24 c2_24 m0
  push_cast; ring

private lemma local_flags_L2e {H : Finset (Ground F p)} (hH : H ∈ flatsL2e F p) :
    (G5 F p).c1 ∅ H = (Fintype.card F : ℤ) + 3 ∧
    (G5 F p).c2 ∅ H = 2 * t1 (Fintype.card F) + 2 ∧
    (G5 F p).c12 ∅ H = 5 * t1 (Fintype.card F) + 2 ∧
    (G5 F p).c3 ∅ H = 2 + t1 (Fintype.card F) ∧
    (G5 F p).c13 ∅ H = 2 * ((Fintype.card F : ℤ) + 2) + 3 * t1 (Fintype.card F) ∧
    (G5 F p).c23 ∅ H = 2 * ((Fintype.card F : ℤ) + 2) + 3 * t1 (Fintype.card F) ∧
    (G5 F p).c123 ∅ H = 12 * t1 (Fintype.card F) := by
  obtain ⟨W, B, hW2, hB2, rfl⟩ := (mem_flatsL2e_iff F p).mp hH
  have hf := local_rk4_or_5_flags F p (W := W) (B := B)
  dsimp only at hf
  rw [card_gr_2_1 F hW2, card_subspace_dim_self F p hW2,
    card_subspace_lt_zero F p (by omega : Module.finrank F W < 3), hB2] at hf
  rcases hf with ⟨h1, h2, h12, h3, h13, h23, h123⟩
  simp only [show Nat.choose 2 2 = 1 by decide, show Nat.choose 2 3 = 0 by decide,
    Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at h1 h2 h12 h3 h13 h23 h123
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; unfold t1; try ring
  · rw [h2]; try ring
  · rw [h12]; try ring
  · rw [h3]; try ring
  · rw [h13]; try ring
  · rw [h23]; try ring
  · rw [h123]; try ring

private lemma mem_flatsB4_iff {H : Finset (Ground F p)} :
    H ∈ flatsB4 F p ↔
      (∃ W : Submodule F (Ambient F p), ∃ B : Finset (Ext4 F p),
        Module.finrank F W = 1 ∧ B.card = 3 ∧ H = flatBox F p W B) ∨
      (∃ B : Finset (Ext4 F p), B.card = 4 ∧ H = flatBox F p ⊥ B) := by
  simp only [flatsB4, Finset.mem_filter, slice4_mem_iff F p]
  constructor
  · rintro ⟨(⟨L, rfl⟩ | ⟨W, B, hdim, _, rfl⟩), hnc, hcard⟩
    · exact False.elim (hnc (isCoalesced_coalescedFlat F p L))
    · rw [extPts_flatBox] at hcard
      have h34 : B.card = 3 ∨ B.card = 4 := by omega
      rcases h34 with h3 | h4
      · exact Or.inl ⟨W, B, by omega, h3, rfl⟩
      · have hW0 : W = ⊥ :=
          (Submodule.eq_of_le_of_finrank_eq bot_le (by rw [finrank_bot]; omega)).symm
        subst hW0
        exact Or.inr ⟨B, h4, rfl⟩
  · rintro (⟨W, B, hW1, hB3, rfl⟩ | ⟨B, hB4, rfl⟩)
    · have hno : ¬ ∃ L, W ≤ graphSub F p L ∧ B ⊆ {cosetOf F p L} := by
        rintro ⟨L, _, hsub⟩
        have h1 := (Finset.card_le_card hsub).trans (by simp : ({cosetOf F p L} : Finset _).card ≤ 1)
        omega
      have hnc : ¬ IsCoalesced F p (flatBox F p W B) := fun hc => by
        have h5 := hc.1
        rw [rk0, uRank_flatBox, hW1, hB3] at h5
        omega
      exact ⟨Or.inr ⟨W, B, by omega, hno, rfl⟩, hnc, by rw [extPts_flatBox, hB3]⟩
    · have hno : ¬ ∃ L, (⊥ : Submodule F (Ambient F p)) ≤ graphSub F p L ∧ B ⊆ {cosetOf F p L} := by
        rintro ⟨L, _, hsub⟩
        have h1 := (Finset.card_le_card hsub).trans (by simp : ({cosetOf F p L} : Finset _).card ≤ 1)
        omega
      have hnc : ¬ IsCoalesced F p (flatBox F p ⊥ B) := fun hc => by
        have h5 := hc.1
        rw [rk0, uRank_flatBox, finrank_bot, hB4] at h5
        omega
      exact ⟨Or.inr ⟨⊥, B, by rw [finrank_bot, hB4], hno, rfl⟩, hnc,
        by rw [extPts_flatBox, hB4]; decide⟩

private lemma card_flatsB4_24 (hq : 16 ≤ Fintype.card F) :
    (24 : ℤ) * ((flatsB4 F p).card : ℤ) = cB4_24 (Fintype.card F) := by
  let S13 := (Finset.univ ×ˢ (Finset.univ : Finset (Ext4 F p)).powersetCard 3).image
    (fun q : {W : Submodule F (Ambient F p) // Module.finrank F W = 1} × Finset (Ext4 F p) =>
      flatBox F p q.1.1 q.2)
  let S04 := ((Finset.univ : Finset (Ext4 F p)).powersetCard 4).image
    (fun B : Finset (Ext4 F p) => flatBox F p ⊥ B)
  have heq : flatsB4 F p = S13 ∪ S04 := by
    ext H
    rw [mem_flatsB4_iff F p]
    simp only [Finset.mem_union, S13, S04, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro (⟨W, B, hW1, hB3, rfl⟩ | ⟨B, hB4, rfl⟩)
      · exact Or.inl ⟨⟨⟨W, hW1⟩, B⟩, hB3, rfl⟩
      · exact Or.inr ⟨B, hB4, rfl⟩
    · rintro (⟨⟨⟨W, hW1⟩, B⟩, hB3, rfl⟩ | ⟨B, hB4, rfl⟩)
      · exact Or.inl ⟨W, B, hW1, hB3, rfl⟩
      · exact Or.inr ⟨B, hB4, rfl⟩
  have hdisj : Disjoint S13 S04 := by
    rw [Finset.disjoint_left]
    simp only [S13, S04, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, not_exists, not_and]
    rintro _ ⟨⟨⟨W, hW1⟩, B⟩, hB3, rfl⟩ B' hB4 hfb
    have hh := ((flatBox_inj F p).mp hfb).2
    rw [← hh] at hB3; omega
  have hinj13 : Function.Injective
      (fun q : {W : Submodule F (Ambient F p) // Module.finrank F W = 1} × Finset (Ext4 F p) =>
        flatBox F p q.1.1 q.2) := fun ⟨⟨W₁, _⟩, B₁⟩ ⟨⟨W₂, _⟩, B₂⟩ h => by
    have hfb := (flatBox_inj F p).mp h
    exact Prod.ext (Subtype.ext hfb.1) hfb.2
  have hinj04 : Function.Injective (fun B : Finset (Ext4 F p) => flatBox F p ⊥ B) :=
    fun _ _ h => ((flatBox_inj F p).mp h).2
  have hcard : (flatsB4 F p).card =
      Fintype.card {W : Submodule F (Ambient F p) // Module.finrank F W = 1} *
        Nat.choose ((Fintype.card F) ^ 4) 3 +
      Nat.choose ((Fintype.card F) ^ 4) 4 := by
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj13,
      Finset.card_image_of_injective _ hinj04, Finset.card_product, Finset.card_univ,
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, card_ext4 F p]
  have hm : (Fintype.card F) ^ 4 ≥ 3 := by
    have : 16 ^ 4 ≤ (Fintype.card F) ^ 4 := Nat.pow_le_pow_left hq 4
    omega
  have hc3m := c3_int ((Fintype.card F) ^ 4) (by omega)
  have hc4m := c4_int ((Fintype.card F) ^ 4) hm
  have hmul := congrArg (fun n : ℕ => (24 : ℤ) * (n : ℤ)) hcard
  push_cast at hmul
  rw [card_gr_8_1 F (finrank_ambient F p)] at hmul
  have hstep : (24 : ℤ) * ((flatsB4 F p).card : ℤ) =
      N1 (Fintype.card F) * (24 * (Nat.choose ((Fintype.card F) ^ 4) 3 : ℤ)) +
      24 * (Nat.choose ((Fintype.card F) ^ 4) 4 : ℤ) := by
    rw [hmul]; ring
  rw [hstep, hc3m, hc4m]
  unfold cB4_24 c3_24 c4_24 m0
  push_cast; ring

private lemma local_flags_B4 {H : Finset (Ground F p)} (hH : H ∈ flatsB4 F p) :
    (G5 F p).c1 ∅ H = 4 ∧
    (G5 F p).c2 ∅ H = 6 ∧
    (G5 F p).c12 ∅ H = 12 ∧
    (G5 F p).c3 ∅ H = 4 ∧
    (G5 F p).c13 ∅ H = 12 ∧
    (G5 F p).c23 ∅ H = 12 ∧
    (G5 F p).c123 ∅ H = 24 := by
  rcases (mem_flatsB4_iff F p).mp hH with ⟨W, B, hW1, hB3, rfl⟩ | ⟨B, hB4, rfl⟩
  · have hf := local_rk4_or_5_flags F p (W := W) (B := B)
    dsimp only at hf
    rw [card_subspace_dim_self F p hW1,
      card_subspace_lt_zero F p (by omega : Module.finrank F W < 2),
      card_subspace_lt_zero F p (by omega : Module.finrank F W < 3), hB3] at hf
    rcases hf with ⟨h1, h2, h12, h3, h13, h23, h123⟩
    simp only [show Nat.choose 3 2 = 3 by decide, show Nat.choose 3 3 = 1 by decide,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h1 h2 h12 h3 h13 h23 h123
    refine ⟨by rw [h1]; try ring, by rw [h2]; try ring, by rw [h12]; try ring, by rw [h3]; try ring,
      by rw [h13]; try ring, by rw [h23]; try ring, by rw [h123]; try ring⟩
  · have hf := local_rk4_or_5_flags F p (W := (⊥ : Submodule F (Ambient F p))) (B := B)
    dsimp only at hf
    have hbot : Module.finrank F (⊥ : Submodule F (Ambient F p)) = 0 := finrank_bot F _
    rw [card_subspace_lt_zero F p (by omega : Module.finrank F (⊥ : Submodule F (Ambient F p)) < 1),
      card_subspace_lt_zero F p (by omega : Module.finrank F (⊥ : Submodule F (Ambient F p)) < 2),
      card_subspace_lt_zero F p (by omega : Module.finrank F (⊥ : Submodule F (Ambient F p)) < 3),
      hB4] at hf
    rcases hf with ⟨h1, h2, h12, h3, h13, h23, h123⟩
    simp only [show Nat.choose 4 2 = 6 by decide, show Nat.choose 4 3 = 4 by decide,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h1 h2 h12 h3 h13 h23 h123
    refine ⟨by rw [h1]; try ring, by rw [h2]; try ring, by rw [h12]; try ring, by rw [h3]; try ring,
      by rw [h13]; try ring, by rw [h23]; try ring, by rw [h123]; try ring⟩

private lemma sum_slice4_partition (hq : 16 ≤ Fintype.card F)
    (g : Finset (Ground F p) → ℤ) (vB vN vP vL vB4 : ℤ)
    (hB : ∀ H ∈ flatsB F p, g H = vB)
    (hN : ∀ H ∈ flatsN F p, g H = vN)
    (hP : ∀ H ∈ flatsP2e F p, g H = vP)
    (hL : ∀ H ∈ flatsL2e F p, g H = vL)
    (hB4 : ∀ H ∈ flatsB4 F p, g H = vB4) :
    (24 : ℤ) * ∑ H ∈ (G5 F p).slice ∅ Finset.univ 4, g H =
      cB_24 (Fintype.card F) * vB + cN_24 (Fintype.card F) * vN +
      cP2e_24 (Fintype.card F) * vP + cL2e_24 (Fintype.card F) * vL +
      cB4_24 (Fintype.card F) * vB4 := by
  rw [slice4_eq_union F p,
    Finset.sum_union (disj_flatsBNPL_B4 F p),
    Finset.sum_union (disj_flatsBNP_L2e F p),
    Finset.sum_union (disj_flatsBN_P2e F p),
    Finset.sum_union (disj_flatsB_N F p)]
  rw [Finset.sum_congr rfl hB, Finset.sum_congr rfl hN, Finset.sum_congr rfl hP,
    Finset.sum_congr rfl hL, Finset.sum_congr rfl hB4]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_add]
  rw [← mul_assoc _ ((flatsB F p).card : ℤ), card_flatsB_24 F p,
    ← mul_assoc _ ((flatsN F p).card : ℤ), card_flatsN_24 F p,
    ← mul_assoc _ ((flatsP2e F p).card : ℤ), card_flatsP2e_24 F p,
    ← mul_assoc _ ((flatsL2e F p).card : ℤ), card_flatsL2e_24 F p hq,
    ← mul_assoc _ ((flatsB4 F p).card : ℤ), card_flatsB4_24 F p hq]

/-- Exact `24`-scaled high flag `f`-vector entries (`H₄ ∈ slice 4`) of `G5 F p`. -/
theorem G5_high_flags (hq : 16 ≤ Fintype.card F) :
    24 * (G5 F p).c4 ∅ Finset.univ = f4_24 (Fintype.card F) ∧
    24 * (G5 F p).c14 ∅ Finset.univ = f14_24 (Fintype.card F) ∧
    24 * (G5 F p).c24 ∅ Finset.univ = f24_24 (Fintype.card F) ∧
    24 * (G5 F p).c124 ∅ Finset.univ = f124_24 (Fintype.card F) ∧
    24 * (G5 F p).c34 ∅ Finset.univ = f34_24 (Fintype.card F) ∧
    24 * (G5 F p).c134 ∅ Finset.univ = f134_24 (Fintype.card F) ∧
    24 * (G5 F p).c234 ∅ Finset.univ = f234_24 (Fintype.card F) ∧
    24 * (G5 F p).c1234 ∅ Finset.univ = f1234_24 (Fintype.card F) := by
  let q : ℤ := (Fintype.card F : ℤ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc4 : (G5 F p).c4 ∅ Finset.univ = ∑ _H ∈ (G5 F p).slice ∅ Finset.univ 4, (1 : ℤ) := by
      simp [FinMatroid.c4]
    rw [hc4, sum_slice4_partition F p hq _ 1 1 1 1 1
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)]
    unfold f4_24; ring
  · rw [FinMatroid.c14, sum_slice4_partition F p hq _
      (t3 q + 1) (t3 q) (t2 q + 1) (q + 3) 4
      (fun H hH => (local_flags_B F p hH).1) (fun H hH => (local_flags_N F p hH).1)
      (fun H hH => (local_flags_P2e F p hH).1) (fun H hH => (local_flags_L2e F p hH).1)
      (fun H hH => (local_flags_B4 F p hH).1)]
    unfold f14_24; ring
  · rw [FinMatroid.c24, sum_slice4_partition F p hq _
      (l3 q + t3 q) (l3 q) (2 * t2 q) (2 * t1 q + 2) 6
      (fun H hH => (local_flags_B F p hH).2.1) (fun H hH => (local_flags_N F p hH).2.1)
      (fun H hH => (local_flags_P2e F p hH).2.1) (fun H hH => (local_flags_L2e F p hH).2.1)
      (fun H hH => (local_flags_B4 F p hH).2.1)]
    unfold f24_24; ring
  · rw [FinMatroid.c124, sum_slice4_partition F p hq _
      (l3 q * t1 q + 2 * t3 q) (l3 q * t1 q) (t2 q * t1 q + 2 * t2 q) (5 * t1 q + 2) 12
      (fun H hH => (local_flags_B F p hH).2.2.1) (fun H hH => (local_flags_N F p hH).2.2.1)
      (fun H hH => (local_flags_P2e F p hH).2.2.1) (fun H hH => (local_flags_L2e F p hH).2.2.1)
      (fun H hH => (local_flags_B4 F p hH).2.2.1)]
    unfold f124_24; ring
  · rw [FinMatroid.c34, sum_slice4_partition F p hq _
      (t3 q + l3 q) (t3 q) (1 + t2 q) (2 + t1 q) 4
      (fun H hH => (local_flags_B F p hH).2.2.2.1) (fun H hH => (local_flags_N F p hH).2.2.2.1)
      (fun H hH => (local_flags_P2e F p hH).2.2.2.1) (fun H hH => (local_flags_L2e F p hH).2.2.2.1)
      (fun H hH => (local_flags_B4 F p hH).2.2.2.1)]
    unfold f34_24; ring
  · rw [FinMatroid.c134, sum_slice4_partition F p hq _
      (t3 q * t2 q + l3 q * (q + 2)) (t3 q * t2 q)
      (t2 q + t2 q * (q + 2)) (2 * (q + 2) + 3 * t1 q) 12
      (fun H hH => (local_flags_B F p hH).2.2.2.2.1)
      (fun H hH => (local_flags_N F p hH).2.2.2.2.1)
      (fun H hH => (local_flags_P2e F p hH).2.2.2.2.1)
      (fun H hH => (local_flags_L2e F p hH).2.2.2.2.1)
      (fun H hH => (local_flags_B4 F p hH).2.2.2.2.1)]
    unfold f134_24; ring
  · rw [FinMatroid.c234, sum_slice4_partition F p hq _
      (t3 q * t2 q + l3 q * (q + 2)) (t3 q * t2 q)
      (t2 q + t2 q * (q + 2)) (2 * (q + 2) + 3 * t1 q) 12
      (fun H hH => (local_flags_B F p hH).2.2.2.2.2.1)
      (fun H hH => (local_flags_N F p hH).2.2.2.2.2.1)
      (fun H hH => (local_flags_P2e F p hH).2.2.2.2.2.1)
      (fun H hH => (local_flags_L2e F p hH).2.2.2.2.2.1)
      (fun H hH => (local_flags_B4 F p hH).2.2.2.2.2.1)]
    unfold f234_24; ring
  · rw [FinMatroid.c1234, sum_slice4_partition F p hq _
      (t3 q * t2 q * t1 q + l3 q * 3 * t1 q) (t3 q * t2 q * t1 q)
      (t2 q * t1 q + t2 q * 3 * t1 q) (12 * t1 q) 24
      (fun H hH => (local_flags_B F p hH).2.2.2.2.2.2)
      (fun H hH => (local_flags_N F p hH).2.2.2.2.2.2)
      (fun H hH => (local_flags_P2e F p hH).2.2.2.2.2.2)
      (fun H hH => (local_flags_L2e F p hH).2.2.2.2.2.2)
      (fun H hH => (local_flags_B4 F p hH).2.2.2.2.2.2)]
    unfold f1234_24; ring

/-- Exact `24`-scaled degree `0, 1, 2` coefficients of `(G5 F p).QPoly`. -/
theorem G5_Q_coeffs (hq : 16 ≤ Fintype.card F) :
    24 * (G5 F p).QPoly.coeff 0 = Q0_24 (Fintype.card F) ∧
    24 * (G5 F p).QPoly.coeff 1 = Q1_24 (Fintype.card F) ∧
    24 * (G5 F p).QPoly.coeff 2 = Q2_24 (Fintype.card F) := by
  have hS := G5_isSimple F p
  have hF := (G5 F p).isFlat_empty_of_isSimple hS
  have hG := (G5 F p).isFlat_univ
  have hrank := G5_rank_eq_five F p hq
  change (G5 F p).rk Finset.univ = 5 at hrank
  have hd : (G5 F p).rk Finset.univ - (G5 F p).rk ∅ = 5 := by
    rw [hrank, (G5 F p).rk_empty]
  have hinv := (G5 F p).invKLPoly_rk5_coeffs hF hG (Finset.empty_subset _) hd
  have hbot : (G5 F p).botFlat = ∅ := (G5 F p).botFlat_eq_empty_of_isSimple hS
  have hlow := G5_low_flags F p hq
  have hhigh := G5_high_flags F p hq
  rcases hinv with ⟨hi0, hi1, hi2⟩
  rcases hlow with ⟨hl1, hl2, hl12, hl3, hl13, hl23, hl123⟩
  rcases hhigh with ⟨hh4, hh14, hh24, hh124, hh34, hh134, hh234, hh1234⟩
  unfold FinMatroid.QPoly
  rw [hbot]
  refine ⟨?_, ?_, ?_⟩
  · unfold Q0_24
    linarith [hi0, hl1, hl2, hl12, hl3, hl13, hl23, hl123,
      hh4, hh14, hh24, hh124, hh34, hh134, hh234, hh1234]
  · unfold Q1_24
    linarith [hi1, hl1, hl12, hl13, hl123, hh4, hh24, hh34, hh234]
  · unfold Q2_24
    linarith [hi2, hl2, hl12, hl3, hl23, hh14, hh24]

end QmTuran.G5

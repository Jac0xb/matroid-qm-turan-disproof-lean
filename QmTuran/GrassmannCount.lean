module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Data.Fintype.BigOperators
public import QmTuran.ExactPolyBound

/-!
# Exact Grassmannian Cardinalities over Finite Fields

For any finite-dimensional vector space `V` over a finite field `F` of cardinality `q`, we prove
the frame-counting identity

  `card {W : Submodule F V // finrank F W = k} * ∏_{i < k} (q^k - q^i) = ∏_{i < k} (q^n - q^i)`

where `n = Module.finrank F V`, and deduce exact integer polynomial formulas matching
`QmTuran.ExactPoly.{t1, t2, t3, l3, N1, N2, N3, N4}` for all dimensions `n ∈ {2, 3, 4, 8}`.
-/

@[expose] public section

open scoped BigOperators Classical

namespace QmTuran.Grassmann

noncomputable instance instFintypeSubmodule {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite V] : Fintype (Submodule F V) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun W : Submodule F V => (W : Set V)) SetLike.coe_injective)

variable (F : Type*) [Field F] [Fintype F]

lemma card_vec_eq_pow_finrank {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] :
    Fintype.card V = (Fintype.card F) ^ (Module.finrank F V) := by
  let b := Module.finBasis F V
  rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]

/-- Ordered linearly independent `k`-tuples (`k`-frames) in `V`. -/
abbrev Frame (V : Type*) [AddCommGroup V] [Module F V] (k : ℕ) :=
  {f : Fin k → V // LinearIndependent F f}

noncomputable instance instFintypeFrame {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (k : ℕ) : Fintype (Frame F V k) := by
  classical
  exact Subtype.fintype (fun f : Fin k → V => LinearIndependent F f)

omit [Fintype F] in
/-- Helper: appending `v ∉ span (range g)` to a `k`-frame yields a `(k + 1)`-frame. -/
private lemma linearIndependent_snoc_of_notMem {V : Type*} [AddCommGroup V] [Module F V]
    {k : ℕ} {g : Fin k → V} (hg : LinearIndependent F g) {v : V}
    (hv : v ∉ Submodule.span F (Set.range g)) :
    LinearIndependent F (Fin.snoc g v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hlast : c (Fin.last k) = 0 := by
    by_contra hne
    apply hv
    have hv_eq : v = -(c (Fin.last k))⁻¹ • ∑ i : Fin k, c (Fin.castSucc i) • g i := by
      have h1 : c (Fin.last k) • v = -∑ i : Fin k, c (Fin.castSucc i) • g i :=
        eq_neg_of_add_eq_zero_right hc
      calc v = (c (Fin.last k))⁻¹ • (c (Fin.last k) • v) := (inv_smul_smul₀ hne v).symm
        _ = (c (Fin.last k))⁻¹ • (-∑ i : Fin k, c (Fin.castSucc i) • g i) := by rw [h1]
        _ = -(c (Fin.last k))⁻¹ • ∑ i : Fin k, c (Fin.castSucc i) • g i := by
              rw [neg_smul, smul_neg]
    rw [hv_eq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hlast, zero_smul, add_zero] at hc
  have hcast : ∀ i : Fin k, c (Fin.castSucc i) = 0 :=
    (Fintype.linearIndependent_iff.mp hg) (c ∘ Fin.castSucc) hc
  intro j
  exact Fin.lastCases hlast hcast j

omit [Fintype F] in
private lemma frame_sigma_eq {V : Type*} [AddCommGroup V] [Module F V] {k : ℕ}
    {g₁ g₂ : Frame F V k} (hg : g₁ = g₂)
    {v₁ : {v : V // v ∉ Submodule.span F (Set.range g₁.1)}}
    {v₂ : {v : V // v ∉ Submodule.span F (Set.range g₂.1)}} (hv : v₁.1 = v₂.1) :
    (⟨g₁, v₁⟩ : Σ g : Frame F V k, {v : V // v ∉ Submodule.span F (Set.range g.1)}) = ⟨g₂, v₂⟩ := by
  subst hg
  congr 1
  exact Subtype.ext hv

/-- Exact number of linearly independent `k`-tuples in an `n`-dimensional space over `𝔽_q`. -/
theorem card_frame {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (k : ℕ) :
    Fintype.card (Frame F V k) =
      ∏ i ∈ Finset.range k, ((Fintype.card F) ^ (Module.finrank F V) - (Fintype.card F) ^ i) := by
  classical
  induction k with
  | zero =>
    have huniq : Unique (Frame F V 0) :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun i => i.elim0) }
    exact Fintype.card_eq_one_iff_nonempty_unique.mpr ⟨huniq⟩
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    let e : Frame F V (k + 1) ≃
        Σ g : Frame F V k, {v : V // v ∉ Submodule.span F (Set.range g.1)} :=
      { toFun := fun ⟨f, hf⟩ =>
          ⟨⟨f ∘ Fin.castSucc, hf.comp Fin.castSucc (Fin.castSucc_injective k)⟩,
           ⟨f (Fin.last k), by
              intro hmem
              have hnot := (linearIndependent_iff_notMem_span.mp hf) (Fin.last k)
              apply hnot
              refine Submodule.span_mono ?_ hmem
              rintro _ ⟨i, rfl⟩
              exact ⟨Fin.castSucc i, Set.mem_sdiff_of_mem (Set.mem_univ _) (Fin.castSucc_ne_last i), rfl⟩⟩⟩
        invFun := fun ⟨⟨g, hg⟩, ⟨v, hv⟩⟩ =>
          ⟨Fin.snoc g v, linearIndependent_snoc_of_notMem F hg hv⟩
        left_inv := fun ⟨f, _⟩ => by
          ext i
          refine Fin.lastCases (by simp) (fun j => by simp) i
        right_inv := fun ⟨⟨g, _⟩, ⟨v, _⟩⟩ =>
          frame_sigma_eq F (Subtype.ext (funext fun j => by simp)) (by simp) }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hfiber : ∀ g : Frame F V k,
        Fintype.card {v : V // v ∉ Submodule.span F (Set.range g.1)} =
          (Fintype.card F) ^ (Module.finrank F V) - (Fintype.card F) ^ k := by
      intro ⟨g, hg⟩
      have hcomp := Fintype.card_subtype_compl (fun v : V => v ∈ Submodule.span F (Set.range g))
      rw [hcomp, card_vec_eq_pow_finrank F (V := V)]
      have hspan_card : Fintype.card {v : V // v ∈ Submodule.span F (Set.range g)} =
          (Fintype.card F) ^ k := by
        change Fintype.card (Submodule.span F (Set.range g)) = _
        rw [card_vec_eq_pow_finrank F, finrank_span_eq_card hg, Fintype.card_fin]
      rw [hspan_card]
    simp [hfiber]

/-- Frame-counting Grassmannian identity in `ℕ`. -/
theorem card_submodule_finrank_mul {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (n k : ℕ) (hn : Module.finrank F V = n) :
    Fintype.card {W : Submodule F V // Module.finrank F W = k} *
      (∏ i ∈ Finset.range k, ((Fintype.card F) ^ k - (Fintype.card F) ^ i)) =
    ∏ i ∈ Finset.range k, ((Fintype.card F) ^ n - (Fintype.card F) ^ i) := by
  classical
  let e : Frame F V k ≃
      Σ W : {W : Submodule F V // Module.finrank F W = k},
        {f : Frame F V k // Submodule.span F (Set.range f.1) = W.1} :=
    { toFun := fun f =>
        ⟨⟨Submodule.span F (Set.range f.1), by rw [finrank_span_eq_card f.2, Fintype.card_fin]⟩,
         ⟨f, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨W, hW⟩, ⟨f, hf⟩⟩
        dsimp only at hf ⊢
        subst hf
        rfl }
  have hfiber : ∀ W : {W : Submodule F V // Module.finrank F W = k},
      Fintype.card {f : Frame F V k // Submodule.span F (Set.range f.1) = W.1} =
        ∏ i ∈ Finset.range k, ((Fintype.card F) ^ k - (Fintype.card F) ^ i) := by
    rintro ⟨W, hW⟩
    have ew : Frame F W k ≃ {f : Frame F V k // Submodule.span F (Set.range f.1) = W} :=
      { toFun := fun ⟨g, hg⟩ =>
          ⟨⟨W.subtype ∘ g, hg.map' W.subtype W.ker_subtype⟩, by
            have hle : Submodule.span F (Set.range (W.subtype ∘ g)) ≤ W := by
              rw [Submodule.span_le]
              rintro _ ⟨i, rfl⟩
              exact (g i).2
            have hfr : Module.finrank F (Submodule.span F (Set.range (W.subtype ∘ g))) =
                Module.finrank F W := by
              rw [finrank_span_eq_card (hg.map' W.subtype W.ker_subtype), Fintype.card_fin, hW]
            exact Submodule.eq_of_le_of_finrank_eq hle hfr⟩
        invFun := fun ⟨⟨f, hf⟩, hspan⟩ =>
          ⟨fun i => ⟨f i, hspan ▸ Submodule.subset_span ⟨i, rfl⟩⟩,
           LinearIndependent.of_comp W.subtype hf⟩
        left_inv := fun ⟨g, _⟩ => by ext i; rfl
        right_inv := fun ⟨⟨f, _⟩, _⟩ => by ext i; rfl }
    rw [← Fintype.card_congr ew, card_frame F k, hW]
  have hcard := Fintype.card_congr e
  rw [card_frame F k, hn, Fintype.card_sigma] at hcard
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcard
  exact hcard.symm

omit [Fintype F] in
/-- Bijection between `k`-subspaces of `V` contained in `U` and `k`-subspaces of `U`. -/
lemma card_submodule_le_eq {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (U : Submodule F V) (k : ℕ) :
    Fintype.card {W : Submodule F V // W ≤ U ∧ Module.finrank F W = k} =
      Fintype.card {W : Submodule F U // Module.finrank F W = k} := by
  classical
  refine Fintype.card_congr
    { toFun := fun ⟨W, hWU, hWk⟩ =>
        ⟨W.comap U.subtype, by
          have hmap : (W.comap U.subtype).map U.subtype = W :=
            Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hWU)
          rw [← Submodule.finrank_map_subtype_eq U (W.comap U.subtype), hmap, hWk]⟩
      invFun := fun ⟨W, hWk⟩ =>
        ⟨W.map U.subtype, Submodule.map_subtype_le U W, by
          rw [Submodule.finrank_map_subtype_eq, hWk]⟩
      left_inv := fun ⟨W, hWU, _⟩ => by
        ext x
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
        exact ⟨fun ⟨⟨y, hyU⟩, hyW, hyx⟩ => hyx ▸ hyW, fun hxW => ⟨⟨x, hWU hxW⟩, hxW, rfl⟩⟩
      right_inv := fun ⟨W, _⟩ => by
        ext ⟨x, hxU⟩
        simp only [Submodule.mem_comap, Submodule.mem_map, Submodule.coe_subtype]
        exact ⟨fun ⟨⟨y, hyU⟩, hyW, hyx⟩ => by subst hyx; exact hyW,
               fun hxW => ⟨⟨x, hxU⟩, hxW, rfl⟩⟩ }

/-- Integer version of the frame-counting Grassmannian identity. -/
lemma card_submodule_finrank_mul_int {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
    (n k : ℕ) (hn : Module.finrank F V = n) (hkn : k ≤ n) :
    ((Fintype.card {W : Submodule F V // Module.finrank F W = k} : ℕ) : ℤ) *
      (∏ i ∈ Finset.range k, (((Fintype.card F : ℤ) ^ k) - (Fintype.card F : ℤ) ^ i)) =
    ∏ i ∈ Finset.range k, (((Fintype.card F : ℤ) ^ n) - (Fintype.card F : ℤ) ^ i) := by
  have hnat := card_submodule_finrank_mul F n k hn
  have hcast := congrArg (Nat.cast (R := ℤ)) hnat
  push_cast at hcast
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hL : ∀ i ∈ Finset.range k,
      (((Fintype.card F) ^ k - (Fintype.card F) ^ i : ℕ) : ℤ) =
        (Fintype.card F : ℤ) ^ k - (Fintype.card F : ℤ) ^ i := fun i hi => by
    have hik : i ≤ k := Nat.le_of_lt (Finset.mem_range.mp hi)
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq hik)]
    push_cast; rfl
  have hR : ∀ i ∈ Finset.range k,
      (((Fintype.card F) ^ n - (Fintype.card F) ^ i : ℕ) : ℤ) =
        (Fintype.card F : ℤ) ^ n - (Fintype.card F : ℤ) ^ i := fun i hi => by
    have hin : i ≤ n := (Nat.le_of_lt (Finset.mem_range.mp hi)).trans hkn
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq hin)]
    push_cast; rfl
  rw [Finset.prod_congr rfl hL, Finset.prod_congr rfl hR] at hcast
  exact hcast

private lemma denom_ne_zero (k : ℕ) :
    (∏ i ∈ Finset.range k, (((Fintype.card F : ℤ) ^ k) - (Fintype.card F : ℤ) ^ i)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  have hq : (1 : ℤ) < (Fintype.card F : ℤ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hlt : (Fintype.card F : ℤ) ^ i < (Fintype.card F : ℤ) ^ k :=
    pow_lt_pow_right₀ hq hik
  linarith

section Specializations

open QmTuran.ExactPoly

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

lemma card_gr_2_1 (h : Module.finrank F V = 2) :
    ((Fintype.card {W : Submodule F V // Module.finrank F W = 1} : ℕ) : ℤ) = t1 (Fintype.card F) := by
  have hm := card_submodule_finrank_mul_int F 2 1 h (by decide)
  apply mul_right_cancel₀ (denom_ne_zero F 1)
  rw [hm]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one, t1]
  ring

lemma card_gr_3_1 (h : Module.finrank F V = 3) :
    ((Fintype.card {W : Submodule F V // Module.finrank F W = 1} : ℕ) : ℤ) = t2 (Fintype.card F) := by
  have hm := card_submodule_finrank_mul_int F 3 1 h (by decide)
  apply mul_right_cancel₀ (denom_ne_zero F 1)
  rw [hm]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one, t2]
  ring

lemma card_gr_3_2 (h : Module.finrank F V = 3) :
    ((Fintype.card {W : Submodule F V // Module.finrank F W = 2} : ℕ) : ℤ) = t2 (Fintype.card F) := by
  have hm := card_submodule_finrank_mul_int F 3 2 h (by decide)
  apply mul_right_cancel₀ (denom_ne_zero F 2)
  rw [hm]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one, t2]
  ring

lemma card_gr_4_1 (h : Module.finrank F V = 4) :
    ((Fintype.card {W : Submodule F V // Module.finrank F W = 1} : ℕ) : ℤ) = t3 (Fintype.card F) := by
  have hm := card_submodule_finrank_mul_int F 4 1 h (by decide)
  apply mul_right_cancel₀ (denom_ne_zero F 1)
  rw [hm]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one, t3]
  ring

lemma card_gr_4_2 (h : Module.finrank F V = 4) :
    ((Fintype.card {W : Submodule F V // Module.finrank F W = 2} : ℕ) : ℤ) = l3 (Fintype.card F) := by
  have hm := card_submodule_finrank_mul_int F 4 2 h (by decide)
  apply mul_right_cancel₀ (denom_ne_zero F 2)
  rw [hm]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one, l3]
  ring

lemma card_gr_4_3 (h : Module.finrank F V = 4) :
    ((Fintype.card {W : Submodule F V // Module.finrank F W = 3} : ℕ) : ℤ) = t3 (Fintype.card F) := by
  have hm := card_submodule_finrank_mul_int F 4 3 h (by decide)
  apply mul_right_cancel₀ (denom_ne_zero F 3)
  rw [hm]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one, t3]
  ring

lemma card_gr_8_1 (h : Module.finrank F V = 8) :
    ((Fintype.card {W : Submodule F V // Module.finrank F W = 1} : ℕ) : ℤ) = N1 (Fintype.card F) := by
  have hm := card_submodule_finrank_mul_int F 8 1 h (by decide)
  apply mul_right_cancel₀ (denom_ne_zero F 1)
  rw [hm]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one, N1]
  ring

lemma card_gr_8_2 (h : Module.finrank F V = 8) :
    ((Fintype.card {W : Submodule F V // Module.finrank F W = 2} : ℕ) : ℤ) = N2 (Fintype.card F) := by
  have hm := card_submodule_finrank_mul_int F 8 2 h (by decide)
  apply mul_right_cancel₀ (denom_ne_zero F 2)
  rw [hm]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one, N2]
  ring

lemma card_gr_8_3 (h : Module.finrank F V = 8) :
    ((Fintype.card {W : Submodule F V // Module.finrank F W = 3} : ℕ) : ℤ) = N3 (Fintype.card F) := by
  have hm := card_submodule_finrank_mul_int F 8 3 h (by decide)
  apply mul_right_cancel₀ (denom_ne_zero F 3)
  rw [hm]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one, N3]
  ring

lemma card_gr_8_4 (h : Module.finrank F V = 8) :
    ((Fintype.card {W : Submodule F V // Module.finrank F W = 4} : ℕ) : ℤ) = N4 (Fintype.card F) := by
  have hm := card_submodule_finrank_mul_int F 8 4 h (by decide)
  apply mul_right_cancel₀ (denom_ne_zero F 4)
  rw [hm]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one, N4]
  ring

end Specializations

end QmTuran.Grassmann
